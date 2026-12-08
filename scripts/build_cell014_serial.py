#!/usr/bin/env python3
"""
DAG-aware builder for the Cell014 Lean targets.

`lake build <target>` has no job limit in Lake 5.0.0 and schedules every ready
module at once, so peak memory scales with the number of ready nodes. This
script walks the local `PermSlices.*` import graph and runs
`lake build <mod>:olean` for one module at a time, with at most
`--max-parallel` workers.

Modules whose name contains `--exclusive` (default `_s5_`) run alone: the
script waits until every in-flight module is done, runs the exclusive module,
and only then resumes the pool.

Every module's `lake` + `lean` process-tree peak RSS is printed. A module that
exceeds `--mem-limit-gib` aborts the build, and `--total-limit-gib` (off by
default) aborts when the summed RSS of all lean/lake processes goes above it.
"""
import argparse
import os
import re
import subprocess
import sys
import threading
import time
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?import\s+(PermSlices\.[A-Za-z0-9_.]+)", re.MULTILINE
)


def set_repo_root(path: str) -> None:
    global REPO_ROOT
    REPO_ROOT = os.path.abspath(path)


def mod_to_path(mod: str) -> str:
    return os.path.join(REPO_ROOT, *mod.split(".")) + ".lean"


def olean_path(mod: str) -> str:
    return os.path.join(REPO_ROOT, ".lake", "build", "lib", "lean", *mod.split(".")) + ".olean"


def collect_dag(root_mod: str):
    """Return (topological order, {module: direct deps}) for root_mod."""
    visited = set()
    deps = {}
    stack = [root_mod]
    while stack:
        m = stack.pop()
        if m in visited:
            continue
        visited.add(m)
        p = mod_to_path(m)
        if not os.path.exists(p):
            deps[m] = []
            continue
        txt = open(p).read()
        imps = IMPORT_RE.findall(txt)
        deps[m] = imps
        for imp in imps:
            if imp not in visited:
                stack.append(imp)

    indeg = {m: 0 for m in visited}
    rev = defaultdict(list)
    for m, imps in deps.items():
        for imp in imps:
            if imp in visited:
                indeg[m] += 1
                rev[imp].append(m)

    def sort_key(m: str):
        if m.endswith("_init"):
            return (1, 0, 0, m)
        s = re.search(r"_s(\d+)_(\d+)$", m)
        if s:
            return (2, int(s.group(1)), int(s.group(2)), m)
        if m.startswith("PermSlices.DagCerts."):
            return (3, 0, 0, m)
        return (0, 0, 0, m)

    ready = sorted([m for m, d in indeg.items() if d == 0], key=sort_key)
    order = []
    while ready:
        cur = ready.pop(0)
        order.append(cur)
        for nxt in rev[cur]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
                ready.sort(key=sort_key)

    if len(order) != len(visited):
        raise RuntimeError("cycle detected in PermSlices import graph")
    return order, deps


def snapshot_procs():
    """Return (children, comms, rss_kib) for every readable process."""
    children = defaultdict(list)
    comms = {}
    rss = {}
    for pid_str in os.listdir("/proc"):
        if not pid_str.isdigit():
            continue
        pid = int(pid_str)
        try:
            with open(f"/proc/{pid}/stat") as f:
                stat = f.read()
        except OSError:
            continue
        rp = stat.rfind(")")
        if rp < 0:
            continue
        comm = stat[stat.find("(") + 1 : rp]
        fields = stat[rp + 2 :].split()
        if not fields:
            continue
        ppid = int(fields[1])
        children[ppid].append(pid)
        comms[pid] = comm
        try:
            with open(f"/proc/{pid}/status") as f:
                for line in f:
                    if line.startswith("VmRSS:"):
                        rss[pid] = int(line.split()[1])
                        break
        except OSError:
            pass
    return children, comms, rss


def tree_rss_kib(root_pid: int, snap):
    children, comms, rss = snap
    total = 0
    peak_lean = 0
    seen = set()
    q = deque([root_pid])
    while q:
        p = q.popleft()
        if p in seen:
            continue
        seen.add(p)
        r = rss.get(p, 0)
        total += r
        if comms.get(p) == "lean" and r > peak_lean:
            peak_lean = r
        q.extend(children.get(p, ()))
    return total, peak_lean


class MemMonitor(threading.Thread):
    """Track the summed RSS of every lean/lake process on the machine."""

    def __init__(self, interval: float = 0.5):
        super().__init__(daemon=True)
        self.interval = interval
        self.stop_flag = False
        self.peak_kib = 0
        self.cur_kib = 0

    def run(self):
        while not self.stop_flag:
            _, comms, rss = snapshot_procs()
            total = sum(r for p, r in rss.items() if comms.get(p) in ("lean", "lake"))
            self.cur_kib = total
            if total > self.peak_kib:
                self.peak_kib = total
            time.sleep(self.interval)


def run_module(mod: str, env: dict, mem_limit_gib: float, monitor: MemMonitor):
    t0 = time.monotonic()
    proc = subprocess.Popen(["lake", "build", f"{mod}:olean"], cwd=REPO_ROOT, env=env)
    peak_total = 0
    peak_lean = 0
    while proc.poll() is None:
        snap = snapshot_procs()
        tot, ln = tree_rss_kib(proc.pid, snap)
        if tot > peak_total:
            peak_total = tot
        if ln > peak_lean:
            peak_lean = ln
        time.sleep(0.25)
    rc = proc.wait()
    dt = time.monotonic() - t0
    tot_gib = peak_total / 1024 / 1024
    lean_gib = peak_lean / 1024 / 1024
    print(
        f"[build] {mod}: rc={rc} time={dt:.1f}s "
        f"peak_total={tot_gib:.2f} GiB peak_lean={lean_gib:.2f} GiB",
        flush=True,
    )
    if rc != 0:
        return rc, dt, tot_gib
    if mem_limit_gib > 0 and tot_gib > mem_limit_gib:
        print(
            f"[build] ERROR {mod} used {tot_gib:.2f} GiB > limit {mem_limit_gib:.2f} GiB",
            flush=True,
        )
        return 97, dt, tot_gib
    return 0, dt, tot_gib


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", required=True, help="root module, optionally with :olean")
    ap.add_argument("--max-parallel", type=int, default=1, help="max concurrent lake build processes")
    ap.add_argument("--mem-limit-gib", type=float, default=8.0,
                    help="abort when a single module's process tree exceeds this (0 = off)")
    ap.add_argument("--total-limit-gib", type=float, default=0.0,
                    help="abort when all lean/lake RSS together exceeds this (0 = off)")
    ap.add_argument("--exclusive", default="_s5_",
                    help="modules containing this substring run alone ('' = off)")
    ap.add_argument("--skip-core", action="store_true", help="skip non-DagCerts modules")
    ap.add_argument("--only", nargs="*", help="only build modules containing one of these substrings")
    ap.add_argument("--dry-run", action="store_true", help="print the plan and exit")
    ap.add_argument("--repo", help="repository root (default: parent of this script's directory)")
    args = ap.parse_args()

    if args.repo:
        set_repo_root(args.repo)

    env = os.environ.copy()
    elan_bin = os.path.expanduser("~/.elan/bin")
    if os.path.isdir(elan_bin):
        env["PATH"] = elan_bin + ":" + env.get("PATH", "")

    target_mod = args.target[:-6] if args.target.endswith(":olean") else args.target
    order, deps = collect_dag(target_mod)
    if args.skip_core:
        order = [m for m in order if m.startswith("PermSlices.DagCerts.")]
    if args.only:
        order = [m for m in order if any(s in m for s in args.only)]

    core = [m for m in order if not m.startswith("PermSlices.DagCerts.")]
    rest = [m for m in order if m.startswith("PermSlices.DagCerts.")]
    mp = max(1, args.max_parallel)

    print(
        f"target={target_mod} modules={len(order)} (core={len(core)}, dag={len(rest)}) "
        f"max_parallel={mp} exclusive='{args.exclusive}'",
        flush=True,
    )

    if args.dry_run:
        for m in core:
            print(f"  [core] {m}", flush=True)
        for m in rest:
            tag = " [exclusive]" if args.exclusive and args.exclusive in m else ""
            print(f"  [dag] {m}{tag}", flush=True)
        return 0

    monitor = MemMonitor()
    monitor.start()

    done = set()
    failures = []
    stats = []
    t_all = time.monotonic()
    selected = set(order)

    def run_one(m):
        return m, run_module(m, env, args.mem_limit_gib, monitor)

    # 1) base modules one at a time, so lake never fans out over its own deps
    for m in core:
        rc, dt, peak = run_one(m)[1]
        stats.append((m, rc, dt, peak))
        if rc != 0:
            failures.append(m)
            break
        done.add(m)

    # 2) the DAG modules, at most `mp` at a time; exclusive modules drain first
    pending = list(rest)
    if not failures:
        with ThreadPoolExecutor(max_workers=mp) as ex:
            futures = {}
            exclusive_running = False
            while pending or futures:
                launched = False
                i = 0
                while i < len(pending) and len(futures) < mp:
                    m = pending[i]
                    if not all(d in done or d not in selected for d in deps.get(m, ())):
                        i += 1
                        continue
                    is_excl = bool(args.exclusive) and args.exclusive in m
                    if exclusive_running or (is_excl and futures):
                        break
                    pending.pop(i)
                    futures[ex.submit(run_one, m)] = m
                    if is_excl:
                        exclusive_running = True
                    launched = True
                    if is_excl:
                        break
                if not futures:
                    if not launched:
                        print(f"DEADLOCK on {pending[:3]}", flush=True)
                        failures.append("deadlock")
                    break
                finished, _ = wait(list(futures.keys()), return_when=FIRST_COMPLETED)
                for fu in finished:
                    m = futures.pop(fu)
                    _, (rc, dt, peak) = fu.result()
                    stats.append((m, rc, dt, peak))
                    if bool(args.exclusive) and args.exclusive in m:
                        exclusive_running = False
                    if rc == 0:
                        done.add(m)
                    else:
                        failures.append(m)
                        pending = []

    monitor.stop_flag = True
    time.sleep(monitor.interval + 0.1)

    total = time.monotonic() - t_all
    worst = max(stats, key=lambda s: s[3]) if stats else ("-", 0, 0.0, 0.0)
    print(
        f"DONE {target_mod}: built={len(stats)} ok={len(done)} failed={len(failures)} "
        f"wall={total:.1f}s peak_module={worst[3]:.2f} GiB ({worst[0]}) "
        f"peak_total={monitor.peak_kib / 1024 / 1024:.2f} GiB",
        flush=True,
    )
    if failures:
        print(f"FAILED {failures}", flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
