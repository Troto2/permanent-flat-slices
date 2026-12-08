#!/usr/bin/env python3
"""
Generate a compact `PermSlices/N3F103Dag_<cell>.lean` aggregator directly from its
shard files (`N3F103Dag_<cell>_init.lean`, `N3F103Dag_<cell>_s<stage>_<part>.lean`)
using the generic index-pool lookup engine (`DagBatch` / `dagBatch_eval_zero` /
`dagPool_unsat_at`) in `PermSlices.N3F103DagCore`.

Supports both DAG ending styles:
- Style A (`half_ok`): final stage shards compute partial sums `h0, h1, ...` whose
  `polyAdd103` equals `[(0, 1)]`.
- Style B (direct `[(0, 1)]`): final stage directly derives `t0 = [(0, 1)]`, closed
  in one line via `dagPool_unsat_at`.

Usage:
    python3 scripts/gen_compact_dag_aggregator.py <cell> [--in-place]
"""

import argparse
import glob
import os
import re
import sys


def parse_poly_defs(path: str):
    """Return dict: ident -> raw RHS string for `def <ident> : Poly103 := <rhs>`."""
    defs = {}
    with open(path) as f:
        for line in f:
            m = re.match(r"^def (\S+) : Poly103 := (.+)$", line.strip())
            if m:
                defs[m.group(1)] = m.group(2).strip()
    return defs


def parse_list_defs(path: str):
    """Return dict: ident -> list of element exprs for `def <ident> : List Poly103 := [...]`."""
    defs = {}
    with open(path) as f:
        for line in f:
            m = re.match(r"^def (\S+) : List Poly103 := \[(.*)\]$", line.strip())
            if m:
                body = m.group(2).strip()
                items = [x.strip() for x in body.split(",") if x.strip()] if body else []
                defs[m.group(1)] = items
    return defs


def parse_ok_theorems(path: str):
    """Return dict: target_ident -> (ok_ident, fs_ident, gs_ident) for `theorem ... : checkPolyComb103 ...`."""
    oks = {}
    with open(path) as f:
        for line in f:
            m = re.match(
                r"^theorem (\S+) : checkPolyComb103 (\S+) (\S+) (\S+) = true :=",
                line.strip(),
            )
            if m:
                ok_id, fs_id, gs_id, tgt_id = m.groups()
                oks[tgt_id] = (ok_id, fs_id, gs_id)
    return oks


def generate_aggregator(cell: str, root: str = ".") -> str:
    prefix = f"N3F103Dag_{cell}"
    perm_dir = os.path.join(root, "PermSlices")
    init_path = os.path.join(perm_dir, f"{prefix}_init.lean")
    if not os.path.exists(init_path):
        raise FileNotFoundError(f"Missing {init_path}")

    init_mod = f"{prefix}_init"
    init_polys = parse_poly_defs(init_path)
    init_lists = parse_list_defs(init_path)
    cell_fs_id = f"cell_{cell}_fs"
    if cell_fs_id not in init_lists:
        raise ValueError(f"Missing `{cell_fs_id}` in {init_path}")

    prev_name_to_idx = {}
    prev_rhs_to_idx = {}
    for idx, item in enumerate(init_lists[cell_fs_id]):
        qual = f"{init_mod}.{item}" if "." not in item else item
        prev_name_to_idx[qual] = idx
        short = item.split(".")[-1]
        if short in init_polys:
            prev_rhs_to_idx[init_polys[short]] = idx

    shard_paths = glob.glob(os.path.join(perm_dir, f"{prefix}_s*_*.lean"))
    stage_files = {}
    for p in shard_paths:
        base = os.path.basename(p)[:-5]
        m = re.fullmatch(rf"{re.escape(prefix)}_s(\d+)_(\d+)", base)
        if m:
            st, part = int(m.group(1)), int(m.group(2))
            stage_files.setdefault(st, []).append((part, base, p))

    if not stage_files:
        raise ValueError(f"No shard files found for {prefix}")

    for st in stage_files:
        stage_files[st].sort(key=lambda x: x[0])

    sorted_stages = sorted(stage_files.keys())
    final_stage = sorted_stages[-1]
    is_final_half = all(
        "half_ok" in open(p).read() for _, _, p in stage_files[final_stage]
    )
    mid_stages = sorted_stages[:-1] if is_final_half else sorted_stages

    imports = ["import PermSlices.N3F103DagCore", f"import PermSlices.{init_mod}"]
    for st in sorted_stages:
        for _, mod, _ in stage_files[st]:
            imports.append(f"import PermSlices.{mod}")

    out = []
    out.extend(imports)
    out.append("")
    out.append(f"namespace PermSlices.{prefix}")
    out.append("open PermSlices.N3F103Certificates PermSlices.N3F103DagCore")
    out.append("")
    out.append(f"abbrev {cell_fs_id} : List Poly103 := {init_mod}.{cell_fs_id}")
    out.append("")

    prev_pool_name = cell_fs_id
    last_stage_one_idx = None
    for st in mid_stages:
        entries = []
        for _, mod, p in stage_files[st]:
            polys = parse_poly_defs(p)
            lists = parse_list_defs(p)
            oks = parse_ok_theorems(p)
            for ident, rhs in polys.items():
                m = re.fullmatch(rf"cell_{re.escape(cell)}_s{st}_t(\d+)", ident)
                if not m:
                    continue
                t_idx = int(m.group(1))
                qual_t = f"{mod}.{ident}"
                if ident in oks:
                    ok_id, fs_id, gs_id = oks[ident]
                    fs_items = lists[fs_id]
                    idxs = []
                    for fi in fs_items:
                        if fi not in prev_name_to_idx:
                            raise ValueError(f"Parent poly {fi} not found in stage {st-1} pool")
                        idxs.append(prev_name_to_idx[fi])
                    entries.append((t_idx, qual_t, ("comb", f"{mod}.{fs_id}", f"{mod}.{gs_id}", idxs, f"{mod}.{ok_id}"), rhs))
                else:
                    if rhs not in prev_rhs_to_idx:
                        raise ValueError(f"Copy target {qual_t} RHS not found in stage {st-1} pool")
                    entries.append((t_idx, qual_t, ("copy", prev_rhs_to_idx[rhs]), rhs))

        entries.sort(key=lambda e: e[0])
        for k, (t_idx, _, _, _) in enumerate(entries):
            assert k == t_idx, f"Gap in stage {st}: expected {k}, got {t_idx}"

        batch_name = f"stage{st}_batch"
        pool_name = f"stage{st}_pool"
        out.append(f"private def {batch_name} : DagBatch {prev_pool_name} := [")
        for k, (_, qual_t, info, rhs) in enumerate(entries):
            comma = "," if k + 1 < len(entries) else ""
            if info[0] == "copy":
                out.append(f"  ⟨{qual_t}, .copy {info[1]} rfl⟩{comma}")
            else:
                _, fs_q, gs_q, idxs, ok_q = info
                idxs_str = "[" + ", ".join(str(x) for x in idxs) + "]"
                out.append(f"  ⟨{qual_t}, .comb {fs_q} {gs_q} {idxs_str} rfl {ok_q}⟩{comma}")
            if not is_final_half and st == final_stage and rhs == "[(0, 1)]":
                last_stage_one_idx = k
        out.append("]")
        out.append(f"private abbrev {pool_name} : List Poly103 := {batch_name}.map Sigma.fst")
        out.append("")

        prev_name_to_idx = {qual_t: k for k, (_, qual_t, _, _) in enumerate(entries)}
        prev_rhs_to_idx = {rhs: k for k, (_, _, _, rhs) in enumerate(entries)}
        prev_pool_name = pool_name

    h_entries = []
    if is_final_half:
        for part, mod, p in stage_files[final_stage]:
            lists = parse_list_defs(p)
            oks = parse_ok_theorems(p)
            assert len(oks) == 1, f"Expected 1 ok theorem in {p}"
            h_id, (ok_id, fs_id, gs_id) = next(iter(oks.items()))
            idxs = [prev_name_to_idx[fi] for fi in lists[fs_id]]
            h_entries.append((part, mod, h_id, f"{mod}.{fs_id}", f"{mod}.{gs_id}", idxs, f"{mod}.{ok_id}"))

        out.append(f"private def final_batch : DagBatch {prev_pool_name} := [")
        for k, (_, mod, h_id, fs_q, gs_q, idxs, ok_q) in enumerate(h_entries):
            comma = "," if k + 1 < len(h_entries) else ""
            idxs_str = "[" + ", ".join(str(x) for x in idxs) + "]"
            out.append(f"  ⟨{mod}.{h_id}, .comb {fs_q} {gs_q} {idxs_str} rfl {ok_q}⟩{comma}")
        out.append("]")
        out.append("")

    out.append(f"theorem cell_{cell}_unsat {{K : Type*}} [CommRing K] [Nontrivial K] (φ : ZMod 103 →+* K) :")
    out.append(f"    ¬ ∃ x : Fin 15 → K, ∀ f ∈ {cell_fs_id}, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by")
    out.append("  rintro ⟨x, hx⟩")

    prev_h = "hx"
    prev_p = cell_fs_id
    for st in mid_stages:
        out.append(f"  have hs{st} := dagBatch_eval_zero φ x {prev_p} stage{st}_batch {prev_h}")
        prev_h = f"hs{st}"
        prev_p = f"stage{st}_pool"

    if is_final_half:
        out.append(f"  have hfinal := dagBatch_eval_zero φ x {prev_p} final_batch {prev_h}")
        for k, (_, mod, h_id, _, _, _, _) in enumerate(h_entries):
            out.append(f"  have h_sum{k} : MvPolynomial.eval₂ φ x (toPoly103 {mod}.{h_id}) = 0 :=")
            out.append(f"    hfinal {mod}.{h_id} (List.mem_of_getElem? (i := {k}) rfl)")

        qual_hs = [f"{mod}.{h_id}" for _, mod, h_id, _, _, _, _ in h_entries]
        expr = qual_hs[-1]
        for q in reversed(qual_hs[:-1]):
            expr = f"polyAdd103 {q} ({expr})" if " " in expr else f"polyAdd103 {q} {expr}"
        out.append(f"  have h_add : {expr} = [(0, 1)] := by decide +kernel")
        out.append("  have hone : MvPolynomial.eval₂ φ x (toPoly103 [(0, 1)]) = 0 := by")
        rw_adds = ", ".join(["toPoly103_polyAdd103, MvPolynomial.eval₂_add"] * (len(h_entries) - 1))
        rw_sums = ", ".join(f"h_sum{k}" for k in range(len(h_entries)))
        rw_zeros = ", ".join(["add_zero"] * (len(h_entries) - 1))
        out.append(f"    rw [← h_add, {rw_adds}, {rw_sums}, {rw_zeros}]")
        out.append("  exact unsat_of_one_eval_zero φ x hone")
    else:
        if last_stage_one_idx is None:
            raise ValueError(f"Final stage {final_stage} has no target equal to [(0, 1)]")
        out.append(f"  exact dagPool_unsat_at φ x {prev_p} {last_stage_one_idx} {prev_h} rfl")

    out.append("")
    out.append(f"end PermSlices.{prefix}")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cell", help="Cell name, e.g. 023 or 014_b11_sub")
    parser.add_argument("--in-place", action="store_true", help="Write PermSlices/N3F103Dag_<cell>.lean")
    args = parser.parse_args()

    res = generate_aggregator(args.cell)
    if args.in_place:
        target = os.path.join("PermSlices", f"N3F103Dag_{args.cell}.lean")
        with open(target, "w") as f:
            f.write(res)
        print(f"Generated {target}: {len(res.splitlines())} lines")
    else:
        sys.stdout.write(res)


if __name__ == "__main__":
    main()
