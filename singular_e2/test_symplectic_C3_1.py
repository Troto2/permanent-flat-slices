import subprocess, time

import os
import shutil
MSOLVE = os.environ.get("MSOLVE_BIN") or shutil.which("msolve")
if not MSOLVE:
    raise FileNotFoundError("msolve not found on PATH; install msolve (>= 0.7.5) or set MSOLVE_BIN.")

# Read the 132 cubic order-pi^3 equations from _pi3_C3_1.ms (lines 23..154, 0-indexed after first 2 lines + 21 quad eqs)
with open("_pi3_C3_1.ms") as f:
    lines = [ln.strip().rstrip(",") for ln in f if ln.strip()]

all_eqs = lines[2:]
quad_eqs = all_eqs[:21]
cub_eqs = all_eqs[21:]
print(f"Loaded {len(quad_eqs)} quad eqs and {len(cub_eqs)} cubic pi^3 eqs for C3_1")

# Parse each cubic equation into list of sorted tuples of var indices (0..35)
def parse_eq(eq_str):
    terms = []
    for t in eq_str.split("+"):
        t = t.strip()
        if t == "1":
            terms.append(())
        else:
            vs = tuple(sorted(int(x.strip()[1:]) for x in t.split("*")))
            terms.append(vs)
    return terms

parsed_cub = [parse_eq(e) for e in cub_eqs]

# Check which of the 12 "other" variables (0,1,2, 15,16,17, 26,27,28, 33,34,35) appear in parsed_cub!
other12 = [0,1,2, 15,16,17, 26,27,28, 33,34,35]
# Map each y_i (0..35) to a linear/bilinear expression in the symplectic variables!
# First test Case 0: v_2 = 0 (so w1=w2=w4=w5=0, w3=w6=v1=(a0,a1,a2,a3) with q(v1)=1)!
# Variables: a0,a1,a2,a3 + other12 = 16 variables total!!
def run_case0():
    t0 = time.time()
    # Map y_i -> variable name or "0"
    vmap = {}
    for i in range(36): vmap[i] = "0"
    for k, idx in enumerate([11,12,13,14]): vmap[idx] = f"a{k}"
    for k, idx in enumerate([29,30,31,32]): vmap[idx] = f"a{k}"
    for idx in other12: vmap[idx] = f"y{idx}"

    new_vars = [f"a{k}" for k in range(4)] + [f"y{idx}" for idx in other12]
    eqs_out = [
        "a0*a0 + a0*a1 + a0*a2 + a0*a3 + a1*a1 + a1*a2 + a1*a3 + a2*a2 + a2*a3 + a3*a3 + 1"
    ]
    for terms in parsed_cub:
        acc = set()
        for tup in terms:
            if any(vmap[i] == "0" for i in tup):
                continue
            nt = tuple(sorted(vmap[i] for i in tup))
            if nt in acc: acc.remove(nt)
            else: acc.add(nt)
        if not acc: continue
        eqs_out.append(" + ".join("1" if t == () else "*".join(t) for t in sorted(acc)))

    print(f"Case 0 (v_2=0): {len(new_vars)} vars, {len(eqs_out)} nonzero eqs")
    with open("_symp_c0.ms", "w") as f:
        f.write(", ".join(new_vars) + "\n2\n" + ",\n".join(eqs_out) + "\n")
    res = subprocess.run(["timeout", "30", MSOLVE, "-t", "2", "-g", "2", "-f", "_symp_c0.ms", "-o", "_symp_c0.out"], capture_output=True, text=True)
    with open("_symp_c0.out") as f:
        out_lines = [ln.strip() for ln in f if not ln.startswith("#") and ln.strip()]
    print(f"Case 0 result ({time.time()-t0:.2f}s, rc={res.returncode}): {out_lines[:5]}")

run_case0()
