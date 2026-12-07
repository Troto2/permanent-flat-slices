# `perm_hypersurface_slices`: Flat Linear Slices of Permanent Level Hypersurfaces

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24943151.svg)](https://doi.org/10.5281/zenodo.24943151)

Pure-kernel Lean 4 (`v4.36.0` + Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms) formalization and standalone reproducible F4/Singular certificates accompanying the bilingual paper *Flat Linear Slices of Permanent Level Hypersurfaces: Global Obstructions, Fano Tangent Geometry, and Weighted Fermat Bounds*.

## Key Results

1. **Mod-4 Carry Linearization & Fano Tangent Geometry (Lean 4 certified)**:
   - Exact linear criterion for mod-4 lifting over arbitrary characteristic-2 local rings $R$, with exact image dimension $\frac{n^4 - 2n^3 - n^2 + 14n - 16}{4}$.
   - Characteristic-free explicit three-family syzygy basis of $\ker(L_{\mathrm{eff}}^{(k)})$ of dimension $\frac{n^3 - 7n + 8}{2}$, showing $F_{\binom{n}{2}}(Z_n)$ is non-reduced at $[\mathfrak{u}_n]$ for all $n \ge 3$.
2. **Sharp 2-Adic Phase Transition & Real/Ramified Obstructions (Lean 4 certified)**:
   - Universal survival at $n = 3$ ($168$ base points) and $n = 4$ ($20{,}160$ base points / $51$ double cosets).
   - Global mod-4 non-existence at $n = 5$ ($9{,}765$ flags / $693$ orbits) and all $n \ge 5$ via $A_0^{(n)} = A_0^{(5)} \oplus I_{n-5}$.
   - Sharp $e = 2$ ramified mod $\pi^4$ explicit slice and mod $\pi^5$ global obstruction (with all $7$ polynomial curve dual certificates kernel-checked in `E2DualCertificates.lean`); real Hessian inertia bounds; arbitrary-field lossless block-embedding descent (`FieldBlockDescent.lean`).
3. **Sharp Generic Complex & Odd-Characteristic Non-Existence ($n \ge 3$)**:
   - Unconditional non-existence of $\binom{n}{2}$-dimensional flat slices through Zariski-generic base points over $\mathbb{C}$ and $\overline{\mathbb{F}}_p$ ($p \in \{5, 7, 11, 103\}$) for all $n \ge 3$ (and for the $q = 2$ permanent at $n = 3$ over $\overline{\mathbb{F}}_{103}$), alongside universal survival over $\mathbb{F}_3$ ($19{,}683/19{,}683$ matrices) and nonempty fat-point cells over $\overline{\mathbb{F}}_3$ at $n = 3$.
   - Purely algebraic unified weighted Fermat polarization bound $k d \le N + k - 2$ for arbitrary degree $k \ge 2$, plus solver-free complex $n \ge 11$ non-existence at $J_n$ (Lean 4 certified in `WeightedFermatBounds.lean`, including a from-scratch proof of Mirandola–Zémor's Schur-product Kneser theorem).
4. **Structural Obstructions & Exact Real Dimension Theorems Toward Linear Collapse (Lean 4 certified)**:
   - Exact two-row dimension formula $d_{\max}^{(i,j)}(A_0) = n - 1 + \mathrm{corank}(M_{ij})$, all $n$ cross-slice collapse ($\dim_K W \le n - 1$), zero-subblock degree drop (quadratically refuting $3$-regular sparse skeletons for all $n \ge 4$), and tropical $2/3$-cycle-killing ($\dim W \le \binom{n}{2}$).
   - Cofactor full-rank zero-level forcing, exact rank-$1$ outer-product factorization $C(X)|_B = \mathbf{p}(L)\mathbf{q}(U)^T$ with full-block killer for all $(r, s)$-compressions ($r + s = n + 1$), complete $(2, 3)$-compression collapse at $n = 4$ ($\dim W \le 3$, $126/126$ cells), and exact Gram–Hadamard operator decomposition of $Q_4(J_n, X)$.
   - Unconditional real linear collapse at $n = 4$: $d_{\max}^{\mathbb{R}}(J_4 - 2I_4) = 3$ via $12$ explicit $S_4$-orthogonal negative Gram basis matrices (`RealLinearCollapseN4.lean`), and the exact all $n$ real maximum dimension $d_{\max}^{\mathbb{R}}(J_n) = 2n - 3$ for all $n \ge 3$ (`RealJnExactDim.lean`).

## Lean 4 Module Dependency Structure

```text
PermSlices.lean (umbrella import, 17,548 lines: 14 core modules [17,534 lines] + 14-line umbrella)
 ├── PermSlices/Core.lean                   (mod-4 carry linearization, char-2 kernel dim, GL_3(F_2) 168-matrix classification)
 │    ├── PermSlices/Mod4Linearization.lean (general local ring R mod-4 lift criterion & exact image dimension)
 │    │    ├── PermSlices/N4Survival.lean          (n = 4 universal survival via 51 S_4×S_4 double cosets)
 │    │    └── PermSlices/N5Obstruction.lean       (n = 5 global mod-4 non-existence via 20 witnesses & 693 S_4 orbits)
 │    │         └── PermSlices/GeneralNObstruction.lean (general n ≥ 5 block-embedding descent & global mod-4 obstruction)
 │    └── PermSlices/FanoTangent.lean       (arbitrary field k syzygy basis, Fano tangent dimension, non-reducedness n ≥ 3)
 ├── PermSlices/RealAndRamified.lean        (real Hessian inertia bounds for J_n & A_0^(5); e = 2 mod-4 slice & mod-π^5 obstruction)
 ├── PermSlices/FieldBlockDescent.lean      (arbitrary-field lossless block-embedding descent; A_0^(5) per=53, det C=189)
 ├── PermSlices/E2DualCertificates.lean     (bit-packed F2[x] ring hom + all 7 polynomial curve mod-pi^5 dual certificates)
 ├── PermSlices/AlgebraicCertificates.lean  (Nullstellensatz/DAG/F2[x] dual-witness soundness, Schubert cover, Thm 6.1/6.3/7.7 basepoints, zero-subblock drop, cross collapse)
 ├── PermSlices/StructuralObstructions.lean (zero-level forcing, (r,s)-compression rank-1 factorization, two-row dual pairing, T-injectivity, n=4 truncation)
 ├── PermSlices/WeightedFermatBounds.lean   (from-scratch Schur-product Kneser, unified N/k weighted Fermat bounds, J_n (2,3)-diag, solver-free complex n ≥ 11)
 ├── PermSlices/RealLinearCollapseN4.lean   (unconditional real linear collapse d_max^R(J_4 - 2I_4) = 3 via 12 S_4-orthogonal negative Gram basis matrices)
 └── PermSlices/RealJnExactDim.lean         (exact all-n real maximum dimension d_max^R(J_n) = 2n - 3 for all n ≥ 3)
```

## Build & Reproducible Certificates

```bash
# Build all Lean 4 modules (zero sorry, zero native_decide)
lake build PermSlices

# Reproducible F4 Gröbner-basis certificates (requires msolve >= 0.7.5 on PATH, or set MSOLVE_BIN)
python3 scripts/certify_n3_f103.py        # 56/56 cells empty over F_103_bar (~15s) -> C & F_103_bar, all n >= 3
python3 scripts/certify_n3_charp.py       # F_3 universal survival (19,683/19,683) + 56/56 empty over F_5, F_7, F_11 (~35s)
python3 scripts/certify_n3_f5.py          # Standalone F_5_bar 56-cell emptiness check
python3 scripts/certify_n4_comp23_f101.py # 126/126 cells empty over F_101_bar (~5s) -> n=4 (2,3)-compression dim <= 3
```

### Auxiliary $e = 2$ Ramified Verification Scripts (`singular_e2/`)

The `singular_e2/` directory contains the standalone Singular (`>= 4.3.1`) and `msolve` (`>= 0.7.5`) scripts used to derive and cross-check Theorem 6.9 (the $e = 2$ ramified mod $\pi^4$ survival and mod $\pi^5$ global obstruction over $W_2(\overline{\mathbb{F}}_2)[\pi]/(\pi^2 - 2)$):

- `verify_z_sqrt2_mod4_solution.py`: direct verification of the explicit $18$-term mod-$4$ slice over $\mathbb{Z}[\sqrt{2}]/(4)$ (also kernel-checked in `PermSlices/RealAndRamified.lean`).
- `cell_e2_inv_C0.sing` .. `cell_e2_inv_C4.sing` & `decomp_C0.sing` .. `decomp_C3.sing`: Singular `slimgb` / `minAssGTZ` decompositions of the $5$ $S_4$-reduced Schubert flag cells of $A_0^{(5)}$ over $\overline{\mathbb{F}}_2$.
- `pi4_cf_core.py`, `witt_poly_pi4.py`, `prove_7_poly_curves_l_q0.py`, `prove_all_9_curves_fixed_v2.py`: mod $\pi^4$/mod $\pi^5$ lifting and dual-witness extraction across the surviving flag-variety components (the $7$ polynomial curve dual certificates are independently kernel-checked in `PermSlices/E2DualCertificates.lean`).

## Paper Sources

- `paper/perm_slices_zh.tex` / `paper/perm_slices_zh.pdf` (Chinese version, LuaLaTeX)
- `paper/perm_slices_en.tex` / `paper/perm_slices_en.pdf` (English version, pdfLaTeX)

## Author

- **Zhengbiao Li** (李政标), Yellow River Conservancy Technical University (`trototwice@outlook.com`)

## Citation

If you use this software or the paper, please cite the archived release:

```bibtex
@software{li_permanent_flat_slices_2026,
  author = {Li, Zhengbiao},
  title  = {permanent-flat-slices: Flat Linear Slices of Permanent Level Hypersurfaces},
  year   = {2026},
  doi    = {10.5281/zenodo.24943151},
  url    = {https://github.com/Troto2/permanent-flat-slices}
}
```

Machine-readable metadata: `CITATION.cff`. Version DOIs: v1.0.0 =
`10.5281/zenodo.24943152`, v1.0.1 = `10.5281/zenodo.24943289`; the concept DOI above
always resolves to the latest version.

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
