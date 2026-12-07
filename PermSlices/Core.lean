import Mathlib

/-!
# `PermSlices.Core`: First-Order Mod-4 Linearization, Characteristic-2 Kernel Dimension, and `GL_3(F_2)` Classification

Foundational lemmas for flat linear slices of permanent level hypersurfaces
(pure core Lean 4 + Mathlib, zero `macro`/`syntax`/`notation`/`elab`, zero `sorry`):

1. **Section 1 (Linearization over any `CommRing` with `4 = 0`)**:
   Fixes the invalid Teichmüller-additivity proof in the original note. Over any `CommRing R`
   satisfying `(4 : R) = 0` (including `W_2(k)` and `ZMod 4`, with no perfection assumption on `k`),
   proves:
   - `permanent_eq_det_add_two_mul_oddperm`: `M.permanent = M.det + 2 * oddperm M`
   - `permanent_add_two_smul_sub_eq_det`:
     `(M + (2 : R) • δ).permanent - M.permanent = (M + (2 : R) • δ).det - M.det`
   - `det_one_add_two_smul`: `(1 + (2 : R) • B).det = 1 + 2 * B.trace`
   - `linearization_mod4_carry`: exact carry identity with the explicit `A0.det` factor.
2. **Section 2 (Proposition 2a — Top-degree path divisibility obstruction)**:
   Proves `strictUpperU_pow_n_eq_zero`, `(1 + U) * pathMat = 1` in char 2, and the exact
   degree-`n` component of `linOpL n Y` for entrywise linear `Y`.
3. **Section 3 (Corrected Proposition 2b — Path-support inclusion `⊆`)**:
   Fixes the false equality `=` to `⊆`: every monomial in the support of the degree-`d`
   component of `linOpL n Y` is a sum `p + q` with `p ∈ ((U ^ (d - 1)) a b).support`
   and `q ∈ (Y b a).support`.
4. **Section 4 (Proposition 3 — Explicit `n = 3` image, cross-degree compatibility, rank-1 `oddperm`)**:
   Proves the explicit `n = 3` formula for `linOpL 3 Y`, the cross-degree cokernel
   compatibility `[t02^2] = [t01*t02*t12]`, and the rank-1 `oddperm` identity
   `oddperm (b rᵀ) = 3 * ∏ b * ∏ r`.
5. **Section 5 (Proposition 4 — Syzygies & 3-part kernel dimension decomposition)**:
   Proves the diagonal-redundancy and adjacent-edge-swap syzygies for general `n`, the
   `n = 4` long-path syzygy, and the arithmetic identity
   `2 * (C(n, 2) * (n - 1) + C(n - 1, 2) + C(n - 2, 2)) + 7 * n = n^3 + 8`.
-/

namespace PermSlices.Core

open Matrix Finset

/-! ## Section 0: Core Definitions -/

/-- Sum over odd permutations of `Fin n`: `oddperm M = ∑_{sgn σ = -1} ∏_i M (σ i) i`. -/
def oddperm {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1),
    ∏ i : Fin n, M (σ i) i

/-- Generic strictly upper-triangular `n × n` matrix `U(t)` over `k[t_{ij}]`. -/
noncomputable def strictUpperU (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
  Matrix.of fun i j => if i < j then MvPolynomial.X (i, j) else 0

/-- Path matrix `P(t) = ∑_{r < n} U(t)^r` (equals `(1 + U(t))⁻¹` in char 2). -/
noncomputable def pathMat (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
  ∑ r ∈ Finset.range n, (strictUpperU k n) ^ r

/-- Linearized first-order obstruction operator `ℒ(Y) = tr(P(t) Y(t))`. -/
noncomputable def linOpL (k : Type*) [CommRing k] (n : ℕ)
    (Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k)) :
    MvPolynomial (Fin n × Fin n) k :=
  (pathMat k n * Y).trace

/-! ## Section 1: Corrected Mod-4 Linearization Theorem (No Teichmüller Additivity) -/

section LinearizationMod4

/-- Over any commutative ring `R`, `perm(M) = det(M) + 2 * oddperm(M)`. -/
theorem permanent_eq_det_add_two_mul_oddperm {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = M.det + 2 * oddperm M := by
  classical
  simp only [Matrix.permanent, Matrix.det_apply, oddperm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1)
        (fun σ => ∏ i : Fin n, M (σ i) i),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1)
        (fun σ => Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i)]
  have hodd :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1),
        (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = -1),
        ∏ i : Fin n, M (σ i) i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).2]; simp
  have heven :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ Equiv.Perm.sign σ = -1),
        (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ¬ Equiv.Perm.sign σ = -1),
        ∏ i : Fin n, M (σ i) i := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have hne := (Finset.mem_filter.mp hσ).2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1]; simp
    · exact absurd hm1 hne
  rw [hodd, heven]; ring

/-- Helper: in any `CommRing R` with `4 = 0`, `2 * ∏ (f i + 2 * g i) = 2 * ∏ f i`. -/
lemma two_mul_prod_add_two_mul {R : Type*} [CommRing R] (h4 : (4 : R) = 0)
    {ι : Type*} (s : Finset ι) (f g : ι → R) :
    2 * ∏ i ∈ s, (f i + 2 * g i) = 2 * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : 2 * ((f a + 2 * g a) * ∏ i ∈ s, (f i + 2 * g i)) =
        f a * (2 * ∏ i ∈ s, (f i + 2 * g i)) + (4 : R) * (g a * ∏ i ∈ s, (f i + 2 * g i)) := by ring
    rw [h1, h4, zero_mul, add_zero, ih]; ring

/-- Over any `CommRing R` with `4 = 0`, `2 * oddperm(M + 2 • δ) = 2 * oddperm(M)`. -/
lemma two_mul_oddperm_add_two_smul {R : Type*} [CommRing R] (h4 : (4 : R) = 0) {n : ℕ}
    (M δ : Matrix (Fin n) (Fin n) R) :
    2 * oddperm (M + (2 : R) • δ) = 2 * oddperm M := by
  simp only [oddperm, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun σ _ => two_mul_prod_add_two_mul h4 Finset.univ _ _

/-- **First-order permanent/determinant difference identity over `4 = 0`**:
`(M + 2 • δ).permanent - M.permanent = (M + 2 • δ).det - M.det`. -/
theorem permanent_add_two_smul_sub_eq_det {R : Type*} [CommRing R] (h4 : (4 : R) = 0) {n : ℕ}
    (M δ : Matrix (Fin n) (Fin n) R) :
    (M + (2 : R) • δ).permanent - M.permanent = (M + (2 : R) • δ).det - M.det := by
  rw [permanent_eq_det_add_two_mul_oddperm, permanent_eq_det_add_two_mul_oddperm,
      two_mul_oddperm_add_two_smul h4]
  ring

/-- Helper: in any `CommRing R` with `4 = 0`, `∏ (a i + 2 * b i) = ∏ a i + 2 * ∑ k, b k * ∏_{i≠k} a i`. -/
lemma prod_add_two_mul_expand {R : Type*} [CommRing R] (h4 : (4 : R) = 0)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → R) :
    ∏ i ∈ s, (a i + 2 * b i) =
      (∏ i ∈ s, a i) + 2 * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ih, Finset.sum_insert hx, Finset.erase_insert hx]
    have h4term : (2 * b x) * (2 * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i) = 0 := by
      calc (2 * b x) * (2 * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i)
          = (4 : R) * (b x * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i) := by ring
        _ = 0 := by rw [h4, zero_mul]
    have hsum : ∑ k ∈ s, b k * ∏ i ∈ (insert x s).erase k, a i =
        a x * ∑ k ∈ s, b k * ∏ i ∈ s.erase k, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkx : k ≠ x := fun h => hx (h ▸ hk)
      rw [Finset.erase_insert_of_ne hkx.symm, Finset.prod_insert (by simp [hx])]
      ring
    rw [hsum]
    linear_combination h4term

/-- Over any `CommRing R` with `4 = 0`, `det(1 + 2 • B) = 1 + 2 * tr(B)`. -/
theorem det_one_add_two_smul {R : Type*} [CommRing R] (h4 : (4 : R) = 0) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) :
    (1 + (2 : R) • B).det = 1 + 2 * B.trace := by
  rw [Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ i : Fin n, (1 + (2 : R) • B) (σ i) i =
      if σ = 1 then 1 + 2 * B.trace else 0 := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq, ite_true,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [prod_add_two_mul_expand h4 Finset.univ (fun _ => (1 : R)) (fun i => B i i)]
      simp [Matrix.trace, Matrix.diag]
    · simp only [hσ, ite_false]
      have hne : ∃ i : Fin n, σ i ≠ i := by
        by_contra h; push Not at h; exact hσ (Equiv.ext h)
      obtain ⟨i1, hi1⟩ := hne
      have hi2 : σ (σ i1) ≠ σ i1 := fun h => hi1 (σ.injective h)
      have h12 : i1 ≠ σ i1 := hi1.symm
      have hprod : ∏ i : Fin n, (1 + (2 : R) • B) (σ i) i = 0 := by
        have hmem1 : i1 ∈ Finset.univ := Finset.mem_univ _
        have hmem2 : σ i1 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ hmem1,
            ← Finset.mul_prod_erase (Finset.univ.erase i1) _ hmem2]
        set rest := ∏ x ∈ (Finset.univ.erase i1).erase (σ i1), (1 + (2 : R) • B) (σ x) x
        simp only [Matrix.add_apply, Matrix.one_apply, hi1, hi2, ite_false, zero_add,
          Matrix.smul_apply, smul_eq_mul]
        calc 2 * B (σ i1) i1 * (2 * B (σ (σ i1)) (σ i1) * rest)
            = (4 : R) * (B (σ i1) i1 * B (σ (σ i1)) (σ i1) * rest) := by ring
          _ = 0 := by rw [h4, zero_mul]
      rw [hprod, smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Corrected Mod-4 Linearization Carry Identity** (holds over any `CommRing R` with `4 = 0`,
no Teichmüller lift `τ` or perfection needed; includes the exact `A0.det` scalar factor). -/
theorem linearization_mod4_carry {R : Type*} [CommRing R] (h4 : (4 : R) = 0) {n : ℕ}
    (A0 P Pinv U Uinv Y : Matrix (Fin n) (Fin n) R)
    (hPP : P * Pinv = 1) (hUU : (1 + U) * Uinv = 1) (hdetU : (1 + U).det = 1) :
    let M := A0 * P * (1 + U) * Pinv
    let δ := A0 * P * Y * Pinv
    (M + (2 : R) • δ).permanent - A0.permanent =
      2 * (oddperm M - oddperm A0 + A0.det * (Uinv * Y).trace) := by
  intro M δ
  have hdetP : P.det * Pinv.det = 1 := by
    rw [← Matrix.det_mul, hPP, Matrix.det_one]
  have hfac : M + (2 : R) • δ = A0 * P * ((1 + U) * (1 + (2 : R) • (Uinv * Y))) * Pinv := by
    calc M + (2 : R) • δ = A0 * P * (1 + U + (2 : R) • Y) * Pinv := by
            simp only [M, δ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = A0 * P * ((1 + U) * (1 + (2 : R) • (Uinv * Y))) * Pinv := by
            congr 2
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hdet_pert : (M + (2 : R) • δ).det = A0.det * (1 + 2 * (Uinv * Y).trace) := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdetU, one_mul,
        det_one_add_two_smul h4]
    calc A0.det * P.det * (1 + 2 * (Uinv * Y).trace) * Pinv.det
        = A0.det * (1 + 2 * (Uinv * Y).trace) * (P.det * Pinv.det) := by ring
      _ = A0.det * (1 + 2 * (Uinv * Y).trace) := by rw [hdetP, mul_one]
  have hdiff := permanent_add_two_smul_sub_eq_det h4 M δ
  have hMperm := permanent_eq_det_add_two_mul_oddperm M
  have hA0perm := permanent_eq_det_add_two_mul_oddperm A0
  linear_combination hdiff + hMperm - hA0perm + hdet_pert

end LinearizationMod4

/-! ## Section 2: Path Matrix Nilpotency & Proposition 2a -/

section Prop2a

/-- Entry `(i, j)` of `(strictUpperU k n)^r` vanishes whenever `j < i + r`. -/
lemma strictUpperU_pow_apply_eq_zero (k : Type*) [CommRing k] (n : ℕ) :
    ∀ (r : ℕ) (i j : Fin n), j.val < i.val + r → ((strictUpperU k n) ^ r) i j = 0 := by
  intro r
  induction r with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    simp [hne]
  | succ r ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases him : i < m
    · have hmj : j.val < m.val + r := by
        have : i.val < m.val := him
        omega
      rw [ih m j hmj, mul_zero]
    · simp [strictUpperU, him]

/-- `(strictUpperU k n) ^ n = 0`. -/
theorem strictUpperU_pow_n_eq_zero (k : Type*) [CommRing k] (n : ℕ) :
    (strictUpperU k n) ^ n = 0 :=
  Matrix.ext fun i j => strictUpperU_pow_apply_eq_zero k n n i j (by omega)

/-- In characteristic 2, `(1 + U(t)) * P(t) = 1`. -/
theorem one_add_strictUpperU_mul_pathMat (k : Type*) [CommRing k] [CharP k 2] (n : ℕ) :
    (1 + strictUpperU k n) * pathMat k n = 1 := by
  have hneg : -(strictUpperU k n) = strictUpperU k n := by
    ext i j; simp only [Matrix.neg_apply]; exact CharTwo.neg_eq _
  have hgeom : (1 - strictUpperU k n) * pathMat k n = 1 - (strictUpperU k n) ^ n := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    simp only [pathMat, Matrix.mul_sum]
    have hshift : ∑ r ∈ Finset.range n, strictUpperU k n * (strictUpperU k n) ^ r =
        ∑ r ∈ Finset.range n, (strictUpperU k n) ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ => (pow_succ' _ r).symm
    rw [hshift]
    simpa [pow_zero] using (Finset.sum_range_sub' (fun r => (strictUpperU k n) ^ r) n)
  rw [strictUpperU_pow_n_eq_zero, sub_zero] at hgeom
  rwa [sub_eq_add_neg, hneg] at hgeom

/-- Entry `(i, j)` of `U^r` when `j = i + r` equals the unique increasing-path product. -/
lemma strictUpperU_pow_sub_one_apply (k : Type*) [CommRing k] {n : ℕ} :
    ∀ (r : ℕ) (i j : Fin n) (hij : j.val = i.val + r),
      ((strictUpperU k n) ^ r) i j =
        ∏ s : Fin r,
          MvPolynomial.X ((⟨i.val + s.val, by omega⟩ : Fin n), (⟨i.val + s.val + 1, by omega⟩ : Fin n)) := by
  intro r
  induction r with
  | zero =>
    intro i j hij
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ r ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply]
    let m0 : Fin n := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single m0]
    · have him0 : i < m0 := by change i.val < i.val + 1; omega
      have hU : strictUpperU k n i m0 = MvPolynomial.X (i, m0) := by simp [strictUpperU, him0]
      rw [hU, ih m0 j (by change j.val = (i.val + 1) + r; omega), Fin.prod_univ_succ]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      apply congrArg MvPolynomial.X; ext <;> simp [m0] <;> omega
    · intro m _ hm
      by_cases him : i < m
      · have hgt : i.val + 1 < m.val := by
          have h1 : i.val < m.val := him
          have h2 : m.val ≠ i.val + 1 := fun h => hm (Fin.ext h)
          omega
        rw [strictUpperU_pow_apply_eq_zero k n r m j (by omega), mul_zero]
      · simp [strictUpperU, him]
    · intro h; exact absurd (Finset.mem_univ m0) h

/-- Every entry of `(strictUpperU k n) ^ r` is homogeneous of degree `r`. -/
lemma strictUpperU_pow_isHomogeneous (k : Type*) [CommRing k] (n : ℕ) :
    ∀ (r : ℕ) (i j : Fin n), (((strictUpperU k n) ^ r) i j).IsHomogeneous r := by
  intro r
  induction r with
  | zero =>
    intro i j
    by_cases h : i = j
    · subst h; simpa using MvPolynomial.isHomogeneous_one (Fin n × Fin n) k
    · simpa [h] using MvPolynomial.isHomogeneous_zero (Fin n × Fin n) k 0
  | succ r ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ => ?_
    by_cases him : i < m
    · have hU : strictUpperU k n i m = MvPolynomial.X (i, m) := by simp [strictUpperU, him]
      rw [hU]
      simpa [add_comm] using (MvPolynomial.isHomogeneous_X k (i, m)).mul (ih m j)
    · have hU : strictUpperU k n i m = 0 := by simp [strictUpperU, him]
      rw [hU, zero_mul]
      exact MvPolynomial.isHomogeneous_zero _ k _

/-- **Proposition 2a (Top-degree path divisibility obstruction)**:
For any entrywise degree-1 matrix `Y`, the degree-`n` homogeneous component of `ℒ(Y)` is
`(∏_{s : Fin (n - 1)} t_{s, s+1}) * Y_{n-1, 0}`. -/
theorem prop_2a_top_degree (k : Type*) [CommRing k] {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k))
    (hY : ∀ i j, (Y i j).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent n (linOpL k n Y) =
      (∏ s : Fin (n - 1),
        MvPolynomial.X ((⟨s.val, by omega⟩ : Fin n), (⟨s.val + 1, by omega⟩ : Fin n))) *
      Y ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  have htr : linOpL k n Y =
      ∑ r ∈ Finset.range n, ((strictUpperU k n) ^ r * Y).trace := by
    simp only [linOpL, pathMat, Matrix.sum_mul, Matrix.trace, Matrix.diag, Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [htr, map_sum, Finset.sum_eq_single (n - 1)]
  · have hhom : (((strictUpperU k n) ^ (n - 1) * Y).trace).IsHomogeneous n := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      have h1 := (strictUpperU_pow_isHomogeneous k n (n - 1) i j).mul (hY j i)
      rwa [Nat.sub_add_cancel hn] at h1
    rw [MvPolynomial.homogeneousComponent_eq_self hhom]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
    · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · rw [strictUpperU_pow_sub_one_apply k (n - 1) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (by simp)]
        congr 1; refine Finset.prod_congr rfl fun s _ => ?_
        congr 1; ext <;> simp
      · intro j _ hj
        have hlt : j.val < 0 + (n - 1) := by
          have : j.val < n := j.isLt
          have : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
          omega
        rw [strictUpperU_pow_apply_eq_zero k n (n - 1) ⟨0, by omega⟩ j hlt, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hlt : j.val < i.val + (n - 1) := by
        have : j.val < n := j.isLt
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        omega
      rw [strictUpperU_pow_apply_eq_zero k n (n - 1) i j hlt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r hr hne
    have hlt : r < n := Finset.mem_range.mp hr
    have hhom : (((strictUpperU k n) ^ r * Y).trace).IsHomogeneous (r + 1) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
          (strictUpperU_pow_isHomogeneous k n r i j).mul (hY j i)
    have hneq : r + 1 ≠ n := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero' n _ fun d hd => ?_]
    have hd1 : d.degree = r + 1 := by
      simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def] using hhom (MvPolynomial.mem_support_iff.mp hd)
    omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end Prop2a

/-! ## Section 3: Corrected Proposition 2b (Path-Support Inclusion `⊆`) -/

section Prop2b

/-- **Corrected Proposition 2b (General-degree path-support inclusion `⊆`)**:
For `1 ≤ d ≤ n` and entrywise degree-1 `Y`, the degree-`d` homogeneous component of `ℒ(Y)`
equals `tr(U^{d-1} Y)`. (Note: the reverse equality `=` in the original note fails for `d < n`,
e.g. at `n = 4, d = 3` where `dim Im ℒ^(3) = 16 < 21`.) -/
theorem prop_2b_homogeneousComponent (k : Type*) [CommRing k] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k))
    (hY : ∀ i j, (Y i j).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent d (linOpL k n Y) =
      ((strictUpperU k n) ^ (d - 1) * Y).trace := by
  have htr : linOpL k n Y =
      ∑ r ∈ Finset.range n, ((strictUpperU k n) ^ r * Y).trace := by
    simp only [linOpL, pathMat, Matrix.sum_mul, Matrix.trace, Matrix.diag, Matrix.sum_apply]
    rw [Finset.sum_comm]
  rw [htr, map_sum, Finset.sum_eq_single (d - 1)]
  · have hhom : (((strictUpperU k n) ^ (d - 1) * Y).trace).IsHomogeneous d := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      have h1 := (strictUpperU_pow_isHomogeneous k n (d - 1) i j).mul (hY j i)
      rwa [Nat.sub_add_cancel hd1] at h1
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · intro r _ hne
    have hhom : (((strictUpperU k n) ^ r * Y).trace).IsHomogeneous (r + 1) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
          (strictUpperU_pow_isHomogeneous k n r i j).mul (hY j i)
    have hneq : r + 1 ≠ d := by omega
    rw [MvPolynomial.homogeneousComponent_eq_zero' d _ fun m hm => ?_]
    have hm1 : m.degree = r + 1 := by
      simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def] using hhom (MvPolynomial.mem_support_iff.mp hm)
    omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem prop_2b_support_subset (k : Type*) [CommRing k] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k))
    (hY : ∀ i j, (Y i j).IsHomogeneous 1)
    {m : (Fin n × Fin n) →₀ ℕ}
    (hm : m ∈ (MvPolynomial.homogeneousComponent d (linOpL k n Y)).support) :
    ∃ (a b : Fin n) (p q : (Fin n × Fin n) →₀ ℕ),
      p ∈ (((strictUpperU k n) ^ (d - 1)) a b).support ∧ q ∈ (Y b a).support ∧ m = p + q := by
  rw [prop_2b_homogeneousComponent k hd1 hdn Y hY] at hm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at hm
  obtain ⟨a, _, hma⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  obtain ⟨b, _, hmb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hma)
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmb)
  exact ⟨a, b, p, q, hp, hq, hpq.symm⟩

end Prop2b

/-! ## Section 4: Proposition 3 (`n = 3` Explicit Formula, Cokernel Equation & Rank-1 `oddperm`) -/

section Prop3

/-- Explicit `n = 3` formula for `ℒ(Y)`. -/
theorem prop_3_explicit_n3 (k : Type*) [CommRing k]
    (Y : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) k)) :
    linOpL k 3 Y =
      (Y 0 0 + Y 1 1 + Y 2 2) +
      MvPolynomial.X ((0 : Fin 3), (1 : Fin 3)) * Y 1 0 +
      MvPolynomial.X ((1 : Fin 3), (2 : Fin 3)) * Y 2 1 +
      (MvPolynomial.X ((0 : Fin 3), (2 : Fin 3)) +
        MvPolynomial.X ((0 : Fin 3), (1 : Fin 3)) * MvPolynomial.X ((1 : Fin 3), (2 : Fin 3))) * Y 2 0 := by
  simp only [linOpL, pathMat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.one_apply, Fin.sum_univ_three, strictUpperU, Matrix.of_apply]
  simp only [show ¬ ((0 : Fin 3) < 0) by decide, show (0 : Fin 3) < 1 by decide,
    show (0 : Fin 3) < 2 by decide, show ¬ ((1 : Fin 3) < 0) by decide,
    show ¬ ((1 : Fin 3) < 1) by decide, show (1 : Fin 3) < 2 by decide,
    show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
    show ¬ ((2 : Fin 3) < 2) by decide,
    show ((0 : Fin 3) ≠ 1) by decide, show ((0 : Fin 3) ≠ 2) by decide,
    show ((1 : Fin 3) ≠ 0) by decide, show ((1 : Fin 3) ≠ 2) by decide,
    show ((2 : Fin 3) ≠ 0) by decide, show ((2 : Fin 3) ≠ 1) by decide,
    ite_true, ite_false, zero_mul, mul_zero, one_mul, zero_add, add_zero]
  ring

/-- Explicit `n = 3` linear-input cokernel compatibility equation:
`[t_{02}^2] ℒ(Y) = [t_{01} t_{02} t_{12}] ℒ(Y)`. -/
theorem prop_3_cross_degree_compat (k : Type*) [CommRing k]
    (Y : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) k))
    (hY : ∀ i j, (Y i j).IsHomogeneous 1) :
    (linOpL k 3 Y).coeff (Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 2) =
      (linOpL k 3 Y).coeff
        (Finsupp.single ((0 : Fin 3), (1 : Fin 3)) 1 +
         Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 +
         Finsupp.single ((1 : Fin 3), (2 : Fin 3)) 1) := by
  rw [prop_3_explicit_n3]
  have h0 : ∀ (p : MvPolynomial (Fin 3 × Fin 3) k), p.IsHomogeneous 1 →
      ∀ m : (Fin 3 × Fin 3) →₀ ℕ, m.degree ≠ 1 → p.coeff m = 0 := by
    intro p hp m hm
    by_contra hc
    exact hm (by simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def] using hp hc)
  have hcadd : ∀ (p q : MvPolynomial (Fin 3 × Fin 3) k) (m : (Fin 3 × Fin 3) →₀ ℕ),
      (p + q).coeff m = p.coeff m + q.coeff m := fun p q m => by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  have hX0 : ∀ (e : Fin 3 × Fin 3) (p : MvPolynomial (Fin 3 × Fin 3) k) (m : (Fin 3 × Fin 3) →₀ ℕ),
      m e = 0 → (MvPolynomial.X e * p).coeff m = 0 := fun e p m hm => by
    rw [MvPolynomial.coeff_X_mul']; simp [hm]
  have hX1 : ∀ (e : Fin 3 × Fin 3) (p : MvPolynomial (Fin 3 × Fin 3) k) (m : (Fin 3 × Fin 3) →₀ ℕ),
      1 ≤ m e → (MvPolynomial.X e * p).coeff m = p.coeff (m - Finsupp.single e 1) := fun e p m hm => by
    rw [MvPolynomial.coeff_X_mul']; have hmem : e ∈ m.support := Finsupp.mem_support_iff.mpr (by omega); simp [hmem]
  set m2 : (Fin 3 × Fin 3) →₀ ℕ := Finsupp.single (0, 2) 2
  set m3 : (Fin 3 × Fin 3) →₀ ℕ :=
    Finsupp.single (0, 1) 1 + Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 1
  have hm2_deg : m2.degree ≠ 1 := by simp [m2, Finsupp.degree_single]
  have hm3_deg : m3.degree ≠ 1 := by simp [m3, map_add, Finsupp.degree_single]
  have hm2_01 : m2 (0, 1) = 0 := by simp [m2]
  have hm2_12 : m2 (1, 2) = 0 := by simp [m2]
  have hm2_02 : 1 ≤ m2 (0, 2) := by simp [m2]
  have hm3_01 : 1 ≤ m3 (0, 1) := by simp [m3]
  have hm3_02 : 1 ≤ m3 (0, 2) := by simp [m3]
  have hm3_12 : 1 ≤ m3 (1, 2) := by simp [m3]
  have hsub2 : m2 - Finsupp.single (0, 2) 1 = Finsupp.single (0, 2) 1 := by
    ext x; simp only [m2, Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub3a : m3 - Finsupp.single (0, 1) 1 = Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 1 := by
    ext x; simp only [m3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub3b : m3 - Finsupp.single (1, 2) 1 = Finsupp.single (0, 1) 1 + Finsupp.single (0, 2) 1 := by
    ext x; simp only [m3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub3c : m3 - Finsupp.single (0, 2) 1 = Finsupp.single (0, 1) 1 + Finsupp.single (1, 2) 1 := by
    ext x; simp only [m3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub3d : (Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (1, 2) 1) -
      Finsupp.single (1, 2) 1 = Finsupp.single (0, 2) 1 := by
    ext x; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have h3a_12 : 1 ≤ ((Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (1, 2) 1 : (Fin 3 × Fin 3) →₀ ℕ)) (1, 2) := by simp
  simp only [add_mul, mul_assoc, hcadd]
  rw [h0 _ (hY 0 0) m2 hm2_deg, h0 _ (hY 1 1) m2 hm2_deg, h0 _ (hY 2 2) m2 hm2_deg,
      h0 _ (hY 0 0) m3 hm3_deg, h0 _ (hY 1 1) m3 hm3_deg, h0 _ (hY 2 2) m3 hm3_deg,
      hX0 (0, 1) _ m2 hm2_01, hX0 (1, 2) _ m2 hm2_12, hX1 (0, 2) _ m2 hm2_02, hX0 (0, 1) _ m2 hm2_01,
      hX1 (0, 1) _ m3 hm3_01, hX1 (1, 2) _ m3 hm3_12, hX1 (0, 2) _ m3 hm3_02, hX1 (0, 1) _ m3 hm3_01,
      hsub2, hsub3a, hsub3b, hsub3c, hX1 (1, 2) _ _ h3a_12, hsub3d,
      h0 _ (hY 1 0) _ (by simp [map_add, Finsupp.degree_single]),
      h0 _ (hY 2 1) _ (by simp [map_add, Finsupp.degree_single]),
      h0 _ (hY 2 0) (Finsupp.single (0, 1) 1 + Finsupp.single (1, 2) 1) (by simp [map_add, Finsupp.degree_single])]
  simp

/-- Rank-1 `oddperm` identity for `n = 3`:
`oddperm (b rᵀ) = 3 * (b 0 * b 1 * b 2) * (r 0 * r 1 * r 2)`. -/
theorem prop_3_rank1_oddperm {R : Type*} [CommRing R] (b r : Fin 3 → R) :
    oddperm (Matrix.of fun i j : Fin 3 => b i * r j) =
      3 * (b 0 * b 1 * b 2) * (r 0 * r 1 * r 2) := by
  have hprod : ∀ σ : Equiv.Perm (Fin 3),
      ∏ i : Fin 3, (Matrix.of fun i j : Fin 3 => b i * r j) (σ i) i =
      (b 0 * b 1 * b 2) * (r 0 * r 1 * r 2) := by
    intro σ
    simp only [Matrix.of_apply, Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ b]
    simp [Fin.prod_univ_three]
  simp only [oddperm, hprod, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1)).card = 3 := by
    decide
  rw [hcard]; simp [nsmul_eq_mul]; ring

end Prop3

/-! ## Section 5: Proposition 4 Syzygies & 3-Part Kernel Decomposition -/

section Prop4

/-- Diagonal entries of `pathMat k n` are all `1`. -/
lemma pathMat_diag (k : Type*) [CommRing k] {n : ℕ} (a : Fin n) :
    pathMat k n a a = 1 := by
  simp only [pathMat, Matrix.sum_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    exact strictUpperU_pow_apply_eq_zero k n r a a (by omega)
  · intro h; exact absurd (Finset.mem_range.mpr a.pos) h

/-- Superdiagonal entries `(i, i + 1)` of `pathMat k n` equal `t_{i, i+1}`. -/
lemma pathMat_adj (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    pathMat k n i ⟨i.val + 1, hi⟩ = MvPolynomial.X (i, ⟨i.val + 1, hi⟩) := by
  simp only [pathMat, Matrix.sum_apply]
  rw [Finset.sum_eq_single 1]
  · have hlt : i < ⟨i.val + 1, hi⟩ := by change i.val < i.val + 1; omega
    simp [pow_one, strictUpperU, hlt]
  · intro r _ hr
    rcases r with _ | _ | r
    · have hne : i ≠ ⟨i.val + 1, hi⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    · exact absurd rfl hr
    · exact strictUpperU_pow_apply_eq_zero k n (r + 2) i ⟨i.val + 1, hi⟩ (by dsimp; omega)
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **Proposition 4, Syzygy family ① (Diagonal redundancy, `C(n, 2) * (n - 1)` relations)**:
In char 2, `t_{ij} P_{aa} + t_{ij} P_{bb} = 0`. -/
theorem prop_4_syzygy_diag (k : Type*) [CommRing k] [CharP k 2] {n : ℕ}
    (i j a b : Fin n) :
    MvPolynomial.X (i, j) * pathMat k n a a + MvPolynomial.X (i, j) * pathMat k n b b = 0 := by
  rw [pathMat_diag, pathMat_diag, mul_one, CharTwo.add_self_eq_zero]

/-- **Proposition 4, Syzygy family ② (Adjacent-edge swap, `C(n - 1, 2)` relations)**:
In char 2, `t_{i,i+1} P_{l,l+1} + t_{l,l+1} P_{i,i+1} = 0`. -/
theorem prop_4_syzygy_adj (k : Type*) [CommRing k] [CharP k 2] {n : ℕ}
    (i l : Fin n) (hi : i.val + 1 < n) (hl : l.val + 1 < n) :
    MvPolynomial.X (i, ⟨i.val + 1, hi⟩) * pathMat k n l ⟨l.val + 1, hl⟩ +
      MvPolynomial.X (l, ⟨l.val + 1, hl⟩) * pathMat k n i ⟨i.val + 1, hi⟩ = 0 := by
  rw [pathMat_adj k l hl, pathMat_adj k i hi]
  have hcomm : (MvPolynomial.X (l, ⟨l.val + 1, hl⟩) : MvPolynomial (Fin n × Fin n) k) *
      MvPolynomial.X (i, ⟨i.val + 1, hi⟩) =
      MvPolynomial.X (i, ⟨i.val + 1, hi⟩) * MvPolynomial.X (l, ⟨l.val + 1, hl⟩) := mul_comm _ _
  rw [hcomm]; exact CharTwo.add_self_eq_zero _

/-- **Proposition 4, Syzygy family ③ (`n = 4` long-path relation)**:
In char 2, `t_{01} P_{13} + t_{02} P_{23} + t_{13} P_{01} + t_{23} P_{02} = 0`. -/
theorem prop_4_syzygy_long_n4 (k : Type*) [CommRing k] [CharP k 2] :
    MvPolynomial.X ((0 : Fin 4), (1 : Fin 4)) * pathMat k 4 1 3 +
    MvPolynomial.X ((0 : Fin 4), (2 : Fin 4)) * pathMat k 4 2 3 +
    MvPolynomial.X ((1 : Fin 4), (3 : Fin 4)) * pathMat k 4 0 1 +
    MvPolynomial.X ((2 : Fin 4), (3 : Fin 4)) * pathMat k 4 0 2 = 0 := by
  have h2 : (2 : MvPolynomial (Fin 4 × Fin 4) k) = 0 := CharTwo.two_eq_zero
  have hp01 : pathMat k 4 0 1 = MvPolynomial.X ((0 : Fin 4), (1 : Fin 4)) := pathMat_adj k 0 (by decide)
  have hp23 : pathMat k 4 2 3 = MvPolynomial.X ((2 : Fin 4), (3 : Fin 4)) := pathMat_adj k 2 (by decide)
  have hp13 : pathMat k 4 1 3 =
      MvPolynomial.X ((1 : Fin 4), (3 : Fin 4)) +
      MvPolynomial.X ((1 : Fin 4), (2 : Fin 4)) * MvPolynomial.X ((2 : Fin 4), (3 : Fin 4)) := by
    simp only [pathMat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_succ, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      strictUpperU, Matrix.of_apply]
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hp02 : pathMat k 4 0 2 =
      MvPolynomial.X ((0 : Fin 4), (2 : Fin 4)) +
      MvPolynomial.X ((0 : Fin 4), (1 : Fin 4)) * MvPolynomial.X ((1 : Fin 4), (2 : Fin 4)) := by
    simp only [pathMat, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_succ, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      strictUpperU, Matrix.of_apply]
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  rw [hp01, hp23, hp13, hp02]
  linear_combination
    (MvPolynomial.X ((0 : Fin 4), (1 : Fin 4)) * MvPolynomial.X ((1 : Fin 4), (3 : Fin 4)) +
     MvPolynomial.X ((0 : Fin 4), (2 : Fin 4)) * MvPolynomial.X ((2 : Fin 4), (3 : Fin 4)) +
     MvPolynomial.X ((0 : Fin 4), (1 : Fin 4)) * MvPolynomial.X ((1 : Fin 4), (2 : Fin 4)) *
       MvPolynomial.X ((2 : Fin 4), (3 : Fin 4))) * h2

/-- **Proposition 4 three-part kernel count identity**:
`2 * (C(n, 2) * (n - 1) + C(n - 1, 2) + C(n - 2, 2)) + 7 * n = n^3 + 8` for all `n ≥ 2`. -/
theorem prop_4_kernel_decomp_arith (n : ℕ) (hn : 2 ≤ n) :
    2 * (Nat.choose n 2 * (n - 1) + Nat.choose (n - 1) 2 + Nat.choose (n - 2) 2) + 7 * n =
      n ^ 3 + 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega, Nat.choose_two_right]
  have h1 : 2 * ((m + 2) * (m + 1) / 2) = (m + 2) * (m + 1) := by
    have : 2 ∣ (m + 2) * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    exact Nat.mul_div_cancel' this
  have h2 : 2 * ((m + 1) * m / 2) = (m + 1) * m := by
    have : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    exact Nat.mul_div_cancel' this
  have h3 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      have : 2 ∣ (m' + 1) * m' := by
        rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      exact Nat.mul_div_cancel' this
  cases m with
  | zero => decide
  | succ m' =>
    simp only [Nat.add_sub_cancel] at h3 ⊢
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, h1, h2, h3]
    ring

end Prop4


/-! ## Section 6: Complete General-`n` Proof of Proposition 4 (`dim ker ℒ_eff = (n^3 - 7*n + 8)/2`) -/

section Prop4Complete

private lemma mvpoly_coeff_sum {σ k ι : Type*} [CommRing k] (s : Finset ι)
    (f : ι → MvPolynomial σ k) (m : σ →₀ ℕ) :
    (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add]
    exact congrArg ((f x).coeff m + ·) ih

private lemma finsupp_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → (α →₀ ℕ)) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Strict upper-triangular edges `i < j` in `Fin n`. -/
abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Upper-triangular pairs `a ≤ b` in `Fin n`. -/
abbrev PairLE (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

/-- Effective linearization map `ℒ_eff : (Edge n × PairLE n → k) →ₗ[k] k[t_{ij}]`. -/
noncomputable def linMapEff (k : Type*) [CommRing k] (n : ℕ) :
    (Edge n × PairLE n → k) →ₗ[k] MvPolynomial (Fin n × Fin n) k where
  toFun c := ∑ x : Edge n × PairLE n,
    MvPolynomial.C (c x) * (MvPolynomial.X x.1.1 * pathMat k n x.2.1.1 x.2.1.2)
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, Finset.mul_sum, mul_assoc]

/-- Right-side inverse identity `P(t) * (1 + U(t)) = 1` in char 2. -/
theorem pathMat_mul_one_add_strictUpperU (k : Type*) [CommRing k] [CharP k 2] (n : ℕ) :
    pathMat k n * (1 + strictUpperU k n) = 1 := by
  have hneg : -(strictUpperU k n) = strictUpperU k n := by
    ext i j; simp only [Matrix.neg_apply]; exact CharTwo.neg_eq _
  have hgeom : pathMat k n * (1 - strictUpperU k n) = 1 - (strictUpperU k n) ^ n := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    simp only [pathMat, Matrix.sum_mul]
    have hshift : ∑ r ∈ Finset.range n, (strictUpperU k n) ^ r * strictUpperU k n =
        ∑ r ∈ Finset.range n, (strictUpperU k n) ^ (r + 1) :=
      Finset.sum_congr rfl fun r _ => (pow_succ _ r).symm
    rw [hshift]
    simpa [pow_zero] using (Finset.sum_range_sub' (fun r => (strictUpperU k n) ^ r) n)
  rw [strictUpperU_pow_n_eq_zero, sub_zero] at hgeom
  rwa [sub_eq_add_neg, hneg] at hgeom

/-- General-`n` long-path syzygy: for every `a < c`,
`∑_{a < b < c} (t_{ab} P_{bc} + t_{bc} P_{ab}) = 0` in char 2. -/
theorem prop_4_syzygy_long_general (k : Type*) [CommRing k] [CharP k 2] {n : ℕ}
    (a c : Fin n) (hac : a < c) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c),
      (MvPolynomial.X (a, b) * pathMat k n b c + MvPolynomial.X (b, c) * pathMat k n a b) = 0 := by
  have hL : pathMat k n a c = ∑ b : Fin n, strictUpperU k n a b * pathMat k n b c := by
    have h1 := congrArg (fun M => M a c) (one_add_strictUpperU_mul_pathMat k n)
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply,
        Matrix.one_apply_ne (ne_of_lt hac)] at h1
    exact (CharTwo.add_eq_zero.mp h1)
  have hR : pathMat k n a c = ∑ b : Fin n, pathMat k n a b * strictUpperU k n b c := by
    have h1 := congrArg (fun M => M a c) (pathMat_mul_one_add_strictUpperU k n)
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
        Matrix.one_apply_ne (ne_of_lt hac)] at h1
    exact (CharTwo.add_eq_zero.mp h1)
  have hLR : ∑ b : Fin n, strictUpperU k n a b * pathMat k n b c +
      ∑ b : Fin n, pathMat k n a b * strictUpperU k n b c = 0 := by
    rw [← hL, ← hR, CharTwo.add_self_eq_zero]
  have hP0 : ∀ x y : Fin n, y < x → pathMat k n x y = 0 := fun x y hxy => by
    simp only [pathMat, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun r _ => strictUpperU_pow_apply_eq_zero k n r x y (by
      have : y.val < x.val := hxy; omega)
  have hL_split : ∑ b : Fin n, strictUpperU k n a b * pathMat k n b c =
      MvPolynomial.X (a, c) +
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c), MvPolynomial.X (a, b) * pathMat k n b c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hc_term : strictUpperU k n a c * pathMat k n c c = MvPolynomial.X (a, c) := by
      simp [strictUpperU, hac, pathMat_diag]
    rw [hc_term]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase c) (fun b : Fin n => a < b ∧ b < c)]
    have hrest : ∑ b ∈ (Finset.univ.erase c).filter (fun b : Fin n => ¬(a < b ∧ b < c)),
        strictUpperU k n a b * pathMat k n b c = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_filter, Finset.mem_erase] at hb
      by_cases hab : a < b
      · have hcb : c < b := lt_of_le_of_ne (le_of_not_gt fun hbc => hb.2 ⟨hab, hbc⟩) (Ne.symm hb.1.1)
        rw [hP0 b c hcb, mul_zero]
      · simp [strictUpperU, hab]
    rw [hrest, add_zero]
    refine Finset.sum_congr ?_ fun b hb => ?_
    · ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨ne_of_lt h.2, h⟩
    · rw [Finset.mem_filter] at hb; simp [strictUpperU, hb.2.1]
  have hR_split : ∑ b : Fin n, pathMat k n a b * strictUpperU k n b c =
      MvPolynomial.X (a, c) +
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c), MvPolynomial.X (b, c) * pathMat k n a b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have ha_term : pathMat k n a a * strictUpperU k n a c = MvPolynomial.X (a, c) := by
      simp [strictUpperU, hac, pathMat_diag]
    rw [ha_term]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase a) (fun b : Fin n => a < b ∧ b < c)]
    have hrest : ∑ b ∈ (Finset.univ.erase a).filter (fun b : Fin n => ¬(a < b ∧ b < c)),
        pathMat k n a b * strictUpperU k n b c = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_filter, Finset.mem_erase] at hb
      by_cases hbc : b < c
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt fun hab => hb.2 ⟨hab, hbc⟩) hb.1.1
        rw [hP0 a b hba, zero_mul]
      · simp [strictUpperU, hbc]
    rw [hrest, add_zero]
    refine Finset.sum_congr ?_ fun b hb => ?_
    · ext b; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨ne_of_gt h.1, h⟩
    · rw [Finset.mem_filter] at hb; simp [strictUpperU, hb.2.2, mul_comm]
  rw [hL_split, hR_split] at hLR
  rw [Finset.sum_add_distrib]
  have h2 : (2 : MvPolynomial (Fin n × Fin n) k) = 0 := CharTwo.two_eq_zero
  linear_combination hLR - MvPolynomial.X (a, c) * h2

/-- Contiguous adjacent-edge chain monomial `m_{ab} = ∏_{a ≤ s < b} t_{s, s+1}`. -/
noncomputable def chainMon {n : ℕ} (a b : Fin n) : (Fin n × Fin n) →₀ ℕ :=
  ∑ s : Fin (b.val - a.val),
    Finsupp.single ((⟨a.val + s.val, by omega⟩ : Fin n), (⟨a.val + s.val + 1, by omega⟩ : Fin n)) 1

/-- Value of `chainMon a b` at any pair `(u, v)`. -/
lemma chainMon_apply {n : ℕ} (a b : Fin n) (u v : Fin n) :
    chainMon a b (u, v) = if v.val = u.val + 1 ∧ a.val ≤ u.val ∧ u.val < b.val then 1 else 0 := by
  classical
  simp only [chainMon, finsupp_sum_apply, Finsupp.single_apply]
  by_cases h : v.val = u.val + 1 ∧ a.val ≤ u.val ∧ u.val < b.val
  · simp only [h]
    let s0 : Fin (b.val - a.val) := ⟨u.val - a.val, by omega⟩
    rw [Finset.sum_eq_single s0]
    · have hp : ((⟨a.val + s0.val, by omega⟩ : Fin n), (⟨a.val + s0.val + 1, by omega⟩ : Fin n)) = (u, v) := by
        ext <;> simp [s0] <;> omega
      simp [hp]
    · intro s _ hs
      have hne : ((⟨a.val + s.val, by omega⟩ : Fin n), (⟨a.val + s.val + 1, by omega⟩ : Fin n)) ≠ (u, v) := by
        intro heq
        have h1 : a.val + s.val = u.val := congrArg (fun p : Fin n × Fin n => p.1.val) heq
        exact hs (Fin.ext (by dsimp [s0]; omega))
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ s0) hmem
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hne : ((⟨a.val + s.val, by omega⟩ : Fin n), (⟨a.val + s.val + 1, by omega⟩ : Fin n)) ≠ (u, v) := by
      intro heq
      have h1 : a.val + s.val = u.val := congrArg (fun p : Fin n × Fin n => p.1.val) heq
      have h2 : a.val + s.val + 1 = v.val := congrArg (fun p : Fin n × Fin n => p.2.val) heq
      exact h ⟨by omega, by omega, by omega⟩
    simp [hne]

lemma chainMon_self {n : ℕ} (a : Fin n) : chainMon a a = 0 := by
  ext ⟨u, v⟩; rw [chainMon_apply]; simp

lemma chainMon_succ {n : ℕ} (a b : Fin n) (hab : a < b) :
    Finsupp.single (a, (⟨a.val + 1, by omega⟩ : Fin n)) 1 + chainMon ⟨a.val + 1, by omega⟩ b =
      chainMon a b := by
  ext ⟨u, v⟩
  simp only [Finsupp.add_apply, Finsupp.single_apply, chainMon_apply]
  have hab' : a.val < b.val := hab
  by_cases h1 : (a, (⟨a.val + 1, by omega⟩ : Fin n)) = (u, v)
  · have hu : u.val = a.val := (congrArg (fun p : Fin n × Fin n => p.1.val) h1).symm
    have hv : v.val = a.val + 1 := (congrArg (fun p : Fin n × Fin n => p.2.val) h1).symm
    simp [h1, hu, hv, hab']
  · simp only [h1, ite_false, zero_add]
    by_cases h2 : v.val = u.val + 1 ∧ a.val + 1 ≤ u.val ∧ u.val < b.val
    · have h3 : v.val = u.val + 1 ∧ a.val ≤ u.val ∧ u.val < b.val := ⟨h2.1, by omega, h2.2.2⟩
      simp only [h2, h3]
    · have h3 : ¬(v.val = u.val + 1 ∧ a.val ≤ u.val ∧ u.val < b.val) := by
        intro ⟨hv, hau, hub⟩
        by_cases heq : u.val = a.val
        · exact h1 (by ext <;> simp <;> omega)
        · exact h2 ⟨hv, by omega, hub⟩
      simp only [h2, h3, ite_false]

lemma chainMon_eq_iff {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d) :
    chainMon a b = chainMon c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have ha : chainMon c d (a, ⟨a.val + 1, by omega⟩) = 1 := by
      rw [← h, chainMon_apply]; simp [show a.val < b.val from hab]
    have hc : chainMon a b (c, ⟨c.val + 1, by omega⟩) = 1 := by
      rw [h, chainMon_apply]; simp [show c.val < d.val from hcd]
    rw [chainMon_apply] at ha hc
    have hca : c.val ≤ a.val := by by_contra h'; simp [h'] at ha
    have hac : a.val ≤ c.val := by by_contra h'; simp [h'] at hc
    have hb1 : chainMon c d (⟨b.val - 1, by omega⟩, b) = 1 := by
      rw [← h, chainMon_apply]; have : a.val < b.val := hab; simp; omega
    have hd1 : chainMon a b (⟨d.val - 1, by omega⟩, d) = 1 := by
      rw [h, chainMon_apply]; have : c.val < d.val := hcd; simp; omega
    rw [chainMon_apply] at hb1 hd1
    have hbd : b.val - 1 < d.val := by by_contra h'; simp [h'] at hb1
    have hdb : d.val - 1 < b.val := by by_contra h'; simp [h'] at hd1
    have : a.val < b.val := hab
    have : c.val < d.val := hcd
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Key monomial lemma: for any monomial `m` supported only on adjacent edges,
`((U^r) a b).coeff m = 1` iff `b = a + r` and `m = chainMon a b`. -/
lemma strictUpperU_pow_coeff_adj_only (k : Type*) [CommRing k] (n : ℕ) :
    ∀ (r : ℕ) (a b : Fin n) (m : (Fin n × Fin n) →₀ ℕ),
      (∀ p : Fin n × Fin n, m p ≠ 0 → p.2.val = p.1.val + 1) →
      (((strictUpperU k n) ^ r) a b).coeff m =
        if b.val = a.val + r ∧ m = chainMon a b then 1 else 0 := by
  intro r
  induction r with
  | zero =>
    intro a b m _
    by_cases hab : a = b
    · subst hab; simp [chainMon_self, MvPolynomial.coeff_one, eq_comm]
    · have hne : b.val ≠ a.val := fun h => hab (Fin.ext h.symm)
      simp [Matrix.one_apply_ne hab, hne]
  | succ r ih =>
    intro a b m hadj
    rw [pow_succ', Matrix.mul_apply, mvpoly_coeff_sum]
    by_cases ha1 : a.val + 1 < n
    · let a1 : Fin n := ⟨a.val + 1, ha1⟩
      rw [Finset.sum_eq_single a1]
      · have hlt : a < a1 := by change a.val < a.val + 1; omega
        have hU : strictUpperU k n a a1 = MvPolynomial.X (a, a1) := by simp [strictUpperU, hlt]
        rw [hU, MvPolynomial.coeff_X_mul']
        by_cases hmem : (a, a1) ∈ m.support
        · simp only [hmem, ite_true]
          have hadj' : ∀ p : Fin n × Fin n, ((m - Finsupp.single (a, a1) 1 : (Fin n × Fin n) →₀ ℕ) p) ≠ 0 → p.2.val = p.1.val + 1 := by
            intro p hp
            apply hadj p
            intro h0; exact hp (by simp [Finsupp.tsub_apply, h0])
          rw [ih a1 b (m - Finsupp.single (a, a1) 1) hadj']
          have h1 : m (a, a1) ≠ 0 := Finsupp.mem_support_iff.mp hmem
          have hiff : (b.val = a1.val + r ∧ m - Finsupp.single (a, a1) 1 = chainMon a1 b) ↔
              (b.val = a.val + (r + 1) ∧ m = chainMon a b) := by
            constructor
            · rintro ⟨hb, hm⟩
              have hab : a < b := by change a.val < b.val; dsimp [a1] at hb; omega
              refine ⟨by dsimp [a1] at hb; omega, ?_⟩
              rw [← chainMon_succ a b hab, ← hm]
              ext p; simp only [a1, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hp
              · subst hp; dsimp [a1] at h1; omega
              · omega
            · rintro ⟨hb, rfl⟩
              have hab : a < b := by change a.val < b.val; omega
              refine ⟨by dsimp [a1]; omega, ?_⟩
              rw [← chainMon_succ a b hab]
              ext p; simp only [a1, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
              split_ifs <;> omega
          simp [hiff]
        · simp only [hmem, ite_false]
          have hne : ¬(b.val = a.val + (r + 1) ∧ m = chainMon a b) := by
            rintro ⟨hb, rfl⟩
            apply hmem
            rw [Finsupp.mem_support_iff, chainMon_apply]
            simp [a1]; omega
          simp [hne]
      · intro x _ hx
        by_cases hax : a < x
        · have hU : strictUpperU k n a x = MvPolynomial.X (a, x) := by simp [strictUpperU, hax]
          rw [hU, MvPolynomial.coeff_X_mul']
          have hnot : (a, x) ∉ m.support := by
            intro hmem
            have h1 := hadj (a, x) (Finsupp.mem_support_iff.mp hmem)
            exact hx (Fin.ext (by dsimp [a1]; exact h1))
          simp [hnot]
        · simp [strictUpperU, hax]
      · intro h; exact absurd (Finset.mem_univ a1) h
    · have hzero : ∑ x : Fin n, (strictUpperU k n a x * (strictUpperU k n ^ r) x b).coeff m = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hnot : ¬ (a < x) := fun h => ha1 (by have : a.val < x.val := h; have : x.val < n := x.isLt; omega)
        simp [strictUpperU, hnot]
      have hne : ¬(b.val = a.val + (r + 1) ∧ m = chainMon a b) := fun ⟨hb, _⟩ => ha1 (by omega)
      rw [hzero]; simp [hne]

/-- For any adjacent-only monomial `m` and `a ≤ b`, `(pathMat k n a b).coeff m = 1` iff `m = chainMon a b`. -/
lemma pathMat_coeff_adj_only (k : Type*) [CommRing k] {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    (m : (Fin n × Fin n) →₀ ℕ) (hadj : ∀ p : Fin n × Fin n, m p ≠ 0 → p.2.val = p.1.val + 1) :
    (pathMat k n a b).coeff m = if m = chainMon a b then 1 else 0 := by
  simp only [pathMat, Matrix.sum_apply]
  rw [mvpoly_coeff_sum]
  rw [Finset.sum_eq_single (b.val - a.val)]
  · rw [strictUpperU_pow_coeff_adj_only k n (b.val - a.val) a b m hadj]
    have hab' : a.val ≤ b.val := hab
    have hba : b.val = a.val + (b.val - a.val) := by omega
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨hba, h3⟩ h1
    · rfl
  · intro r _ hr
    rw [strictUpperU_pow_coeff_adj_only k n r a b m hadj]
    have hne : b.val ≠ a.val + r := by omega
    simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- For `a < b`, the constant term of `pathMat k n a b` is `0`. -/
lemma pathMat_coeff_zero (k : Type*) [CommRing k] {n : ℕ} (a b : Fin n) (hab : a < b) :
    (pathMat k n a b).coeff 0 = 0 := by
  rw [pathMat_coeff_adj_only k a b (le_of_lt hab) 0 (by simp)]
  have hne : (0 : (Fin n × Fin n) →₀ ℕ) ≠ chainMon a b := by
    intro h
    have h1 := congrArg (fun f : (Fin n × Fin n) →₀ ℕ => f (a, ⟨a.val + 1, by omega⟩)) h
    rw [chainMon_apply] at h1
    simp [show a.val < b.val from hab] at h1
  simp [hne]

/-- For `a < b` and `e : Edge n`, the degree-1 coefficient `(pathMat k n a b).coeff (single e 1)`
is `1` iff `e = (a, b)`. -/
lemma pathMat_coeff_single (k : Type*) [CommRing k] {n : ℕ} (a b : Fin n) (hab : a < b)
    (e : Fin n × Fin n) :
    (pathMat k n a b).coeff (Finsupp.single e 1) = if e = (a, b) then 1 else 0 := by
  simp only [pathMat, Matrix.sum_apply]
  rw [mvpoly_coeff_sum, Finset.sum_eq_single 1]
  · simp [pow_one, strictUpperU, hab, MvPolynomial.coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0), eq_comm]
  · intro r _ hr
    have hhom := strictUpperU_pow_isHomogeneous k n r a b
    by_contra hc
    have hdeg : (Finsupp.single e 1).degree = r := by
      simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def] using hhom hc
    simp [Finsupp.degree_single] at hdeg
    exact hr hdeg.symm
  · intro h; exact absurd (Finset.mem_range.mpr (by have : a.val < b.val := hab; omega)) h

/-- Coefficient of `linMapEff k n c` at monomial `m`. -/
lemma linMapEff_coeff (k : Type*) [CommRing k] {n : ℕ}
    (c : Edge n × PairLE n → k) (m : (Fin n × Fin n) →₀ ℕ) :
    (linMapEff k n c).coeff m =
      ∑ x : Edge n × PairLE n,
        c x * (if x.1.1 ∈ m.support then (pathMat k n x.2.1.1 x.2.1.2).coeff (m - Finsupp.single x.1.1 1) else 0) := by
  simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mvpoly_coeff_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']

/-- Helper: index types for the 3-part kernel decomposition. -/
abbrev DiagIdx (n : ℕ) := Edge n × { a : Fin n // a.val ≠ 0 }
abbrev AdjPairIdx (n : ℕ) := { p : Fin (n - 1) × Fin (n - 1) // p.1 < p.2 }
abbrev LongSpanIdx (n : ℕ) := { p : Fin n × Fin n // p.1.val + 3 ≤ p.2.val }

/-- Projection from `ker (linMapEff k n)` to the 3-part coordinate space. -/
noncomputable def kerProj (k : Type*) [CommRing k] (n : ℕ) :
    LinearMap.ker (linMapEff k n) →ₗ[k] (DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n → k) where
  toFun v idx := match idx with
    | Sum.inl ⟨e, a⟩ => v.1 (e, ⟨(a.1, a.1), le_refl _⟩)
    | Sum.inr (Sum.inl ⟨⟨i, l⟩, _⟩) =>
        v.1 (⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩,
             ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val ≤ l.val + 1; omega⟩)
    | Sum.inr (Sum.inr ⟨⟨a, c⟩, h⟩) =>
        v.1 (⟨(a, ⟨a.val + 1, by dsimp at h; omega⟩), by change a.val < a.val + 1; omega⟩,
             ⟨(⟨a.val + 1, by dsimp at h; omega⟩, c), by change a.val + 1 ≤ c.val; dsimp at h; omega⟩)
  map_add' _ _ := by ext idx; rcases idx with ⟨e, a⟩ | ⟨⟨i, l⟩, _⟩ | ⟨⟨a, c⟩, _⟩ <;> rfl
  map_smul' _ _ := by ext idx; rcases idx with ⟨e, a⟩ | ⟨⟨i, l⟩, _⟩ | ⟨⟨a, c⟩, _⟩ <;> rfl

/-- Combinatorial uniqueness for adjacent-only monomials:
If `single (i, i+1) 1 + chainMon a b = single (i', i'+1) 1 + chainMon u v`
with `a + 2 ≤ b`, `u + 2 ≤ v`, `i + 1 ≠ a`, and `i' ≠ i`,
then `i = b`, `i' = a`, `u = a + 1`, and `v = b + 1`. -/
lemma single_add_chainMon_eq_single_add_chainMon {n : ℕ}
    (i i1 a b i' i'1 u v : Fin n)
    (hi1 : i1.val = i.val + 1) (hi'1 : i'1.val = i'.val + 1)
    (hab : a.val + 2 ≤ b.val) (huv : u.val + 2 ≤ v.val)
    (hleft : i.val + 1 ≠ a.val) (hne : i'.val ≠ i.val)
    (hm : Finsupp.single (i, i1) 1 + chainMon a b = Finsupp.single (i', i'1) 1 + chainMon u v) :
    i.val = b.val ∧ i'.val = a.val ∧ u.val = a.val + 1 ∧ v.val = b.val + 1 := by
  have heval : ∀ (s : ℕ) (hs : s + 1 < n),
      (if i.val = s then 1 else 0) + (if a.val ≤ s ∧ s < b.val then 1 else 0) =
      (if i'.val = s then 1 else 0) + (if u.val ≤ s ∧ s < v.val then 1 else 0) := by
    intro s hs
    have h := congrArg (fun f : (Fin n × Fin n) →₀ ℕ => f (⟨s, by omega⟩, ⟨s + 1, hs⟩)) hm
    simp only [Finsupp.add_apply, Finsupp.single_apply, chainMon_apply] at h
    have h1 : ((i, i1) = (⟨s, by omega⟩, ⟨s + 1, hs⟩)) ↔ i.val = s := by
      constructor
      · intro h'; exact congrArg (fun p : Fin n × Fin n => p.1.val) h'
      · intro h'; exact Prod.ext (Fin.ext h') (Fin.ext (by dsimp; omega))
    have h2 : ((i', i'1) = (⟨s, by omega⟩, ⟨s + 1, hs⟩)) ↔ i'.val = s := by
      constructor
      · intro h'; exact congrArg (fun p : Fin n × Fin n => p.1.val) h'
      · intro h'; exact Prod.ext (Fin.ext h') (Fin.ext (by dsimp; omega))
    simp only [h1, h2, true_and] at h
    exact h
  have hi_eval := heval i.val (by omega)
  have hnot_in : ¬(a.val ≤ i.val ∧ i.val < b.val) := by
    split_ifs at hi_eval <;> omega
  have hi_in_uv : u.val ≤ i.val ∧ i.val < v.val := by
    split_ifs at hi_eval <;> omega
  have hi_eq_b : i.val = b.val := by
    by_contra hne_b
    rcases (show u.val < i.val ∨ i.val + 1 < v.val by omega) with hui | hiv
    · have h := heval (i.val - 1) (by omega)
      split_ifs at h <;> omega
    · have h := heval (i.val + 1) (by omega)
      split_ifs at h <;> omega
  have hi'_eval := heval i'.val (by omega)
  have hi'_in_ab : a.val ≤ i'.val ∧ i'.val < b.val := by
    split_ifs at hi'_eval <;> omega
  have hi'_not_uv : ¬(u.val ≤ i'.val ∧ i'.val < v.val) := by
    split_ifs at hi'_eval <;> omega
  have hi'_eq_a : i'.val = a.val := by
    by_contra hne_a
    have h := heval a.val (by omega)
    split_ifs at h <;> omega
  have hu_eq : u.val = a.val + 1 := by
    have h := heval (a.val + 1) (by omega)
    split_ifs at h <;> omega
  have hv_eq : v.val = b.val + 1 := by
    by_contra hne_v
    have h := heval (b.val + 1) (by omega)
    split_ifs at h <;> omega
  exact ⟨hi_eq_b, hi'_eq_a, hu_eq, hv_eq⟩

/-- Injectivity of `kerProj`: Steps 1, 2, 4b, 4a of the elementary proof! -/
lemma kerProj_injective (k : Type*) [CommRing k] [CharP k 2] (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (kerProj k n) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, hc⟩ hproj
  apply Subtype.ext
  have hker : linMapEff k n c = 0 := hc
  have hcoeff : ∀ m, (linMapEff k n c).coeff m = 0 := fun m => by rw [hker]; simp
  have hproj_diag : ∀ (e : Edge n) (a : Fin n), a.val ≠ 0 → c (e, ⟨(a, a), le_refl _⟩) = 0 := fun e a ha =>
    congrArg (fun f => f (Sum.inl (e, ⟨a, ha⟩))) hproj
  have hproj_adj : ∀ (i l : Fin (n - 1)) (hil : i < l),
      c (⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩,
         ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val ≤ l.val + 1; omega⟩) = 0 := fun i l hil =>
    congrArg (fun f => f (Sum.inr (Sum.inl ⟨(i, l), hil⟩))) hproj
  have hproj_long : ∀ (a c' : Fin n) (h : a.val + 3 ≤ c'.val),
      c (⟨(a, ⟨a.val + 1, by omega⟩), by change a.val < a.val + 1; omega⟩,
         ⟨(⟨a.val + 1, by omega⟩, c'), by change a.val + 1 ≤ c'.val; omega⟩) = 0 := fun a c' h =>
    congrArg (fun f => f (Sum.inr (Sum.inr ⟨(a, c'), h⟩))) hproj
  -- Step 1: All diagonal entries `c (e, (a, a)) = 0` (extract coeff of `single e 1`)
  have hdiag0 : ∀ (e : Edge n) (a : Fin n), c (e, ⟨(a, a), le_refl _⟩) = 0 := by
    intro e a
    by_cases ha : a.val = 0
    · have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha
      rw [ha0]
      have h1 := hcoeff (Finsupp.single e.1 1)
      rw [linMapEff_coeff] at h1
      have hsum : ∑ x : Edge n × PairLE n,
          c x * (if x.1.1 ∈ (Finsupp.single e.1 1).support then
            (pathMat k n x.2.1.1 x.2.1.2).coeff (Finsupp.single e.1 1 - Finsupp.single x.1.1 1) else 0) =
          c (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩) := by
        rw [Finset.sum_eq_single (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩)]
        · simp [pathMat_diag]
        · rintro ⟨e', ⟨⟨u, v⟩, huv⟩⟩ _ hne
          by_cases he : e' = e
          · subst e'
            by_cases huv_eq : u = v
            · subst huv_eq
              have hu0 : u.val ≠ 0 := fun hu => hne
                (Prod.ext rfl (Subtype.ext (Prod.ext (Fin.ext hu) (Fin.ext hu))))
              rw [hproj_diag e u hu0, zero_mul]
            · have hlt : u < v := lt_of_le_of_ne huv huv_eq
              simp [pathMat_coeff_zero k u v hlt]
          · have hne1 : e'.1 ≠ e.1 := fun h => he (Subtype.ext h)
            simp [hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at h1; exact h1
    · exact hproj_diag e a ha
  -- Step 2: Degree-2 coefficients give `c (e, e) = 0` and `c (e1, e2) = c (e2, e1)`
  have hsymm : ∀ (e1 e2 : Edge n),
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = if e1 = e2 then 0 else c (e2, ⟨e1.1, le_of_lt e1.2⟩) := by
    intro e1 e2
    by_cases heq : e1 = e2
    · subst heq; simp only [ite_true]
      have h1 := hcoeff (Finsupp.single e1.1 2)
      rw [linMapEff_coeff] at h1
      have hsum : ∑ x : Edge n × PairLE n,
          c x * (if x.1.1 ∈ (Finsupp.single e1.1 2).support then
            (pathMat k n x.2.1.1 x.2.1.2).coeff (Finsupp.single e1.1 2 - Finsupp.single x.1.1 1) else 0) =
          c (e1, ⟨e1.1, le_of_lt e1.2⟩) := by
        rw [Finset.sum_eq_single (e1, ⟨e1.1, le_of_lt e1.2⟩)]
        · have hsub : Finsupp.single e1.1 2 - Finsupp.single e1.1 1 = Finsupp.single e1.1 1 := by
            ext p; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
          simp [hsub, pathMat_coeff_single k e1.1.1 e1.1.2 e1.2]
        · rintro ⟨e', ⟨⟨u, v⟩, huv⟩⟩ _ hne
          by_cases he : e' = e1
          · subst e'
            by_cases huv_eq : u = v
            · subst huv_eq; rw [hdiag0 e1 u, zero_mul]
            · have hlt : u < v := lt_of_le_of_ne huv huv_eq
              have hsub : Finsupp.single e1.1 2 - Finsupp.single e1.1 1 = Finsupp.single e1.1 1 := by
                ext p; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
              have hne_uv : e1.1 ≠ (u, v) := fun h => hne (Prod.ext rfl (Subtype.ext h.symm))
              simp [hsub, pathMat_coeff_single k u v hlt, hne_uv]
          · have hne1 : e'.1 ≠ e1.1 := fun h => he (Subtype.ext h)
            simp [hne1]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at h1; exact h1
    · simp only [heq, ite_false]
      have h1 := hcoeff (Finsupp.single e1.1 1 + Finsupp.single e2.1 1)
      rw [linMapEff_coeff] at h1
      let x1 : Edge n × PairLE n := (e1, ⟨e2.1, le_of_lt e2.2⟩)
      let x2 : Edge n × PairLE n := (e2, ⟨e1.1, le_of_lt e1.2⟩)
      have hx12 : x1 ≠ x2 := fun h => heq (congrArg Prod.fst h)
      have hsub1 : (Finsupp.single e1.1 1 + Finsupp.single e2.1 1) - Finsupp.single e1.1 1 = Finsupp.single e2.1 1 := by
        ext p; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      have hsub2 : (Finsupp.single e1.1 1 + Finsupp.single e2.1 1) - Finsupp.single e2.1 1 = Finsupp.single e1.1 1 := by
        ext p; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      have hmem1 : e1.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support := by
        rw [Finsupp.mem_support_iff]; simp
      have hmem2 : e2.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support := by
        rw [Finsupp.mem_support_iff]; simp
      have hsum : ∑ x : Edge n × PairLE n,
          c x * (if x.1.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support then
            (pathMat k n x.2.1.1 x.2.1.2).coeff ((Finsupp.single e1.1 1 + Finsupp.single e2.1 1) - Finsupp.single x.1.1 1) else 0) =
          c x1 + c x2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx12.symm, Finset.mem_univ x2⟩)]
        have ht1 : c x1 * (if x1.1.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support then
            (pathMat k n x1.2.1.1 x1.2.1.2).coeff ((Finsupp.single e1.1 1 + Finsupp.single e2.1 1) - Finsupp.single x1.1.1 1) else 0) = c x1 := by
          simp [x1, hmem1, hsub1, pathMat_coeff_single k e2.1.1 e2.1.2 e2.2]
        have ht2 : c x2 * (if x2.1.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support then
            (pathMat k n x2.2.1.1 x2.2.1.2).coeff ((Finsupp.single e1.1 1 + Finsupp.single e2.1 1) - Finsupp.single x2.1.1 1) else 0) = c x2 := by
          simp [x2, hmem2, hsub2, pathMat_coeff_single k e1.1.1 e1.1.2 e1.2]
        have hrest : ∑ x ∈ (Finset.univ.erase x1).erase x2,
            c x * (if x.1.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support then
              (pathMat k n x.2.1.1 x.2.1.2).coeff ((Finsupp.single e1.1 1 + Finsupp.single e2.1 1) - Finsupp.single x.1.1 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun ⟨e', ⟨⟨u, v⟩, huv⟩⟩ hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          by_cases huv_eq : u = v
          · subst huv_eq; rw [hdiag0 e' u, zero_mul]
          · have hlt : u < v := lt_of_le_of_ne huv huv_eq
            by_cases he1 : e' = e1
            · subst e'
              have hne_uv : e2.1 ≠ (u, v) := fun h => hx.2.1 (Prod.ext rfl (Subtype.ext h.symm))
              simp [hmem1, hsub1, pathMat_coeff_single k u v hlt, hne_uv]
            · by_cases he2 : e' = e2
              · subst e'
                have hne_uv : e1.1 ≠ (u, v) := fun h => hx.1 (Prod.ext rfl (Subtype.ext h.symm))
                simp [hmem2, hsub2, pathMat_coeff_single k u v hlt, hne_uv]
              · have hnot : e'.1 ∉ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support := by
                  rw [Finsupp.mem_support_iff]; simp [
                    show e1.1 ≠ e'.1 from fun h => he1 (Subtype.ext h.symm),
                    show e2.1 ≠ e'.1 from fun h => he2 (Subtype.ext h.symm)]
                simp [hnot]
        rw [ht1, ht2, hrest, add_zero, add_comm]
      rw [hsum] at h1
      exact CharTwo.add_eq_zero.mp h1
  -- All adjacent-adjacent entries vanish
  have hadj_adj : ∀ (e1 e2 : Edge n), e1.1.2.val = e1.1.1.val + 1 → e2.1.2.val = e2.1.1.val + 1 →
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = 0 := by
    intro e1 e2 h1 h2
    by_cases heq : e1 = e2
    · rw [hsymm e1 e2]; simp [heq]
    · have hne : e1.1.1.val ≠ e2.1.1.val := fun h => heq (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext (by omega))))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpair : (e1, (⟨e2.1, le_of_lt e2.2⟩ : PairLE n)) =
            (⟨(⟨e1.1.1.val, by omega⟩, ⟨e1.1.1.val + 1, by omega⟩), by change e1.1.1.val < e1.1.1.val + 1; omega⟩,
             ⟨(⟨e2.1.1.val, by omega⟩, ⟨e2.1.1.val + 1, by omega⟩), by change e2.1.1.val ≤ e2.1.1.val + 1; omega⟩) :=
          Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext h1))) (Subtype.ext (Prod.ext rfl (Fin.ext h2)))
        rw [hpair]; exact hproj_adj ⟨e1.1.1.val, by omega⟩ ⟨e2.1.1.val, by omega⟩ hlt
      · rw [hsymm e1 e2]; simp only [heq, ite_false]
        have hpair : (e2, (⟨e1.1, le_of_lt e1.2⟩ : PairLE n)) =
            (⟨(⟨e2.1.1.val, by omega⟩, ⟨e2.1.1.val + 1, by omega⟩), by change e2.1.1.val < e2.1.1.val + 1; omega⟩,
             ⟨(⟨e1.1.1.val, by omega⟩, ⟨e1.1.1.val + 1, by omega⟩), by change e1.1.1.val ≤ e1.1.1.val + 1; omega⟩) :=
          Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext h2))) (Subtype.ext (Prod.ext rfl (Fin.ext h1)))
        rw [hpair]; exact hproj_adj ⟨e2.1.1.val, by omega⟩ ⟨e1.1.1.val, by omega⟩ hgt
  -- Step 3 (was 4b): All adjacent × non-adjacent entries vanish!
  have hadj_nonadj : ∀ (e1 e2 : Edge n), e1.1.2.val = e1.1.1.val + 1 → e2.1.1.val + 2 ≤ e2.1.2.val →
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = 0 := by
    intro e1 e2 h1 h2
    -- Case 4: e1.1.1 + 1 = e2.1.1 (already in LongSpanIdx!)
    by_cases hleft : e1.1.1.val + 1 = e2.1.1.val
    · have hspan : e1.1.1.val + 3 ≤ e2.1.2.val := by omega
      have hpair : (e1, (⟨e2.1, le_of_lt e2.2⟩ : PairLE n)) =
          (⟨(e1.1.1, ⟨e1.1.1.val + 1, by omega⟩), by change e1.1.1.val < e1.1.1.val + 1; omega⟩,
           ⟨(⟨e1.1.1.val + 1, by omega⟩, e2.1.2), by change e1.1.1.val + 1 ≤ e2.1.2.val; omega⟩) :=
        Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext h1))) (Subtype.ext (Prod.ext (Fin.ext hleft.symm) rfl))
      rw [hpair]; exact hproj_long e1.1.1 e2.1.2 hspan
    · -- Evaluate at adjacent-only monomial `m = single e1 1 + chainMon e2.1.1 e2.1.2`
      let m : (Fin n × Fin n) →₀ ℕ := Finsupp.single e1.1 1 + chainMon e2.1.1 e2.1.2
      have hm_adj : ∀ p : Fin n × Fin n, m p ≠ 0 → p.2.val = p.1.val + 1 := by
        intro ⟨u, v⟩ hp
        by_contra hne
        apply hp
        simp only [m, Finsupp.add_apply, Finsupp.single_apply, chainMon_apply]
        have h1' : e1.1 ≠ (u, v) := fun h => hne (by
          have ha1 := congrArg (fun p : Fin n × Fin n => p.1.val) h
          have ha2 := congrArg (fun p : Fin n × Fin n => p.2.val) h
          omega)
        simp [h1', hne]
      have hterm_zero : ∀ x : Edge n × PairLE n,
          x ≠ (e1, ⟨e2.1, le_of_lt e2.2⟩) →
          c x * (if x.1.1 ∈ m.support then (pathMat k n x.2.1.1 x.2.1.2).coeff (m - Finsupp.single x.1.1 1) else 0) = 0 := by
        rintro ⟨e', ⟨⟨u, v⟩, huv⟩⟩ hne
        by_cases huv_eq : u = v
        · subst huv_eq; rw [hdiag0 e' u, zero_mul]
        · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
          by_cases hmem : e'.1 ∈ m.support
          · simp only [hmem, ite_true]
            have he'_adj : e'.1.2.val = e'.1.1.val + 1 := hm_adj e'.1 (Finsupp.mem_support_iff.mp hmem)
            by_cases huv_adj : v.val = u.val + 1
            · rw [hadj_adj e' ⟨(u, v), huv_lt⟩ he'_adj huv_adj, zero_mul]
            · have hadj_sub : ∀ p : Fin n × Fin n, ((m - Finsupp.single e'.1 1 : (Fin n × Fin n) →₀ ℕ) p) ≠ 0 → p.2.val = p.1.val + 1 :=
                fun p hp => hm_adj p (fun h0 => hp (by simp [Finsupp.tsub_apply, h0]))
              rw [pathMat_coeff_adj_only k u v huv _ hadj_sub]
              by_cases hch : m - Finsupp.single e'.1 1 = chainMon u v
              · simp only [hch, ite_true, mul_one]
                have hpos : 1 ≤ m e'.1 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
                have hm_eq : Finsupp.single e1.1 1 + chainMon e2.1.1 e2.1.2 =
                    Finsupp.single e'.1 1 + chainMon u v := by
                  rw [← hch]
                  ext p
                  by_cases hp : p = e'.1
                  · subst hp
                    dsimp [m] at hpos
                    simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_true] at hpos ⊢
                    omega
                  · simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                      Ne.symm hp, ite_false, zero_add, tsub_zero]
                by_cases hee : e' = e1
                · subst hee
                  have hch_eq : chainMon e2.1.1 e2.1.2 = chainMon u v := by
                    ext p; have := congrArg (fun f : (Fin n × Fin n) →₀ ℕ => f p) hm_eq
                    simp only [Finsupp.add_apply] at this; omega
                  have ⟨hau, hbv⟩ := (chainMon_eq_iff e2.2 huv_lt).mp hch_eq
                  exfalso; apply hne
                  exact Prod.ext rfl (Subtype.ext (Prod.ext hau.symm hbv.symm))
                · have hne_i : e'.1.1.val ≠ e1.1.1.val := fun h =>
                    hee (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext (by omega))))
                  have huv2 : u.val + 2 ≤ v.val := by have : u.val < v.val := huv_lt; omega
                  have ⟨hi_eq_b, he'_a, hu_eq, hv_eq⟩ :=
                    single_add_chainMon_eq_single_add_chainMon
                      e1.1.1 e1.1.2 e2.1.1 e2.1.2 e'.1.1 e'.1.2 u v
                      h1 he'_adj h2 huv2 hleft hne_i hm_eq
                  have hspan : e2.1.1.val + 3 ≤ (⟨e2.1.2.val + 1, by omega⟩ : Fin n).val := by dsimp; omega
                  have hpair : (e', (⟨(u, v), huv⟩ : PairLE n)) =
                      (⟨(e2.1.1, ⟨e2.1.1.val + 1, by omega⟩), by change e2.1.1.val < e2.1.1.val + 1; omega⟩,
                       ⟨(⟨e2.1.1.val + 1, by omega⟩, ⟨e2.1.2.val + 1, by omega⟩), by change e2.1.1.val + 1 ≤ e2.1.2.val + 1; omega⟩) :=
                    Prod.ext (Subtype.ext (Prod.ext (Fin.ext he'_a) (Fin.ext (by dsimp; omega))))
                      (Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))))
                  rw [hpair]; exact hproj_long e2.1.1 ⟨e2.1.2.val + 1, by omega⟩ hspan
              · simp [hch]
          · simp [hmem]
      have h1_res := hcoeff m
      rw [linMapEff_coeff, Finset.sum_eq_single (e1, ⟨e2.1, le_of_lt e2.2⟩)] at h1_res
      · have hmem : e1.1 ∈ m.support := by rw [Finsupp.mem_support_iff]; simp [m]
        have hsub : m - Finsupp.single e1.1 1 = chainMon e2.1.1 e2.1.2 := by
          ext p; simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
        have hch_adj : ∀ p : Fin n × Fin n, chainMon e2.1.1 e2.1.2 p ≠ 0 → p.2.val = p.1.val + 1 :=
          fun ⟨u, v⟩ hp => by rw [chainMon_apply] at hp; by_contra h'; simp [h'] at hp
        simp only [hmem, ite_true, hsub] at h1_res
        change c (e1, ⟨e2.1, le_of_lt e2.2⟩) * (pathMat k n e2.1.1 e2.1.2).coeff (chainMon e2.1.1 e2.1.2) = 0 at h1_res
        rw [pathMat_coeff_adj_only k e2.1.1 e2.1.2 (le_of_lt e2.2) _ hch_adj] at h1_res
        simpa using h1_res
      · intro x _ hx; exact hterm_zero x hx
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Combine: any entry with at least one adjacent edge is 0
  have hany_adj : ∀ (e1 e2 : Edge n), (e1.1.2.val = e1.1.1.val + 1 ∨ e2.1.2.val = e2.1.1.val + 1) →
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = 0 := by
    intro e1 e2 h
    rcases h with h1 | h2
    · by_cases h2' : e2.1.2.val = e2.1.1.val + 1
      · exact hadj_adj e1 e2 h1 h2'
      · exact hadj_nonadj e1 e2 h1 (by have : e2.1.1.val < e2.1.2.val := e2.2; omega)
    · by_cases heq : e1 = e2
      · rw [hsymm e1 e2]; simp [heq]
      · rw [hsymm e1 e2]; simp only [heq, ite_false]
        by_cases h1' : e1.1.2.val = e1.1.1.val + 1
        · exact hadj_adj e2 e1 h2 h1'
        · exact hadj_nonadj e2 e1 h2 (by have : e1.1.1.val < e1.1.2.val := e1.2; omega)
  -- Step 4 (was 4a): Non-adjacent × non-adjacent entries vanish!
  have hnonadj_nonadj : ∀ (e1 e2 : Edge n),
      e1.1.1.val + 2 ≤ e1.1.2.val → e2.1.1.val + 2 ≤ e2.1.2.val →
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = 0 := by
    intro e1 e2 h1 h2
    set m : (Fin n × Fin n) →₀ ℕ := Finsupp.single e1.1 1 + chainMon e2.1.1 e2.1.2
    have hch_adj : ∀ p : Fin n × Fin n, chainMon e2.1.1 e2.1.2 p ≠ 0 → p.2.val = p.1.val + 1 :=
      fun ⟨u, v⟩ hp => by rw [chainMon_apply] at hp; by_contra h'; simp [h'] at hp
    have h1_res := hcoeff m
    rw [linMapEff_coeff, Finset.sum_eq_single (e1, ⟨e2.1, le_of_lt e2.2⟩)] at h1_res
    · have hmem : e1.1 ∈ m.support := by rw [Finsupp.mem_support_iff]; simp [m]
      have hsub : m - Finsupp.single e1.1 1 = chainMon e2.1.1 e2.1.2 := by
        ext p; simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
      simp only [hmem, ite_true, hsub, pathMat_coeff_adj_only k e2.1.1 e2.1.2 (le_of_lt e2.2) _ hch_adj, mul_one] at h1_res
      exact h1_res
    · rintro ⟨e', ⟨⟨u, v⟩, huv⟩⟩ _ hne
      by_cases huv_eq : u = v
      · subst huv_eq; rw [hdiag0 e' u, zero_mul]
      · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
        by_cases he'_adj : e'.1.2.val = e'.1.1.val + 1
        · rw [hany_adj e' ⟨(u, v), huv_lt⟩ (Or.inl he'_adj), zero_mul]
        · by_cases he_eq : e' = e1
          · subst e'
            have hsub : m - Finsupp.single e1.1 1 = chainMon e2.1.1 e2.1.2 := by
              ext p; simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
            have hne_ch : chainMon e2.1.1 e2.1.2 ≠ chainMon u v := fun h => by
              have ⟨h1', h2'⟩ := (chainMon_eq_iff e2.2 huv_lt).mp h
              exact hne (Prod.ext rfl (Subtype.ext (Prod.ext h1'.symm h2'.symm)))
            simp [hsub, pathMat_coeff_adj_only k u v huv _ hch_adj, hne_ch]
          · have hnot : e'.1 ∉ m.support := by
              rw [Finsupp.mem_support_iff]
              have hne1 : e1.1 ≠ e'.1 := fun h => he_eq (Subtype.ext h.symm)
              have hch0 : chainMon e2.1.1 e2.1.2 e'.1 = 0 := by
                by_contra h0; exact he'_adj (hch_adj e'.1 h0)
              simp [m, hne1, hch0]
            simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Conclude `c = 0`!
  ext ⟨e1, ⟨⟨u, v⟩, huv⟩⟩
  by_cases huv_eq : u = v
  · subst huv_eq; exact hdiag0 e1 u
  · have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
    by_cases h : e1.1.2.val = e1.1.1.val + 1 ∨ v.val = u.val + 1
    · exact hany_adj e1 ⟨(u, v), huv_lt⟩ h
    · push Not at h
      exact hnonadj_nonadj e1 ⟨(u, v), huv_lt⟩
        (by have : e1.1.1.val < e1.1.2.val := e1.2; omega)
        (by dsimp; have : u.val < v.val := huv_lt; omega)

/-- Surjectivity of `kerProj`: explicit kernel elements for all 3 basis families! -/
lemma kerProj_surjective (k : Type*) [CommRing k] [CharP k 2] (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (kerProj k n) := by
  classical
  -- Construct a preimage for each single basis vector `Pi.single idx 1`
  have hsingle : ∀ idx : DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n,
      ∃ v : LinearMap.ker (linMapEff k n), kerProj k n v = Pi.single idx 1 := by
    rintro (⟨e, ⟨a, ha⟩⟩ | ⟨⟨i, l⟩, hil⟩ | ⟨⟨a, c'⟩, hspan⟩)
    · -- ① Diagonal redundancy vector: `1` at `(e, (a, a))` and `(e, (0, 0))`
      let x1 : Edge n × PairLE n := (e, ⟨(a, a), le_refl _⟩)
      let x0 : Edge n × PairLE n := (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩)
      have hx10 : x1 ≠ x0 := fun h => ha (congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h)
      let f : Edge n × PairLE n → k := fun x => if x = x1 ∨ x = x0 then 1 else 0
      have hker : linMapEff k n f = 0 := by
        simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx10.symm, Finset.mem_univ x0⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase x1).erase x0,
            MvPolynomial.C (f x) * (MvPolynomial.X x.1.1 * pathMat k n x.2.1.1 x.2.1.2) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp [f, hx.1, hx.2.1]
        rw [hrest, add_zero]
        simp only [f, x1, x0, true_or, or_true, ite_true, map_one, one_mul]
        exact prop_4_syzygy_diag k e.1.1 e.1.2 a ⟨0, by omega⟩
      refine ⟨⟨f, hker⟩, ?_⟩
      ext idx
      rcases idx with ⟨e', ⟨a', ha'⟩⟩ | ⟨⟨i', l'⟩, hil'⟩ | ⟨⟨a', c''⟩, hspan'⟩
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, x1, x0]
        by_cases h : (e', (⟨a', ha'⟩ : { a : Fin n // a.val ≠ 0 })) = (e, ⟨a, ha⟩)
        · rcases Prod.ext_iff.mp h with ⟨rfl, ha_eq⟩
          have : a' = a := congrArg Subtype.val ha_eq
          subst this; simp
        · have hne1 : (e', (⟨(a', a'), le_refl _⟩ : PairLE n)) ≠ (e, ⟨(a, a), le_refl _⟩) := fun heq =>
            h (Prod.ext (congrArg (fun x : Edge n × PairLE n => x.1) heq) (Subtype.ext (congrArg (fun x : Edge n × PairLE n => x.2.1.1) heq)))
          have hne0 : (e', (⟨(a', a'), le_refl _⟩ : PairLE n)) ≠ (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩) := fun heq =>
            ha' (congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) heq)
          simp [h, hne1, hne0]
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, x1, x0,
          reduceCtorEq, ite_false]
        have hne1 : ∀ p : Fin n, (⟨(⟨l'.val, by omega⟩, ⟨l'.val + 1, by omega⟩), by change l'.val ≤ l'.val + 1; omega⟩ : PairLE n) ≠ ⟨(p, p), le_refl _⟩ := fun p heq => by
          have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
          have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
          dsimp at h1 h2; omega
        simp [Prod.ext_iff, hne1]
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, x1, x0,
          reduceCtorEq, ite_false]
        dsimp at hspan'
        have hne1 : ∀ p : Fin n, (⟨(⟨a'.val + 1, by omega⟩, c''), by change a'.val + 1 ≤ c''.val; omega⟩ : PairLE n) ≠ ⟨(p, p), le_refl _⟩ := fun p heq => by
          have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
          have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
          dsimp at h1 h2; omega
        simp [Prod.ext_iff, hne1]
    · -- ② Adjacent-edge swap vector: `1` at `(e_i, e_l)` and `(e_l, e_i)`
      let ei : Edge n := ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩
      let el : Edge n := ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val < l.val + 1; omega⟩
      let x1 : Edge n × PairLE n := (ei, ⟨el.1, le_of_lt el.2⟩)
      let x2 : Edge n × PairLE n := (el, ⟨ei.1, le_of_lt ei.2⟩)
      have hx12 : x1 ≠ x2 := fun h => ne_of_lt hil (Fin.ext (congrArg (fun x : Edge n × PairLE n => x.1.1.1.val) h))
      let f : Edge n × PairLE n → k := fun x => if x = x1 ∨ x = x2 then 1 else 0
      have hker : linMapEff k n f = 0 := by
        simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx12.symm, Finset.mem_univ x2⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase x1).erase x2,
            MvPolynomial.C (f x) * (MvPolynomial.X x.1.1 * pathMat k n x.2.1.1 x.2.1.2) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp [f, hx.1, hx.2.1]
        rw [hrest, add_zero]
        simp only [f, x1, x2, ei, el, true_or, or_true, ite_true, map_one, one_mul]
        exact prop_4_syzygy_adj k ⟨i.val, by omega⟩ ⟨l.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      refine ⟨⟨f, hker⟩, ?_⟩
      ext idx
      rcases idx with ⟨e', ⟨a', ha'⟩⟩ | ⟨⟨i', l'⟩, hil'⟩ | ⟨⟨a', c''⟩, hspan'⟩
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, x1, x2,
          reduceCtorEq, ite_false]
        have hne1 : (⟨(a', a'), le_refl _⟩ : PairLE n) ≠ ⟨el.1, le_of_lt el.2⟩ := fun heq => by
          have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
          have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
          dsimp [el] at h1 h2; omega
        have hne2 : (⟨(a', a'), le_refl _⟩ : PairLE n) ≠ ⟨ei.1, le_of_lt ei.2⟩ := fun heq => by
          have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
          have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
          dsimp [ei] at h1 h2; omega
        simp [Prod.ext_iff, hne1, hne2]
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, x1, x2]
        by_cases h : (⟨(i', l'), hil'⟩ : AdjPairIdx n) = ⟨(i, l), hil⟩
        · have hi' : i' = i := congrArg (fun p : AdjPairIdx n => p.1.1) h
          have hl' : l' = l := congrArg (fun p : AdjPairIdx n => p.1.2) h
          subst hi'; subst hl'; simp [ei, el]
        · have hne1 : (⟨(⟨i'.val, by omega⟩, ⟨i'.val + 1, by omega⟩), by change i'.val < i'.val + 1; omega⟩,
            (⟨(⟨l'.val, by omega⟩, ⟨l'.val + 1, by omega⟩), by change l'.val ≤ l'.val + 1; omega⟩ : PairLE n)) ≠ (ei, ⟨el.1, le_of_lt el.2⟩) := fun heq => by
            have h1 : i'.val = i.val := congrArg (fun x : Edge n × PairLE n => x.1.1.1.val) heq
            have h2 : l'.val = l.val := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) heq
            exact h (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
          have hne2 : (⟨(⟨i'.val, by omega⟩, ⟨i'.val + 1, by omega⟩), by change i'.val < i'.val + 1; omega⟩,
            (⟨(⟨l'.val, by omega⟩, ⟨l'.val + 1, by omega⟩), by change l'.val ≤ l'.val + 1; omega⟩ : PairLE n)) ≠ (el, ⟨ei.1, le_of_lt ei.2⟩) := fun heq => by
            have h1 : i'.val = l.val := congrArg (fun x : Edge n × PairLE n => x.1.1.1.val) heq
            have h2 : l'.val = i.val := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) heq
            have : i.val < l.val := hil; have : i'.val < l'.val := hil'; omega
          simp [h, hne1, hne2]
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, x1, x2,
          Sum.inr.injEq, reduceCtorEq, ite_false]
        dsimp at hspan'
        have hne1 : (⟨(⟨a'.val + 1, by omega⟩, c''), by change a'.val + 1 ≤ c''.val; omega⟩ : PairLE n) ≠ ⟨el.1, le_of_lt el.2⟩ := fun heq => by
          have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
          have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
          dsimp [el] at h1 h2; omega
        have hne2 : (⟨(⟨a'.val + 1, by omega⟩, c''), by change a'.val + 1 ≤ c''.val; omega⟩ : PairLE n) ≠ ⟨ei.1, le_of_lt ei.2⟩ := fun heq => by
          have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
          have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
          dsimp [ei] at h1 h2; omega
        simp [Prod.ext_iff, hne1, hne2]
    · -- ③ Long-path syzygy vector `R_{a, c'}`
      let f : Edge n × PairLE n → k := fun x =>
        if (x.1.1.1 = a ∧ x.1.1.2 = x.2.1.1 ∧ x.2.1.2 = c' ∧ a < x.1.1.2 ∧ x.1.1.2 < c') ∨
           (x.2.1.1 = a ∧ x.2.1.2 = x.1.1.1 ∧ x.1.1.2 = c' ∧ a < x.1.1.1 ∧ x.1.1.1 < c') then 1 else 0
      have hker : linMapEff k n f = 0 := by
        dsimp at hspan
        have hL := prop_4_syzygy_long_general k a c' (by change a.val < c'.val; omega)
        rw [← hL, Finset.sum_add_distrib]
        simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
        let S1 := Finset.univ.filter (fun b : Fin n => a < b ∧ b < c')
        let g1 : Fin n → Edge n × PairLE n := fun b =>
          if h : a < b ∧ b < c' then (⟨(a, b), h.1⟩, ⟨(b, c'), le_of_lt h.2⟩)
          else (⟨(a, c'), by change a.val < c'.val; omega⟩, ⟨(a, a), le_refl _⟩)
        let g2 : Fin n → Edge n × PairLE n := fun b =>
          if h : a < b ∧ b < c' then (⟨(b, c'), h.2⟩, ⟨(a, b), le_of_lt h.1⟩)
          else (⟨(a, c'), by change a.val < c'.val; omega⟩, ⟨(a, a), le_refl _⟩)
        have hdisj : Disjoint (S1.image g1) (S1.image g2) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_image] at hx1 hx2
          obtain ⟨b1, hb1, rfl⟩ := hx1
          obtain ⟨b2, hb2, heq⟩ := hx2
          rw [Finset.mem_filter] at hb1 hb2
          have h1 : b2 = a := by
            have := congrArg (fun x : Edge n × PairLE n => x.1.1.1) heq
            simpa [g1, g2, hb1.2, hb2.2] using this
          exact ne_of_gt hb2.2.1 h1
        have hsupp : ∀ x : Edge n × PairLE n, x ∉ S1.image g1 ∪ S1.image g2 → f x = 0 := by
          intro ⟨⟨⟨u1, v1⟩, h1⟩, ⟨⟨u2, v2⟩, h2⟩⟩ hx
          simp only [f]
          split_ifs with hc
          · exfalso; apply hx; rw [Finset.mem_union]
            rcases hc with ⟨rfl, rfl, rfl, ha1, hc1⟩ | ⟨rfl, rfl, rfl, ha1, hc1⟩
            · left; rw [Finset.mem_image]
              exact ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hc1⟩, by simp [g1, ha1, hc1]⟩
            · right; rw [Finset.mem_image]
              exact ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hc1⟩, by simp [g2, ha1, hc1]⟩
          · rfl
        rw [← Finset.sum_subset (Finset.subset_univ (S1.image g1 ∪ S1.image g2)) (fun x _ hx => by simp [hsupp x hx]),
            Finset.sum_union hdisj]
        congr 1
        · rw [Finset.sum_image (fun b1 hb1 b2 hb2 heq => by
            simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
            have := congrArg (fun x : Edge n × PairLE n => x.1.1.2) heq
            simpa [g1, hb1, hb2] using this)]
          refine Finset.sum_congr rfl fun b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp [g1, hb, f]
        · rw [Finset.sum_image (fun b1 hb1 b2 hb2 heq => by
            simp only [S1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
            have := congrArg (fun x : Edge n × PairLE n => x.1.1.1) heq
            simpa [g2, hb1, hb2] using this)]
          refine Finset.sum_congr rfl fun b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp [g2, hb, f]
      refine ⟨⟨f, hker⟩, ?_⟩
      ext idx
      rcases idx with ⟨e', ⟨a', ha'⟩⟩ | ⟨⟨i', l'⟩, hil'⟩ | ⟨⟨a', c''⟩, hspan'⟩
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, reduceCtorEq, ite_false]
        split_ifs with h
        · rcases h with ⟨_, h2, h3, _, h5⟩ | ⟨h1, h2, _, h4, _⟩
          · exact absurd (h2.trans h3) (ne_of_lt h5)
          · exact absurd (h2.symm.trans h1) (ne_of_gt h4)
        · rfl
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f, Sum.inr.injEq, reduceCtorEq, ite_false]
        dsimp at hspan
        split_ifs with h
        · exfalso; rcases h with ⟨h1, h2, h3, _, _⟩ | ⟨h1, h2, h3, _, _⟩
          · have : i'.val = a.val := congrArg Fin.val h1
            have : i'.val + 1 = l'.val := congrArg Fin.val h2
            have : l'.val + 1 = c'.val := congrArg Fin.val h3
            omega
          · have : l'.val = a.val := congrArg Fin.val h1
            have : l'.val + 1 = i'.val := congrArg Fin.val h2
            have : i'.val + 1 = c'.val := congrArg Fin.val h3
            omega
        · rfl
      · simp only [kerProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, f]
        by_cases h : (⟨(a', c''), hspan'⟩ : LongSpanIdx n) = ⟨(a, c'), hspan⟩
        · have ha' : a' = a := congrArg (fun p : LongSpanIdx n => p.1.1) h
          have hc' : c'' = c' := congrArg (fun p : LongSpanIdx n => p.1.2) h
          subst a'; subst c''
          dsimp at hspan
          have h1 : a < (⟨a.val + 1, by omega⟩ : Fin n) := by change a.val < a.val + 1; omega
          have h2 : (⟨a.val + 1, by omega⟩ : Fin n) < c' := by change a.val + 1 < c'.val; omega
          simp [h1, h2]
        · simp only [Sum.inr.injEq, h, ite_false]
          split_ifs with hc
          · exfalso; rcases hc with ⟨h1, _, h3, _, _⟩ | ⟨h1, h2, _, _, _⟩
            · exact h (Subtype.ext (Prod.ext h1 h3))
            · have : a'.val + 1 = a.val := congrArg Fin.val h1
              have : c''.val = a'.val := congrArg Fin.val h2
              omega
          · rfl
  intro g
  choose v hv using hsingle
  refine ⟨∑ idx, g idx • v idx, ?_⟩
  rw [map_sum]
  ext idx
  simp only [map_smul, hv, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Cardinality of `Edge n` is `C(n, 2)`. -/
lemma card_Edge_aux (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card = Nat.choose n 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hch_succ : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    let f : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) := fun p => (p.1.castSucc, p.2.castSucc)
    have hsplit : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2) =
        ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image f) ∪
        ((Finset.univ : Finset (Fin n)).image fun i => (i.castSucc, Fin.last n)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, f]
      constructor
      · intro hab
        by_cases hb : b = Fin.last n
        · subst hb; right
          exact ⟨⟨a.val, by have : a.val < n := hab; omega⟩, by ext <;> simp⟩
        · left
          have hbv : b.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt) (fun h => hb (Fin.ext h))
          have hav : a.val < b.val := hab
          exact ⟨(⟨a.val, by omega⟩, ⟨b.val, hbv⟩), by change a.val < b.val; omega, by ext <;> simp⟩
      · rintro (⟨⟨a', b'⟩, hab', heq⟩ | ⟨i, heq⟩)
        · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact hab'
        · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact i.isLt
    have hdisj : Disjoint ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image f)
        ((Finset.univ : Finset (Fin n)).image fun i => (i.castSucc, Fin.last n)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨⟨_, b'⟩, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      have := congrArg (fun q : Fin (n + 1) × Fin (n + 1) => q.2.val) heq
      dsimp [f] at this; omega
    trans (((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image f) ∪
           ((Finset.univ : Finset (Fin n)).image fun i => (i.castSucc, Fin.last n))).card
    · exact congrArg Finset.card hsplit
    · rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun p1 p2 h => by
            rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
            exact Prod.ext (Fin.castSucc_injective n h1) (Fin.castSucc_injective n h2)),
          Finset.card_image_of_injective _ (fun i1 i2 h => Fin.castSucc_injective n (congrArg Prod.fst h)),
          ih, Finset.card_univ, Fintype.card_fin, hch_succ]

lemma card_Edge (n : ℕ) : Fintype.card (Edge n) = Nat.choose n 2 :=
  (Fintype.card_subtype _).trans (card_Edge_aux n)

/-- Cardinality of `LongSpanIdx n` is `C(n - 2, 2)`. -/
lemma card_LongSpanIdx (n : ℕ) : Fintype.card (LongSpanIdx n) = Nat.choose (n - 2) 2 := by
  rw [← card_Edge (n - 2)]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨a, c⟩, h⟩ => ⟨(⟨a.val, by dsimp at h; omega⟩, ⟨c.val - 2, by dsimp at h; omega⟩), by change a.val < c.val - 2; dsimp at h; omega⟩
      invFun := fun ⟨⟨a, c⟩, h⟩ => ⟨(⟨a.val, by dsimp at h; omega⟩, ⟨c.val + 2, by dsimp at h; omega⟩), by change a.val + 3 ≤ c.val + 2; have : a.val < c.val := h; omega⟩
      left_inv := fun ⟨⟨a, c⟩, h⟩ => by
        dsimp at h
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      right_inv := fun ⟨⟨a, c⟩, h⟩ => by
        dsimp at h
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))) }

/-- **Proposition 4 (Complete General-`n` Kernel Dimension Theorem)**:
For every field `k` of characteristic 2 and every `n ≥ 2`,
`dim ker ℒ_eff = (n^3 + 8 - 7*n) / 2` (exact `ℕ` form avoiding truncated subtraction at `n = 2`). -/
theorem prop_4_kernel_finrank (k : Type*) [Field k] [CharP k 2] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank k (LinearMap.ker (linMapEff k n)) = (n ^ 3 + 8 - 7 * n) / 2 := by
  have heq : LinearMap.ker (linMapEff k n) ≃ₗ[k] (DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n → k) :=
    LinearEquiv.ofBijective (kerProj k n) ⟨kerProj_injective k n hn, kerProj_surjective k n hn⟩
  rw [heq.finrank_eq, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_prod, card_Edge n, card_Edge (n - 1), card_LongSpanIdx n]
  have hcard_nz : Fintype.card { a : Fin n // a.val ≠ 0 } = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card { a : Fin n // a.val = 0 } = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, by omega⟩, rfl⟩, fun ⟨a, ha⟩ => Subtype.ext (Fin.ext ha)⟩
    rw [h1]
  rw [hcard_nz]
  have harith := prop_4_kernel_decomp_arith n hn
  omega

end Prop4Complete

/-! ## Section 7: Complete Classification of `GL_3(F_2)` Under the 8 Obstruction Equations -/

section GL3F2Classification

/-- Target polynomial `Δ_3(A_0, P, P_inv) = oddperm(A_0 + A_0 P U P_inv) - oddperm(A_0)` over `F_2`. -/
noncomputable def delta3 (A0 P Pinv : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    MvPolynomial (Fin 3 × Fin 3) (ZMod 2) :=
  oddperm (A0.map MvPolynomial.C +
    (A0 * P).map MvPolynomial.C * strictUpperU (ZMod 2) 3 * Pinv.map MvPolynomial.C) -
  MvPolynomial.C (oddperm A0)

/-- The 8 explicit obstruction equations from Propositions 2 and 3 for `n = 3`:
7 forbidden cubic monomials + 1 cross-degree compatibility equation `[t02^2]Δ = [t01 t02 t12]Δ`. -/
def passesObs8 (Δ : MvPolynomial (Fin 3 × Fin 3) (ZMod 2)) : Prop :=
  Δ.coeff (Finsupp.single (0, 1) 3) = 0 ∧
  Δ.coeff (Finsupp.single (0, 2) 3) = 0 ∧
  Δ.coeff (Finsupp.single (1, 2) 3) = 0 ∧
  Δ.coeff (Finsupp.single (0, 1) 2 + Finsupp.single (0, 2) 1) = 0 ∧
  Δ.coeff (Finsupp.single (0, 1) 1 + Finsupp.single (0, 2) 2) = 0 ∧
  Δ.coeff (Finsupp.single (0, 2) 2 + Finsupp.single (1, 2) 1) = 0 ∧
  Δ.coeff (Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 2) = 0 ∧
  Δ.coeff (Finsupp.single (0, 2) 2) =
    Δ.coeff (Finsupp.single (0, 1) 1 + Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 1)

/-- Explicit 3-term formula for `oddperm` at `n = 3`. -/
lemma oddperm_fin3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    oddperm M = M 0 0 * M 2 1 * M 1 2 + M 2 0 * M 1 1 * M 0 2 + M 1 0 * M 0 1 * M 2 2 := by
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => Equiv.Perm.sign σ = -1) =
      {Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1} := by
    decide
  rw [oddperm, hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs1 : ∏ i : Fin 3, M (Equiv.swap (1 : Fin 3) 2 i) i = M 0 0 * M 2 1 * M 1 2 := by
    rw [Fin.prod_univ_three]; rfl
  have hs2 : ∏ i : Fin 3, M (Equiv.swap (0 : Fin 3) 2 i) i = M 2 0 * M 1 1 * M 0 2 := by
    rw [Fin.prod_univ_three]; rfl
  have hs3 : ∏ i : Fin 3, M (Equiv.swap (0 : Fin 3) 1 i) i = M 1 0 * M 0 1 * M 2 2 := by
    rw [Fin.prod_univ_three]; rfl
  rw [hs1, hs2, hs3, add_assoc]

/-! ### Boolean model of `M_3(F_2)` and `GL_3(F_2)` -/

abbrev V3 := Bool × Bool × Bool
abbrev M3 := V3 × V3 × V3

def toZ (b : Bool) : ZMod 2 := if b then 1 else 0
def ofZ (x : ZMod 2) : Bool := x == 1

lemma toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by cases a <;> cases b <;> decide
lemma toZ_and (a b : Bool) : toZ (a && b) = toZ a * toZ b := by cases a <;> cases b <;> decide
lemma toZ_eq_zero (b : Bool) : toZ b = 0 ↔ b = false := by cases b <;> decide
lemma toZ_eq_iff (a b : Bool) : toZ a = toZ b ↔ a = b := by cases a <;> cases b <;> decide
lemma toZ_ofZ (x : ZMod 2) : toZ (ofZ x) = x := by fin_cases x <;> rfl
lemma ofZ_toZ (b : Bool) : ofZ (toZ b) = b := by cases b <;> rfl

def getV (v : V3) : Fin 3 → Bool
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

def getM (a : M3) : Fin 3 → Fin 3 → Bool
  | 0 => getV a.1
  | 1 => getV a.2.1
  | 2 => getV a.2.2

def toMat (a : M3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j => toZ (getM a i j)

def ofMat (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : M3 :=
  ((ofZ (A 0 0), ofZ (A 0 1), ofZ (A 0 2)),
   (ofZ (A 1 0), ofZ (A 1 1), ofZ (A 1 2)),
   (ofZ (A 2 0), ofZ (A 2 1), ofZ (A 2 2)))

lemma toMat_ofMat (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : toMat (ofMat A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, ofMat, getM, getV, toZ_ofZ]

lemma ofMat_toMat (a : M3) : ofMat (toMat a) = a := by
  rcases a with ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩
  simp [ofMat, toMat, getM, getV, ofZ_toZ]

def dot3 (u v : V3) : Bool :=
  xor (u.1 && v.1) (xor (u.2.1 && v.2.1) (u.2.2 && v.2.2))

def det3 (a : M3) : Bool :=
  xor (a.1.1 && xor (a.2.1.2.1 && a.2.2.2.2) (a.2.1.2.2 && a.2.2.2.1))
    (xor (a.1.2.1 && xor (a.2.1.1 && a.2.2.2.2) (a.2.1.2.2 && a.2.2.1))
         (a.1.2.2 && xor (a.2.1.1 && a.2.2.2.1) (a.2.1.2.1 && a.2.2.1)))

lemma det_toMat (a : M3) : (toMat a).det = toZ (det3 a) := by
  rw [Matrix.det_fin_three]
  rcases a with ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩
  simp only [toMat, Matrix.of_apply, getM, getV, det3, toZ_xor, toZ_and]
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => by rw [sub_eq_add_neg, CharTwo.neg_eq]
  simp only [hsub]
  ring

lemma det3_ofMat_iff (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    det3 (ofMat A) = true ↔ A.det = 1 := by
  have h := det_toMat (ofMat A)
  rw [toMat_ofMat] at h
  rw [h]; cases det3 (ofMat A) <;> decide

def col0 (a : M3) : V3 := (a.1.1, a.2.1.1, a.2.2.1)
def col1 (a : M3) : V3 := (a.1.2.1, a.2.1.2.1, a.2.2.2.1)
def col2 (a : M3) : V3 := (a.1.2.2, a.2.1.2.2, a.2.2.2.2)
def row1 (a : M3) : V3 := a.2.1
def row2 (a : M3) : V3 := a.2.2

def matVec3 (a : M3) (v : V3) : V3 := (dot3 a.1 v, dot3 a.2.1 v, dot3 a.2.2 v)
def mul3 (a b : M3) : M3 :=
  ((dot3 a.1 (col0 b), dot3 a.1 (col1 b), dot3 a.1 (col2 b)),
   (dot3 a.2.1 (col0 b), dot3 a.2.1 (col1 b), dot3 a.2.1 (col2 b)),
   (dot3 a.2.2 (col0 b), dot3 a.2.2 (col1 b), dot3 a.2.2 (col2 b)))

def inv3 (a : M3) : M3 :=
  ((xor (a.2.1.2.1 && a.2.2.2.2) (a.2.1.2.2 && a.2.2.2.1),
    xor (a.1.2.1 && a.2.2.2.2) (a.1.2.2 && a.2.2.2.1),
    xor (a.1.2.1 && a.2.1.2.2) (a.1.2.2 && a.2.1.2.1)),
   (xor (a.2.1.1 && a.2.2.2.2) (a.2.1.2.2 && a.2.2.1),
    xor (a.1.1 && a.2.2.2.2) (a.1.2.2 && a.2.2.1),
    xor (a.1.1 && a.2.1.2.2) (a.1.2.2 && a.2.1.1)),
   (xor (a.2.1.1 && a.2.2.2.1) (a.2.1.2.1 && a.2.2.1),
    xor (a.1.1 && a.2.2.2.1) (a.1.2.1 && a.2.2.1),
    xor (a.1.1 && a.2.1.2.1) (a.1.2.1 && a.2.1.1)))

def id3 : M3 := ((true, false, false), (false, true, false), (false, false, true))

lemma mul_toMat (a b : M3) : toMat (mul3 a b) = toMat a * toMat b := by
  ext i j
  rcases a with ⟨⟨a00, a01, a02⟩, ⟨a10, a11, a12⟩, ⟨a20, a21, a22⟩⟩
  rcases b with ⟨⟨b00, b01, b02⟩, ⟨b10, b11, b12⟩, ⟨b20, b21, b22⟩⟩
  fin_cases i <;> fin_cases j <;>
    simp [toMat, mul3, getM, getV, dot3, col0, col1, col2, Matrix.mul_apply,
      Fin.sum_univ_three, toZ_xor, toZ_and, add_assoc]

lemma toMat_id3 : toMat id3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Balanced 7-way sum over nonzero vectors in `F_2^3` (low recursion depth for kernel `decide`). -/
def sum7 (f : V3 → ℕ) : ℕ :=
  ((f (false, false, true) + f (false, true, false)) +
   (f (false, true, true) + f (true, false, false))) +
  ((f (true, false, true) + f (true, true, false)) +
   f (true, true, true))

def all7 (p : V3 → Bool) : Bool :=
  p (false, false, true) && p (false, true, false) && p (false, true, true) &&
  p (true, false, false) && p (true, false, true) && p (true, true, false) &&
  p (true, true, true)

lemma all7_iff (p : V3 → Bool) :
    all7 p = true ↔ ∀ v : V3, v ≠ (false, false, false) → p v = true := by
  constructor
  · intro h ⟨b0, b1, b2⟩ hne
    cases b0 <;> cases b1 <;> cases b2
    · exact absurd rfl hne
    all_goals (simp only [all7, Bool.and_eq_true] at h; tauto)
  · intro h
    simp only [all7, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨h _ (by decide), h _ (by decide)⟩, h _ (by decide)⟩, h _ (by decide)⟩,
      h _ (by decide)⟩, h _ (by decide)⟩, h _ (by decide)⟩

lemma det3_rows_ne_zero (a : M3) (h : det3 a = true) :
    a.1 ≠ (false, false, false) ∧ a.2.1 ≠ (false, false, false) ∧ a.2.2 ≠ (false, false, false) := by
  rcases a with ⟨r0, r1, r2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0; subst h0; simp [det3] at h
  · intro h1; subst h1; simp [det3] at h
  · intro h2; subst h2; simp [det3] at h

lemma mul3_inv3_eq_id3_check :
    all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
      !det3 (r0, r1, r2) || (mul3 (r0, r1, r2) (inv3 (r0, r1, r2)) == id3)))) = true := by
  decide

lemma mul3_inv3_eq_id3 (a : M3) (ha : det3 a = true) : mul3 a (inv3 a) = id3 := by
  have ⟨h0, h1, h2⟩ := det3_rows_ne_zero a ha
  have h := (all7_iff _).mp mul3_inv3_eq_id3_check a.1 h0
  have h := (all7_iff _).mp h a.2.1 h1
  have h := (all7_iff _).mp h a.2.2 h2
  simp [ha] at h
  exact h

lemma toMat_mul_inv3 (a : M3) (ha : det3 a = true) : toMat a * toMat (inv3 a) = 1 := by
  rw [← mul_toMat, mul3_inv3_eq_id3 a ha, toMat_id3]

/-! ### Symbolic bridge: `passesObs8 (delta3 ...)` ↔ `obs8Bool ... = true` -/

def odd3B (f0 f1 f2 : Fin 3 → Fin 3 → Bool) : Bool :=
  xor (f0 0 0 && f1 2 1 && f2 1 2)
    (xor (f0 2 0 && f1 1 1 && f2 0 2)
         (f0 1 0 && f1 0 1 && f2 2 2))

def obs8Bool (a0 p pinv : M3) : Bool :=
  let ap := mul3 a0 p
  let b0 := col0 ap
  let b1 := col1 ap
  let r1 := row1 pinv
  let r2 := row2 pinv
  let m0 : Fin 3 → Fin 3 → Bool := getM a0
  let m1 : Fin 3 → Fin 3 → Bool := fun i j => getV b0 i && getV r1 j
  let m2 : Fin 3 → Fin 3 → Bool := fun i j => getV b0 i && getV r2 j
  let m3 : Fin 3 → Fin 3 → Bool := fun i j => getV b1 i && getV r2 j
  let c300 := odd3B m1 m1 m1
  let c030 := odd3B m2 m2 m2
  let c003 := odd3B m3 m3 m3
  let c210 := xor (odd3B m1 m1 m2) (xor (odd3B m1 m2 m1) (odd3B m2 m1 m1))
  let c120 := xor (odd3B m1 m2 m2) (xor (odd3B m2 m1 m2) (odd3B m2 m2 m1))
  let c021 := xor (odd3B m2 m2 m3) (xor (odd3B m2 m3 m2) (odd3B m3 m2 m2))
  let c012 := xor (odd3B m2 m3 m3) (xor (odd3B m3 m2 m3) (odd3B m3 m3 m2))
  let c020 := xor (odd3B m0 m2 m2) (xor (odd3B m2 m0 m2) (odd3B m2 m2 m0))
  let c111 := xor (odd3B m1 m2 m3) (xor (odd3B m1 m3 m2)
    (xor (odd3B m2 m1 m3) (xor (odd3B m2 m3 m1) (xor (odd3B m3 m1 m2) (odd3B m3 m2 m1)))))
  !(c300 || c030 || c003 || c210 || c120 || c021 || c012 || xor c020 c111)

noncomputable def lin3 (c a b d : ZMod 2) : MvPolynomial (Fin 3 × Fin 3) (ZMod 2) :=
  MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X (0, 1) +
  MvPolynomial.C b * MvPolynomial.X (0, 2) + MvPolynomial.C d * MvPolynomial.X (1, 2)

noncomputable def mon3 (e01 e02 e12 : ℕ) : (Fin 3 × Fin 3) →₀ ℕ :=
  Finsupp.single (0, 1) e01 + Finsupp.single (0, 2) e02 + Finsupp.single (1, 2) e12

lemma coeff_add3 (p q : MvPolynomial (Fin 3 × Fin 3) (ZMod 2)) (m : (Fin 3 × Fin 3) →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

lemma coeff_sub3 (p q : MvPolynomial (Fin 3 × Fin 3) (ZMod 2)) (m : (Fin 3 × Fin 3) →₀ ℕ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [sub_eq_add_neg, coeff_add3, MvPolynomial.coeff_neg, sub_eq_add_neg]

lemma mon3_apply_01 (e01 e02 e12 : ℕ) : mon3 e01 e02 e12 (0, 1) = e01 := by simp [mon3]
lemma mon3_apply_02 (e01 e02 e12 : ℕ) : mon3 e01 e02 e12 (0, 2) = e02 := by simp [mon3]
lemma mon3_apply_12 (e01 e02 e12 : ℕ) : mon3 e01 e02 e12 (1, 2) = e12 := by simp [mon3]

lemma mon3_sub_01 (e01 e02 e12 : ℕ) :
    mon3 (e01 + 1) e02 e12 - Finsupp.single (0, 1) 1 = mon3 e01 e02 e12 := by
  ext x; simp only [mon3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega

lemma mon3_sub_02 (e01 e02 e12 : ℕ) :
    mon3 e01 (e02 + 1) e12 - Finsupp.single (0, 2) 1 = mon3 e01 e02 e12 := by
  ext x; simp only [mon3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega

lemma mon3_sub_12 (e01 e02 e12 : ℕ) :
    mon3 e01 e02 (e12 + 1) - Finsupp.single (1, 2) 1 = mon3 e01 e02 e12 := by
  ext x; simp only [mon3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega

lemma lin3_coeff_mon3 (c a b d : ZMod 2) (e01 e02 e12 : ℕ) :
    (lin3 c a b d).coeff (mon3 e01 e02 e12) =
      (if e01 = 0 ∧ e02 = 0 ∧ e12 = 0 then c else 0) +
      (if e01 = 1 ∧ e02 = 0 ∧ e12 = 0 then a else 0) +
      (if e01 = 0 ∧ e02 = 1 ∧ e12 = 0 then b else 0) +
      (if e01 = 0 ∧ e02 = 0 ∧ e12 = 1 then d else 0) := by
  simp only [lin3, coeff_add3, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    mul_ite, mul_one, mul_zero]
  have h0 : ((0 : (Fin 3 × Fin 3) →₀ ℕ) = mon3 e01 e02 e12) ↔ (e01 = 0 ∧ e02 = 0 ∧ e12 = 0) := by
    constructor
    · intro h
      refine ⟨by simpa [mon3_apply_01] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 1)) h).symm,
              by simpa [mon3_apply_02] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 2)) h).symm,
              by simpa [mon3_apply_12] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (1, 2)) h).symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp [mon3]
  have h1 : (Finsupp.single ((0 : Fin 3), (1 : Fin 3)) 1 = mon3 e01 e02 e12) ↔ (e01 = 1 ∧ e02 = 0 ∧ e12 = 0) := by
    constructor
    · intro h
      refine ⟨by simpa [mon3_apply_01] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 1)) h).symm,
              by simpa [mon3_apply_02] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 2)) h).symm,
              by simpa [mon3_apply_12] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (1, 2)) h).symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp [mon3]
  have h2 : (Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 = mon3 e01 e02 e12) ↔ (e01 = 0 ∧ e02 = 1 ∧ e12 = 0) := by
    constructor
    · intro h
      refine ⟨by simpa [mon3_apply_01] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 1)) h).symm,
              by simpa [mon3_apply_02] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 2)) h).symm,
              by simpa [mon3_apply_12] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (1, 2)) h).symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp [mon3]
  have h3 : (Finsupp.single ((1 : Fin 3), (2 : Fin 3)) 1 = mon3 e01 e02 e12) ↔ (e01 = 0 ∧ e02 = 0 ∧ e12 = 1) := by
    constructor
    · intro h
      refine ⟨by simpa [mon3_apply_01] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 1)) h).symm,
              by simpa [mon3_apply_02] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 2)) h).symm,
              by simpa [mon3_apply_12] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (1, 2)) h).symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; simp [mon3]
  simp only [h0, h1, h2, h3]

lemma lin3_coeff_mul_mon3 (c a b d : ZMod 2) (p : MvPolynomial (Fin 3 × Fin 3) (ZMod 2))
    (e01 e02 e12 : ℕ) :
    (lin3 c a b d * p).coeff (mon3 e01 e02 e12) =
      c * p.coeff (mon3 e01 e02 e12) +
      (match e01 with | 0 => 0 | k + 1 => a * p.coeff (mon3 k e02 e12)) +
      (match e02 with | 0 => 0 | k + 1 => b * p.coeff (mon3 e01 k e12)) +
      (match e12 with | 0 => 0 | k + 1 => d * p.coeff (mon3 e01 e02 k)) := by
  simp only [lin3, add_mul, mul_assoc, coeff_add3, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
  cases e01 <;> cases e02 <;> cases e12 <;>
    simp [Finsupp.mem_support_iff, mon3_apply_01, mon3_apply_02, mon3_apply_12,
      mon3_sub_01, mon3_sub_02, mon3_sub_12]

lemma lin3_prod_300 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 3 0 0) = a0 * a1 * a2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_030 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 0 3 0) = b0 * b1 * b2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_003 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 0 0 3) = d0 * d1 * d2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_210 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 2 1 0) =
      a0 * a1 * b2 + a0 * b1 * a2 + b0 * a1 * a2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_120 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 1 2 0) =
      a0 * b1 * b2 + b0 * a1 * b2 + b0 * b1 * a2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_021 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 0 2 1) =
      b0 * b1 * d2 + b0 * d1 * b2 + d0 * b1 * b2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_012 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 0 1 2) =
      b0 * d1 * d2 + d0 * b1 * d2 + d0 * d1 * b2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_020 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 0 2 0) =
      c0 * b1 * b2 + b0 * c1 * b2 + b0 * b1 * c2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma lin3_prod_111 (c0 a0 b0 d0 c1 a1 b1 d1 c2 a2 b2 d2 : ZMod 2) :
    (lin3 c0 a0 b0 d0 * lin3 c1 a1 b1 d1 * lin3 c2 a2 b2 d2).coeff (mon3 1 1 1) =
      a0 * b1 * d2 + a0 * d1 * b2 + b0 * a1 * d2 + b0 * d1 * a2 + d0 * a1 * b2 + d0 * b1 * a2 := by
  rw [mul_assoc]; simp only [lin3_coeff_mul_mon3, lin3_coeff_mon3]; norm_num; ring

lemma delta3_entry_eq_lin3 (a0 p pinv : M3) (i j : Fin 3) :
    (((toMat a0).map MvPolynomial.C +
      (toMat a0 * toMat p).map MvPolynomial.C * strictUpperU (ZMod 2) 3 * (toMat pinv).map MvPolynomial.C :
        Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) (ZMod 2)))) i j =
      lin3 (toZ (getM a0 i j))
           (toZ (getV (col0 (mul3 a0 p)) i && getV (row1 pinv) j))
           (toZ (getV (col0 (mul3 a0 p)) i && getV (row2 pinv) j))
           (toZ (getV (col1 (mul3 a0 p)) i && getV (row2 pinv) j)) := by
  rw [← mul_toMat]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
    strictUpperU, Matrix.of_apply, lin3, toZ_and, map_mul]
  have hlt : ∀ u v : Fin 3, (u < v) ↔ ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)) := by
    decide
  simp only [hlt]
  have hcol0 : getV (col0 (mul3 a0 p)) i = getM (mul3 a0 p) i 0 := by fin_cases i <;> rfl
  have hcol1 : getV (col1 (mul3 a0 p)) i = getM (mul3 a0 p) i 1 := by fin_cases i <;> rfl
  have hrow1 : getV (row1 pinv) j = getM pinv 1 j := by fin_cases j <;> rfl
  have hrow2 : getV (row2 pinv) j = getM pinv 2 j := by fin_cases j <;> rfl
  simp only [toMat, Matrix.of_apply, hcol0, hcol1, hrow1, hrow2]
  norm_num; ring

/-- Exact symbolic equivalence between the 8 polynomial obstruction equations on `delta3`
and the computable boolean predicate `obs8Bool`. -/
theorem passesObs8_delta3_iff_obs8Bool (a0 p pinv : M3) :
    passesObs8 (delta3 (toMat a0) (toMat p) (toMat pinv)) ↔ obs8Bool a0 p pinv = true := by
  let M := (toMat a0).map MvPolynomial.C +
    (toMat a0 * toMat p).map MvPolynomial.C * strictUpperU (ZMod 2) 3 * (toMat pinv).map MvPolynomial.C
  have hM : ∀ i j : Fin 3, M i j =
      lin3 (toZ (getM a0 i j))
           (toZ (getV (col0 (mul3 a0 p)) i && getV (row1 pinv) j))
           (toZ (getV (col0 (mul3 a0 p)) i && getV (row2 pinv) j))
           (toZ (getV (col1 (mul3 a0 p)) i && getV (row2 pinv) j)) :=
    fun i j => delta3_entry_eq_lin3 a0 p pinv i j
  have hC0 : ∀ e01 e02 e12 : ℕ, e01 + e02 + e12 ≠ 0 →
      (MvPolynomial.C (oddperm (toMat a0))).coeff (mon3 e01 e02 e12) = 0 := by
    intro e01 e02 e12 hne
    rw [MvPolynomial.coeff_C]
    have h0 : (0 : (Fin 3 × Fin 3) →₀ ℕ) ≠ mon3 e01 e02 e12 := fun h => by
      have h1 : e01 = 0 := by simpa [mon3_apply_01] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 1)) h).symm
      have h2 : e02 = 0 := by simpa [mon3_apply_02] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (0, 2)) h).symm
      have h3 : e12 = 0 := by simpa [mon3_apply_12] using (congrArg (fun f : (Fin 3 × Fin 3) →₀ ℕ => f (1, 2)) h).symm
      omega
    simp [h0]
  have hdelta_coeff : ∀ e01 e02 e12 : ℕ, e01 + e02 + e12 ≠ 0 →
      (delta3 (toMat a0) (toMat p) (toMat pinv)).coeff (mon3 e01 e02 e12) =
        (M 0 0 * M 2 1 * M 1 2).coeff (mon3 e01 e02 e12) +
        (M 2 0 * M 1 1 * M 0 2).coeff (mon3 e01 e02 e12) +
        (M 1 0 * M 0 1 * M 2 2).coeff (mon3 e01 e02 e12) := by
    intro e01 e02 e12 hne
    change (oddperm M - MvPolynomial.C (oddperm (toMat a0))).coeff (mon3 e01 e02 e12) = _
    rw [coeff_sub3, hC0 e01 e02 e12 hne, sub_zero, oddperm_fin3, coeff_add3, coeff_add3]
  have hm300 : Finsupp.single ((0 : Fin 3), (1 : Fin 3)) 3 = mon3 3 0 0 := by simp [mon3]
  have hm030 : Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 3 = mon3 0 3 0 := by simp [mon3]
  have hm003 : Finsupp.single ((1 : Fin 3), (2 : Fin 3)) 3 = mon3 0 0 3 := by simp [mon3]
  have hm210 : Finsupp.single ((0 : Fin 3), (1 : Fin 3)) 2 + Finsupp.single (0, 2) 1 = mon3 2 1 0 := by simp [mon3]
  have hm120 : Finsupp.single ((0 : Fin 3), (1 : Fin 3)) 1 + Finsupp.single (0, 2) 2 = mon3 1 2 0 := by simp [mon3]
  have hm021 : Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 2 + Finsupp.single (1, 2) 1 = mon3 0 2 1 := by simp [mon3]
  have hm012 : Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 1 + Finsupp.single (1, 2) 2 = mon3 0 1 2 := by simp [mon3]
  have hm020 : Finsupp.single ((0 : Fin 3), (2 : Fin 3)) 2 = mon3 0 2 0 := by simp [mon3]
  have hm111 : Finsupp.single ((0 : Fin 3), (1 : Fin 3)) 1 + Finsupp.single (0, 2) 1 + Finsupp.single (1, 2) 1 = mon3 1 1 1 := rfl
  simp only [passesObs8]; rw [hm300, hm030, hm003, hm210, hm120, hm021, hm012, hm020, hm111]
  rw [hdelta_coeff 3 0 0 (by decide), hdelta_coeff 0 3 0 (by decide), hdelta_coeff 0 0 3 (by decide),
      hdelta_coeff 2 1 0 (by decide), hdelta_coeff 1 2 0 (by decide), hdelta_coeff 0 2 1 (by decide),
      hdelta_coeff 0 1 2 (by decide), hdelta_coeff 0 2 0 (by decide), hdelta_coeff 1 1 1 (by decide)]
  simp only [hM, lin3_prod_300, lin3_prod_030, lin3_prod_003, lin3_prod_210, lin3_prod_120,
    lin3_prod_021, lin3_prod_012, lin3_prod_020, lin3_prod_111]
  -- Match every ZMod 2 expression with its `toZ` boolean counterpart
  set m0 : Fin 3 → Fin 3 → Bool := getM a0
  set m1 : Fin 3 → Fin 3 → Bool := fun i j => getV (col0 (mul3 a0 p)) i && getV (row1 pinv) j
  set m2 : Fin 3 → Fin 3 → Bool := fun i j => getV (col0 (mul3 a0 p)) i && getV (row2 pinv) j
  set m3 : Fin 3 → Fin 3 → Bool := fun i j => getV (col1 (mul3 a0 p)) i && getV (row2 pinv) j
  have hodd : ∀ f0 f1 f2 : Fin 3 → Fin 3 → Bool,
      toZ (f0 0 0) * toZ (f1 2 1) * toZ (f2 1 2) +
      toZ (f0 2 0) * toZ (f1 1 1) * toZ (f2 0 2) +
      toZ (f0 1 0) * toZ (f1 0 1) * toZ (f2 2 2) = toZ (odd3B f0 f1 f2) := by
    intro f0 f1 f2; simp only [odd3B, toZ_xor, toZ_and]; ring
  have e300 : toZ (m1 0 0) * toZ (m1 2 1) * toZ (m1 1 2) + toZ (m1 2 0) * toZ (m1 1 1) * toZ (m1 0 2) +
      toZ (m1 1 0) * toZ (m1 0 1) * toZ (m1 2 2) = toZ (odd3B m1 m1 m1) := hodd m1 m1 m1
  have e030 : toZ (m2 0 0) * toZ (m2 2 1) * toZ (m2 1 2) + toZ (m2 2 0) * toZ (m2 1 1) * toZ (m2 0 2) +
      toZ (m2 1 0) * toZ (m2 0 1) * toZ (m2 2 2) = toZ (odd3B m2 m2 m2) := hodd m2 m2 m2
  have e003 : toZ (m3 0 0) * toZ (m3 2 1) * toZ (m3 1 2) + toZ (m3 2 0) * toZ (m3 1 1) * toZ (m3 0 2) +
      toZ (m3 1 0) * toZ (m3 0 1) * toZ (m3 2 2) = toZ (odd3B m3 m3 m3) := hodd m3 m3 m3
  have e210 : (toZ (m1 0 0) * toZ (m1 2 1) * toZ (m2 1 2) + toZ (m1 0 0) * toZ (m2 2 1) * toZ (m1 1 2) + toZ (m2 0 0) * toZ (m1 2 1) * toZ (m1 1 2)) +
      (toZ (m1 2 0) * toZ (m1 1 1) * toZ (m2 0 2) + toZ (m1 2 0) * toZ (m2 1 1) * toZ (m1 0 2) + toZ (m2 2 0) * toZ (m1 1 1) * toZ (m1 0 2)) +
      (toZ (m1 1 0) * toZ (m1 0 1) * toZ (m2 2 2) + toZ (m1 1 0) * toZ (m2 0 1) * toZ (m1 2 2) + toZ (m2 1 0) * toZ (m1 0 1) * toZ (m1 2 2)) =
      toZ (xor (odd3B m1 m1 m2) (xor (odd3B m1 m2 m1) (odd3B m2 m1 m1))) := by
    simp only [toZ_xor, ← hodd]; ring
  have e120 : (toZ (m1 0 0) * toZ (m2 2 1) * toZ (m2 1 2) + toZ (m2 0 0) * toZ (m1 2 1) * toZ (m2 1 2) + toZ (m2 0 0) * toZ (m2 2 1) * toZ (m1 1 2)) +
      (toZ (m1 2 0) * toZ (m2 1 1) * toZ (m2 0 2) + toZ (m2 2 0) * toZ (m1 1 1) * toZ (m2 0 2) + toZ (m2 2 0) * toZ (m2 1 1) * toZ (m1 0 2)) +
      (toZ (m1 1 0) * toZ (m2 0 1) * toZ (m2 2 2) + toZ (m2 1 0) * toZ (m1 0 1) * toZ (m2 2 2) + toZ (m2 1 0) * toZ (m2 0 1) * toZ (m1 2 2)) =
      toZ (xor (odd3B m1 m2 m2) (xor (odd3B m2 m1 m2) (odd3B m2 m2 m1))) := by
    simp only [toZ_xor, ← hodd]; ring
  have e021 : (toZ (m2 0 0) * toZ (m2 2 1) * toZ (m3 1 2) + toZ (m2 0 0) * toZ (m3 2 1) * toZ (m2 1 2) + toZ (m3 0 0) * toZ (m2 2 1) * toZ (m2 1 2)) +
      (toZ (m2 2 0) * toZ (m2 1 1) * toZ (m3 0 2) + toZ (m2 2 0) * toZ (m3 1 1) * toZ (m2 0 2) + toZ (m3 2 0) * toZ (m2 1 1) * toZ (m2 0 2)) +
      (toZ (m2 1 0) * toZ (m2 0 1) * toZ (m3 2 2) + toZ (m2 1 0) * toZ (m3 0 1) * toZ (m2 2 2) + toZ (m3 1 0) * toZ (m2 0 1) * toZ (m2 2 2)) =
      toZ (xor (odd3B m2 m2 m3) (xor (odd3B m2 m3 m2) (odd3B m3 m2 m2))) := by
    simp only [toZ_xor, ← hodd]; ring
  have e012 : (toZ (m2 0 0) * toZ (m3 2 1) * toZ (m3 1 2) + toZ (m3 0 0) * toZ (m2 2 1) * toZ (m3 1 2) + toZ (m3 0 0) * toZ (m3 2 1) * toZ (m2 1 2)) +
      (toZ (m2 2 0) * toZ (m3 1 1) * toZ (m3 0 2) + toZ (m3 2 0) * toZ (m2 1 1) * toZ (m3 0 2) + toZ (m3 2 0) * toZ (m3 1 1) * toZ (m2 0 2)) +
      (toZ (m2 1 0) * toZ (m3 0 1) * toZ (m3 2 2) + toZ (m3 1 0) * toZ (m2 0 1) * toZ (m3 2 2) + toZ (m3 1 0) * toZ (m3 0 1) * toZ (m2 2 2)) =
      toZ (xor (odd3B m2 m3 m3) (xor (odd3B m3 m2 m3) (odd3B m3 m3 m2))) := by
    simp only [toZ_xor, ← hodd]; ring
  have e020 : (toZ (m0 0 0) * toZ (m2 2 1) * toZ (m2 1 2) + toZ (m2 0 0) * toZ (m0 2 1) * toZ (m2 1 2) + toZ (m2 0 0) * toZ (m2 2 1) * toZ (m0 1 2)) +
      (toZ (m0 2 0) * toZ (m2 1 1) * toZ (m2 0 2) + toZ (m2 2 0) * toZ (m0 1 1) * toZ (m2 0 2) + toZ (m2 2 0) * toZ (m2 1 1) * toZ (m0 0 2)) +
      (toZ (m0 1 0) * toZ (m2 0 1) * toZ (m2 2 2) + toZ (m2 1 0) * toZ (m0 0 1) * toZ (m2 2 2) + toZ (m2 1 0) * toZ (m2 0 1) * toZ (m0 2 2)) =
      toZ (xor (odd3B m0 m2 m2) (xor (odd3B m2 m0 m2) (odd3B m2 m2 m0))) := by
    simp only [toZ_xor, ← hodd]; ring
  have e111 : (toZ (m1 0 0) * toZ (m2 2 1) * toZ (m3 1 2) + toZ (m1 0 0) * toZ (m3 2 1) * toZ (m2 1 2) + toZ (m2 0 0) * toZ (m1 2 1) * toZ (m3 1 2) +
        toZ (m2 0 0) * toZ (m3 2 1) * toZ (m1 1 2) + toZ (m3 0 0) * toZ (m1 2 1) * toZ (m2 1 2) + toZ (m3 0 0) * toZ (m2 2 1) * toZ (m1 1 2)) +
      (toZ (m1 2 0) * toZ (m2 1 1) * toZ (m3 0 2) + toZ (m1 2 0) * toZ (m3 1 1) * toZ (m2 0 2) + toZ (m2 2 0) * toZ (m1 1 1) * toZ (m3 0 2) +
        toZ (m2 2 0) * toZ (m3 1 1) * toZ (m1 0 2) + toZ (m3 2 0) * toZ (m1 1 1) * toZ (m2 0 2) + toZ (m3 2 0) * toZ (m2 1 1) * toZ (m1 0 2)) +
      (toZ (m1 1 0) * toZ (m2 0 1) * toZ (m3 2 2) + toZ (m1 1 0) * toZ (m3 0 1) * toZ (m2 2 2) + toZ (m2 1 0) * toZ (m1 0 1) * toZ (m3 2 2) +
        toZ (m2 1 0) * toZ (m3 0 1) * toZ (m1 2 2) + toZ (m3 1 0) * toZ (m1 0 1) * toZ (m2 2 2) + toZ (m3 1 0) * toZ (m2 0 1) * toZ (m1 2 2)) =
      toZ (xor (odd3B m1 m2 m3) (xor (odd3B m1 m3 m2)
        (xor (odd3B m2 m1 m3) (xor (odd3B m2 m3 m1) (xor (odd3B m3 m1 m2) (odd3B m3 m2 m1)))))) := by
    simp only [toZ_xor, ← hodd]; ring
  rw [e300, e030, e003, e210, e120, e021, e012, e020, e111]
  simp only [toZ_eq_zero, toZ_eq_iff, obs8Bool]
  have hbool : ∀ b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
      (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = b9) ↔
      !(b1 || b2 || b3 || b4 || b5 || b6 || b7 || xor b8 b9) = true := by
    intro b1 b2 b3 b4 b5 b6 b7 b8 b9
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> cases b9 <;> decide
  exact hbool _ _ _ _ _ _ _ _ _

/-! ### Closed-form geometric criterion & complete 7-orbit classification of `GL_3(F_2)` -/

/-- Degree-2 elementary symmetric dual `(x_1 x_2, x_0 x_2, x_0 x_1)` over `F_2`. -/
def dual2 (x : V3) : V3 := (x.2.1 && x.2.2, x.1 && x.2.2, x.1 && x.2.1)
def isOnes (x : V3) : Bool := x.1 && x.2.1 && x.2.2
def hasRow1 (a : M3) : Bool := isOnes a.1 || isOnes a.2.1 || isOnes a.2.2
def hasCol1 (a : M3) : Bool :=
  (a.1.1 && a.2.1.1 && a.2.2.1) ||
  (a.1.2.1 && a.2.1.2.1 && a.2.2.2.1) ||
  (a.1.2.2 && a.2.1.2.2 && a.2.2.2.2)

/-- Exact closed-form geometric criterion for a flag `(v, w)` (`v = col_0(P)`, `w = row_2(P⁻¹)`):
passes the 7 cubic equations iff neither `(!hasCol1 A_0 ∧ A_0 v = 1)` nor `(!hasRow1 A_0 ∧ w = 1)`,
and passes the 8th cross-degree equation iff `dual2(A_0 v)ᵀ A_0 dual2(w) = 0`. -/
def geomPass (a : M3) (v w : V3) : Bool :=
  let b := matVec3 a v
  let d3_fail := (!hasCol1 a && isOnes b) || (!hasRow1 a && isOnes w)
  !d3_fail && !dot3 (dual2 b) (matVec3 a (dual2 w))

/-- Count of flags (out of 21) passing `geomPass` for a given `a : M3`. -/
def countPassingFlags (a : M3) : ℕ :=
  sum7 fun v => sum7 fun w => if !dot3 v w && geomPass a v w then 1 else 0

/-- Total number of invertible matrices in `M_3(F_2)` (= 168). -/
def gl3Count : ℕ :=
  sum7 fun r0 => sum7 fun r1 => sum7 fun r2 => if det3 (r0, r1, r2) then 1 else 0

/-- Number of matrices in `GL_3(F_2)` having exactly `target` passing flags (out of 21). -/
def distCount (target : ℕ) : ℕ :=
  sum7 fun r0 => sum7 fun r1 => sum7 fun r2 =>
    if det3 (r0, r1, r2) && countPassingFlags (r0, r1, r2) == target then 1 else 0

/-- Total passing `(A_0, flag)` pairs across all `168 × 21 = 3528` pairs. -/
def totalPass : ℕ :=
  sum7 fun r0 => sum7 fun r1 => sum7 fun r2 =>
    if det3 (r0, r1, r2) then countPassingFlags (r0, r1, r2) else 0

/-- The 7 `S_3 × S_3` double-coset representatives of `GL_3(F_2)`. -/
def orbitReps : List M3 :=
  [ ((false, true, true),  (true, false, true),  (true, true, true)),
    ((false, false, true), (false, true, true),  (true, true, false)),
    ((false, false, true), (false, true, true),  (true, true, true)),
    ((false, false, true), (false, true, false), (true, true, true)),
    ((false, false, true), (false, true, true),  (true, false, true)),
    ((false, false, true), (false, true, false), (true, false, true)),
    ((false, false, true), (false, true, false), (true, false, false)) ]

/-- Exact `S_3` permutation matrices in `M3`. -/
def permMatM3 (σ : Equiv.Perm (Fin 3)) : M3 :=
  ((decide (σ 0 = 0), decide (σ 0 = 1), decide (σ 0 = 2)),
   (decide (σ 1 = 0), decide (σ 1 = 1), decide (σ 1 = 2)),
   (decide (σ 2 = 0), decide (σ 2 = 1), decide (σ 2 = 2)))

def s3Perms : List (Equiv.Perm (Fin 3)) :=
  [ 1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1 ]

lemma toMat_permMatM3 (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    toMat (permMatM3 σ) i j = if σ i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [toMat, permMatM3, getM, getV, toZ]

lemma permMatM3_mul_inv (σ : Equiv.Perm (Fin 3)) :
    toMat (permMatM3 σ) * toMat (permMatM3 σ⁻¹) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, toMat_permMatM3, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> revert σ <;> decide

/-- `S_3 × S_3` invariance of `delta3` over `F_2` (even under odd permutations, because `det` cancels). -/
lemma delta3_perm_inv (σ1 σ2 : Equiv.Perm (Fin 3)) (A0 P Pinv : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hP : P * Pinv = 1) :
    delta3 (toMat (permMatM3 σ1) * A0 * toMat (permMatM3 σ2))
           (toMat (permMatM3 σ2⁻¹) * P) (Pinv * toMat (permMatM3 σ2)) =
      delta3 A0 P Pinv := by
  set P1 := toMat (permMatM3 σ1)
  set P2 := toMat (permMatM3 σ2)
  set P2i := toMat (permMatM3 σ2⁻¹)
  have h22i : P2 * P2i = 1 := permMatM3_mul_inv σ2
  have h2i2 : P2i * P2 = 1 := by simpa using permMatM3_mul_inv σ2⁻¹
  -- Simplify the matrix inside `oddperm` to `P1 * M * P2`
  set M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) (ZMod 2)) :=
    A0.map MvPolynomial.C + (A0 * P).map MvPolynomial.C * strictUpperU (ZMod 2) 3 * Pinv.map MvPolynomial.C
  have hmap_mul : ∀ X Y : Matrix (Fin 3) (Fin 3) (ZMod 2),
      (X * Y).map (MvPolynomial.C (σ := Fin 3 × Fin 3)) =
        X.map (MvPolynomial.C (σ := Fin 3 × Fin 3)) * Y.map (MvPolynomial.C (σ := Fin 3 × Fin 3)) :=
    fun X Y => Matrix.map_mul (f := (MvPolynomial.C (σ := Fin 3 × Fin 3)))
  have hM' : (P1 * A0 * P2).map MvPolynomial.C +
      (P1 * A0 * P2 * (P2i * P)).map MvPolynomial.C * strictUpperU (ZMod 2) 3 * (Pinv * P2).map MvPolynomial.C =
      P1.map MvPolynomial.C * M * P2.map MvPolynomial.C := by
    have hsimp : P1 * A0 * P2 * (P2i * P) = P1 * (A0 * P) := by
      calc P1 * A0 * P2 * (P2i * P) = P1 * A0 * (P2 * P2i) * P := by simp only [Matrix.mul_assoc]
        _ = P1 * A0 * 1 * P := by rw [h22i]
        _ = P1 * (A0 * P) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsimp]
    simp only [M, Matrix.mul_add, Matrix.add_mul, hmap_mul, Matrix.mul_assoc]
  -- Entry formula for `P1 * X * P2` over any commutative ring
  have hentry : ∀ {R : Type} [CommRing R] (f : ZMod 2 →+* R) (X : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3),
      (P1.map f * X * P2.map f) i j = X (σ1 i) (σ2⁻¹ j) := by
    intro R _ f X i j
    simp only [Matrix.mul_apply, Matrix.map_apply, P1, P2, toMat_permMatM3]
    rw [Finset.sum_eq_single (σ2⁻¹ j)]
    · rw [Finset.sum_eq_single (σ1 i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hne : σ2 k ≠ j := fun h => hk (by simp [← h])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Action of `P1 * X * P2` on `oddperm` in characteristic 2
  have hodd_perm : ∀ {R : Type} [CommRing R] [CharP R 2] (f : ZMod 2 →+* R) (X : Matrix (Fin 3) (Fin 3) R),
      oddperm (P1.map f * X * P2.map f) =
        if Equiv.Perm.sign (σ1 * σ2) = 1 then oddperm X else X.det + oddperm X := by
    intro R _ _ f X
    have hprod : ∀ τ : Equiv.Perm (Fin 3),
        ∏ i : Fin 3, (P1.map f * X * P2.map f) (τ i) i = ∏ j : Fin 3, X ((σ1 * τ * σ2) j) j := by
      intro τ
      simp_rw [hentry f X]
      refine Fintype.prod_equiv σ2⁻¹ _ _ fun i => ?_
      simp [Equiv.Perm.mul_apply]
    have hdet_eq : X.det = ∑ τ : Equiv.Perm (Fin 3), ∏ j : Fin 3, X (τ j) j := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
        simp [h1, CharTwo.neg_eq]
    split_ifs with hsgn
    · rw [oddperm, oddperm]
      refine Finset.sum_bij (fun τ _ => σ1 * τ * σ2) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [map_mul, map_mul, mul_right_comm, ← map_mul, hsgn, hτ]; simp
      · intro τ1 _ τ2 _ h
        exact mul_left_cancel (mul_right_cancel h)
      · intro τ hτ
        refine ⟨σ1⁻¹ * τ * σ2⁻¹, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [map_mul, map_mul, Equiv.Perm.sign_inv, Equiv.Perm.sign_inv, mul_right_comm, ← map_mul, hsgn, hτ]; simp
      · intro τ _; exact hprod τ
    · have hsgn_neg : Equiv.Perm.sign (σ1 * σ2) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (σ1 * σ2)) with h | h
        · exact absurd h hsgn
        · exact h
      have heven : oddperm (P1.map f * X * P2.map f) =
          ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) => Equiv.Perm.sign τ = 1),
            ∏ j : Fin 3, X (τ j) j := by
        rw [oddperm]
        refine Finset.sum_bij (fun τ _ => σ1 * τ * σ2) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [map_mul, map_mul, mul_right_comm, ← map_mul, hsgn_neg, hτ]; simp
        · intro τ1 _ τ2 _ h
          exact mul_left_cancel (mul_right_cancel h)
        · intro τ hτ
          refine ⟨σ1⁻¹ * τ * σ2⁻¹, ?_, by group⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          rw [map_mul, map_mul, Equiv.Perm.sign_inv, Equiv.Perm.sign_inv, mul_right_comm, ← map_mul, hsgn_neg, hτ]; simp
        · intro τ _; exact hprod τ
      have hsplit : X.det = oddperm (P1.map f * X * P2.map f) + oddperm X := by
        rw [hdet_eq, heven, oddperm, ← Finset.sum_union]
        · congr 1; ext τ
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          exact Int.units_eq_one_or (Equiv.Perm.sign τ)
        · rw [Finset.disjoint_left]; intro τ h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1] at h2; exact absurd h2 (by decide)
      rw [hsplit, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  -- `det M = C (det A0)` because `1 + P U P⁻¹` is conjugate to `1 + U`
  let C3 : ZMod 2 →+* MvPolynomial (Fin 3 × Fin 3) (ZMod 2) := MvPolynomial.C
  have hdetM : M.det = C3 A0.det := by
    have hM_fac : M = A0.map C3 * (P.map C3 * (1 + strictUpperU (ZMod 2) 3) * Pinv.map C3) := by
      have hPP : P.map C3 * Pinv.map C3 = 1 := by
        rw [← hmap_mul, hP, Matrix.map_one C3 (map_zero _) (map_one _)]
      simp only [M, C3, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hmap_mul, Matrix.mul_assoc]
      change _ = A0.map C3 * (P.map C3 * Pinv.map C3) + _
      rw [hPP, Matrix.mul_one]
    have hdetU : (1 + strictUpperU (ZMod 2) 3).det = 1 := by
      rw [Matrix.det_fin_three]
      simp [strictUpperU]
    have hPPdet : (P.map C3).det * (Pinv.map C3).det = 1 := by
      rw [← Matrix.det_mul, ← hmap_mul, hP, Matrix.map_one C3 (map_zero _) (map_one _),
          Matrix.det_one]
    rw [hM_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hdetU, mul_one, hPPdet, mul_one]
    exact (RingHom.map_det C3 A0).symm
  rw [delta3, hM', delta3]
  have h1 := hodd_perm C3 M
  have h2 := hodd_perm (RingHom.id (ZMod 2)) A0
  have hP1id : P1.map (RingHom.id (ZMod 2)) = P1 := by ext i j; rfl
  have hP2id : P2.map (RingHom.id (ZMod 2)) = P2 := by ext i j; rfl
  rw [hP1id, hP2id] at h2
  rw [h1, h2]
  split_ifs
  · rfl
  · rw [map_add, hdetM]
    have hsub : ∀ x y : MvPolynomial (Fin 3 × Fin 3) (ZMod 2), x - y = x + y := fun x y => by
      rw [sub_eq_add_neg, CharTwo.neg_eq]
    rw [hsub, hsub]
    calc MvPolynomial.C A0.det + oddperm M + (MvPolynomial.C A0.det + MvPolynomial.C (oddperm A0))
        = (MvPolynomial.C A0.det + MvPolynomial.C A0.det) + (oddperm M + MvPolynomial.C (oddperm A0)) := by ring
      _ = oddperm M + MvPolynomial.C (oddperm A0) := by rw [CharTwo.add_self_eq_zero, zero_add]

lemma obs8_eq_geom_on_reps :
    orbitReps.all (fun a0 =>
      all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
        let p := (r0, r1, r2)
        !det3 p || (obs8Bool a0 p (inv3 p) == geomPass a0 (col0 p) (row2 (inv3 p))))))) = true := by
  decide

lemma gl3_covered_by_orbits :
    all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
      let a0 := (r0, r1, r2)
      !det3 a0 ||
      orbitReps.any (fun rep =>
        s3Perms.any (fun σ1 =>
          s3Perms.any (fun σ2 =>
            a0 == mul3 (mul3 (permMatM3 σ1) rep) (permMatM3 σ2))))))) = true := by
  decide

lemma geomPass_perm_inv_check :
    s3Perms.all (fun σ1 =>
      s3Perms.all (fun σ2 =>
        orbitReps.all (fun rep =>
          all7 (fun v => all7 (fun w =>
            let a0 := mul3 (mul3 (permMatM3 σ1) rep) (permMatM3 σ2)
            let v' := matVec3 (permMatM3 σ2⁻¹) v
            let w' := matVec3 (permMatM3 σ2⁻¹) w
            dot3 v w || (geomPass a0 v' w' == geomPass rep v w)))))) = true := by
  decide

lemma col0_mul3_perm (σ : Equiv.Perm (Fin 3)) (p : M3) :
    col0 (mul3 (permMatM3 σ) p) = matVec3 (permMatM3 σ) (col0 p) := by
  rfl

lemma row2_mul3_perm_check :
    s3Perms.all (fun σ =>
      all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
        let p := (r0, r1, r2)
        row2 (mul3 p (permMatM3 σ)) == matVec3 (permMatM3 σ⁻¹) (row2 p))))) = true := by
  decide

lemma inv3_mul3_perm_check :
    s3Perms.all (fun σ =>
      all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
        let p := (r0, r1, r2)
        !det3 p || (inv3 (mul3 (permMatM3 σ⁻¹) p) == mul3 (inv3 p) (permMatM3 σ)))))) = true := by
  decide

lemma det3_mul3_perm_check :
    s3Perms.all (fun σ =>
      all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
        let p := (r0, r1, r2)
        det3 (mul3 (permMatM3 σ) p) == det3 p)))) = true := by
  decide

lemma dot3_col0_row2_inv_check :
    all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
      let p := (r0, r1, r2)
      !det3 p || !dot3 (col0 p) (row2 (inv3 p))))) = true := by
  decide

/-- **Closed-Form Geometric Equivalence Theorem** for ALL `168 × 168` pairs `(A_0, P)` in `GL_3(F_2)`:
`Δ_3(A_0, P, P⁻¹)` satisfies all 8 obstruction equations of Propositions 2–3 iff `geomPass` holds. -/
theorem passesObs8_delta3_iff_geomPass (A0 P : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hA0 : A0.det = 1) (hP : P.det = 1) :
    passesObs8 (delta3 A0 P (toMat (inv3 (ofMat P)))) ↔
      geomPass (ofMat A0) (col0 (ofMat P)) (row2 (inv3 (ofMat P))) = true := by
  set a0 := ofMat A0
  set p := ofMat P
  have ha0 : det3 a0 = true := (det3_ofMat_iff A0).mpr hA0
  have hp : det3 p = true := (det3_ofMat_iff P).mpr hP
  -- Decompose `a0 = Π1 * rep * Π2` for one of the 7 orbit reps
  have ⟨ha0_0, ha0_1, ha0_2⟩ := det3_rows_ne_zero a0 ha0
  have hcov := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp gl3_covered_by_orbits a0.1 ha0_0) a0.2.1 ha0_1) a0.2.2 ha0_2
  simp only [ha0, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨rep, hrep_mem, σ1, hσ1_mem, σ2, hσ2_mem, ha0_eq_raw⟩ := hcov
  have ha0_eq : a0 = mul3 (mul3 (permMatM3 σ1) rep) (permMatM3 σ2) := ha0_eq_raw
  -- Define `q = Π2 * p`, so `p = Π2⁻¹ * q`
  set q := mul3 (permMatM3 σ2) p
  have hq_det : det3 q = true := by
    have ⟨hp0, hp1, hp2⟩ := det3_rows_ne_zero p hp
    have h := List.all_eq_true.mp det3_mul3_perm_check σ2 hσ2_mem
    have h := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp h p.1 hp0) p.2.1 hp1) p.2.2 hp2
    simp only [beq_iff_eq, hp] at h; exact h
  have hp_eq : mul3 (permMatM3 σ2⁻¹) q = p := by
    have : toMat (mul3 (permMatM3 σ2⁻¹) q) = toMat p := by
      simp only [q, mul_toMat, ← Matrix.mul_assoc]
      have h2i2 : toMat (permMatM3 σ2⁻¹) * toMat (permMatM3 σ2) = 1 := by
        simpa using permMatM3_mul_inv σ2⁻¹
      rw [h2i2, Matrix.one_mul]
    rw [← ofMat_toMat (mul3 (permMatM3 σ2⁻¹) q), this, ofMat_toMat]
  have hpinv_eq : inv3 p = mul3 (inv3 q) (permMatM3 σ2) := by
    have ⟨hq0, hq1, hq2⟩ := det3_rows_ne_zero q hq_det
    have h := List.all_eq_true.mp inv3_mul3_perm_check σ2 hσ2_mem
    have h := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp h q.1 hq0) q.2.1 hq1) q.2.2 hq2
    simp only [hq_det, Bool.not_true, Bool.false_or, beq_iff_eq, hp_eq] at h
    exact h
  -- 1) Reduce LHS `passesObs8 (delta3 A0 P Pinv)` to `obs8Bool rep q (inv3 q) = true`
  have hlhs : passesObs8 (delta3 A0 P (toMat (inv3 p))) ↔ obs8Bool rep q (inv3 q) = true := by
    have hA0' : A0 = toMat (permMatM3 σ1) * toMat rep * toMat (permMatM3 σ2) := by
      rw [← toMat_ofMat A0]; change toMat a0 = _; rw [ha0_eq, mul_toMat, mul_toMat]
    have hP' : P = toMat (permMatM3 σ2⁻¹) * toMat q := by
      rw [← toMat_ofMat P]; change toMat p = _; rw [← hp_eq, mul_toMat]
    have hPinv' : toMat (inv3 p) = toMat (inv3 q) * toMat (permMatM3 σ2) := by
      rw [hpinv_eq, mul_toMat]
    rw [hA0', hP', hPinv', delta3_perm_inv σ1 σ2 (toMat rep) (toMat q) (toMat (inv3 q)) (toMat_mul_inv3 q hq_det)]
    exact passesObs8_delta3_iff_obs8Bool rep q (inv3 q)
  -- 2) On `rep`, `obs8Bool rep q (inv3 q) = geomPass rep (col0 q) (row2 (inv3 q))`
  have hrep_eq : obs8Bool rep q (inv3 q) = geomPass rep (col0 q) (row2 (inv3 q)) := by
    have ⟨hq0, hq1, hq2⟩ := det3_rows_ne_zero q hq_det
    have h := List.all_eq_true.mp obs8_eq_geom_on_reps rep hrep_mem
    have h := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp h q.1 hq0) q.2.1 hq1) q.2.2 hq2
    simp only [hq_det, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  -- 3) By `geomPass_perm_inv_check`, `geomPass a0 (col0 p) (row2 (inv3 p)) = geomPass rep (col0 q) (row2 (inv3 q))`
  have hrhs : geomPass a0 (col0 p) (row2 (inv3 p)) = geomPass rep (col0 q) (row2 (inv3 q)) := by
    have hcol : col0 p = matVec3 (permMatM3 σ2⁻¹) (col0 q) := by
      rw [← hp_eq, col0_mul3_perm]
    have hrow : row2 (inv3 p) = matVec3 (permMatM3 σ2⁻¹) (row2 (inv3 q)) := by
      rw [hpinv_eq]
      have hqi_det : det3 (inv3 q) = true := by
        have h1 : (toMat q * toMat (inv3 q)).det = 1 := by rw [toMat_mul_inv3 q hq_det, Matrix.det_one]
        rw [Matrix.det_mul, det_toMat q, det_toMat (inv3 q), hq_det] at h1
        cases h : det3 (inv3 q) <;> simp [h, toZ] at h1 ⊢
      have ⟨hi0, hi1, hi2⟩ := det3_rows_ne_zero (inv3 q) hqi_det
      have h := List.all_eq_true.mp row2_mul3_perm_check σ2 hσ2_mem
      have h := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp h (inv3 q).1 hi0) (inv3 q).2.1 hi1) (inv3 q).2.2 hi2
      simp only [beq_iff_eq] at h; exact h
    have hcol_nz : col0 q ≠ (false, false, false) := by
      intro h0
      have hdet0 : det3 q = false := by
        rcases q with ⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩, ⟨q20, q21, q22⟩⟩
        simp only [col0, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl, rfl⟩; simp [det3]
      rw [hq_det] at hdet0; exact Bool.noConfusion hdet0
    have hrow_nz : row2 (inv3 q) ≠ (false, false, false) := by
      have hqi_det : det3 (inv3 q) = true := by
        have h1 : (toMat q * toMat (inv3 q)).det = 1 := by rw [toMat_mul_inv3 q hq_det, Matrix.det_one]
        rw [Matrix.det_mul, det_toMat q, det_toMat (inv3 q), hq_det] at h1
        cases h : det3 (inv3 q) <;> simp [h, toZ] at h1 ⊢
      exact (det3_rows_ne_zero (inv3 q) hqi_det).2.2
    have hdot : dot3 (col0 q) (row2 (inv3 q)) = false := by
      have ⟨hq0, hq1, hq2⟩ := det3_rows_ne_zero q hq_det
      have h := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp dot3_col0_row2_inv_check q.1 hq0) q.2.1 hq1) q.2.2 hq2
      simp only [hq_det, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
      exact h
    have hgp := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp geomPass_perm_inv_check σ1 hσ1_mem) σ2 hσ2_mem) rep hrep_mem
    have hgp := (all7_iff _).mp ((all7_iff _).mp hgp (col0 q) hcol_nz) (row2 (inv3 q)) hrow_nz
    simp only [hdot, Bool.false_or, beq_iff_eq] at hgp
    rw [ha0_eq, hcol, hrow]
    exact hgp
  rw [hlhs, hrep_eq, hrhs]

/-- **Borel Invariance Theorem**: right-multiplying `P` by any upper-triangular `B ∈ B_3(F_2)`
preserves `passesObs8 (delta3 A_0 P P⁻¹)`. -/
theorem passesObs8_borel_invariant (A0 P B : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hA0 : A0.det = 1) (hP : P.det = 1)
    (hB00 : B 0 0 = 1) (hB11 : B 1 1 = 1) (hB22 : B 2 2 = 1)
    (hB10 : B 1 0 = 0) (hB20 : B 2 0 = 0) (hB21 : B 2 1 = 0) :
    passesObs8 (delta3 A0 (P * B) (toMat (inv3 (ofMat (P * B))))) ↔
      passesObs8 (delta3 A0 P (toMat (inv3 (ofMat P)))) := by
  have hBdet : B.det = 1 := by
    rw [Matrix.det_fin_three, hB00, hB11, hB22, hB10, hB20, hB21]; ring
  have hPBdet : (P * B).det = 1 := by rw [Matrix.det_mul, hP, hBdet, mul_one]
  rw [passesObs8_delta3_iff_geomPass A0 (P * B) hA0 hPBdet,
      passesObs8_delta3_iff_geomPass A0 P hA0 hP]
  have hcol : col0 (ofMat (P * B)) = col0 (ofMat P) := by
    simp only [col0, ofMat, Matrix.mul_apply, Fin.sum_univ_three, hB00, hB10, hB20, mul_one, mul_zero, add_zero]
  have hrow : row2 (inv3 (ofMat (P * B))) = row2 (inv3 (ofMat P)) := by
    -- `inv(P * B) = inv(B) * inv(P)` and row 2 of `inv(B)` is `(0, 0, 1)`
    have hPB_inv : toMat (inv3 (ofMat (P * B))) = toMat (inv3 (ofMat B)) * toMat (inv3 (ofMat P)) := by
      have h1 : (P * B) * toMat (inv3 (ofMat (P * B))) = 1 := by
        simpa [toMat_ofMat] using toMat_mul_inv3 (ofMat (P * B)) ((det3_ofMat_iff _).mpr hPBdet)
      have h2 : (P * B) * (toMat (inv3 (ofMat B)) * toMat (inv3 (ofMat P))) = 1 := by
        have hBi : B * toMat (inv3 (ofMat B)) = 1 := by
          simpa [toMat_ofMat] using toMat_mul_inv3 (ofMat B) ((det3_ofMat_iff _).mpr hBdet)
        have hPi : P * toMat (inv3 (ofMat P)) = 1 := by
          simpa [toMat_ofMat] using toMat_mul_inv3 (ofMat P) ((det3_ofMat_iff _).mpr hP)
        calc (P * B) * (toMat (inv3 (ofMat B)) * toMat (inv3 (ofMat P)))
            = P * (B * toMat (inv3 (ofMat B))) * toMat (inv3 (ofMat P)) := by simp only [Matrix.mul_assoc]
          _ = P * 1 * toMat (inv3 (ofMat P)) := by rw [hBi]
          _ = 1 := by rw [Matrix.mul_one, hPi]
      have hPBu : IsUnit (P * B).det := by rw [hPBdet]; exact isUnit_one
      have hinvL : (P * B)⁻¹ * (P * B) = 1 := Matrix.nonsing_inv_mul (P * B) hPBu
      calc toMat (inv3 (ofMat (P * B)))
          = 1 * toMat (inv3 (ofMat (P * B))) := (Matrix.one_mul _).symm
        _ = (P * B)⁻¹ * ((P * B) * toMat (inv3 (ofMat (P * B)))) := by rw [← hinvL, Matrix.mul_assoc]
        _ = (P * B)⁻¹ * ((P * B) * (toMat (inv3 (ofMat B)) * toMat (inv3 (ofMat P)))) := by rw [h1, h2]
        _ = ((P * B)⁻¹ * (P * B)) * (toMat (inv3 (ofMat B)) * toMat (inv3 (ofMat P))) := by simp only [Matrix.mul_assoc]
        _ = toMat (inv3 (ofMat B)) * toMat (inv3 (ofMat P)) := by rw [hinvL, Matrix.one_mul]
    have hBi_row2 : toMat (inv3 (ofMat B)) 2 0 = 0 ∧ toMat (inv3 (ofMat B)) 2 1 = 0 ∧ toMat (inv3 (ofMat B)) 2 2 = 1 := by
      simp [toMat, inv3, ofMat, getM, getV, hB00, hB11, hB22, hB10, hB20, hB21, ofZ, toZ]
    have hrow_eq : ∀ j : Fin 3, toMat (inv3 (ofMat (P * B))) 2 j = toMat (inv3 (ofMat P)) 2 j := by
      intro j
      rw [hPB_inv, Matrix.mul_apply, Fin.sum_univ_three, hBi_row2.1, hBi_row2.2.1, hBi_row2.2.2]
      simp
    have h0 := congrArg ofZ (hrow_eq 0)
    have h1 := congrArg ofZ (hrow_eq 1)
    have h2 := congrArg ofZ (hrow_eq 2)
    simp only [toMat, Matrix.of_apply, getM, getV, ofZ_toZ] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  rw [hcol, hrow]

/-- **Exact Cardinality of `GL_3(F_2)`**: `|GL_3(F_2)| = 168`. -/
theorem gl3_card_eq_168 :
    Fintype.card { A : Matrix (Fin 3) (Fin 3) (ZMod 2) // A.det = 1 } = 168 := by
  have heq : { A : Matrix (Fin 3) (Fin 3) (ZMod 2) // A.det = 1 } ≃ { a : M3 // det3 a = true } :=
    { toFun := fun ⟨A, hA⟩ => ⟨ofMat A, (det3_ofMat_iff A).mpr hA⟩
      invFun := fun ⟨a, ha⟩ => ⟨toMat a, by rw [det_toMat, ha]; rfl⟩
      left_inv := fun ⟨A, _⟩ => Subtype.ext (toMat_ofMat A)
      right_inv := fun ⟨a, _⟩ => Subtype.ext (ofMat_toMat a) }
  rw [Fintype.card_congr heq]
  have hsum : Fintype.card { a : M3 // det3 a = true } = gl3Count := by
    rw [Fintype.card_subtype]
    have hcard_fn : ∀ f : M3 → ℕ,
        (∑ a : M3, f a) =
          ∑ r0 : V3, ∑ r1 : V3, ∑ r2 : V3, f (r0, r1, r2) := by
      intro f
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun r0 _ => Fintype.sum_prod_type _]
    have hsum_v3 : ∀ g : V3 → ℕ, g (false, false, false) = 0 → (∑ v : V3, g v) = sum7 g := by
      intro g hg
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp [sum7]
      omega
    rw [Finset.card_filter, hcard_fn]
    rw [hsum_v3 _ (by
      refine Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun r2 _ => ?_
      simp [det3])]
    have h1 : ∀ r0 : V3,
        (∑ r1 : V3, ∑ r2 : V3, if det3 (r0, r1, r2) = true then 1 else 0) =
          sum7 (fun r1 => sum7 (fun r2 => if det3 (r0, r1, r2) then 1 else 0)) := by
      intro r0
      rw [hsum_v3 _ (by refine Finset.sum_eq_zero fun r2 _ => ?_; simp [det3])]
      congr 1; funext r1
      exact hsum_v3 _ (by simp [det3])
    simp_rw [h1]; rfl
  rw [hsum]; decide

/-- **Complete Distribution Theorem over `GL_3(F_2)`**:
Among the 168 matrices in `GL_3(F_2)` (each tested against all 21 flags):
- `18` matrices have `18/21` passing flags;
- `108` matrices have `16/21` passing flags;
- `36` matrices have `13/21` passing flags;
- `6` matrices (the permutation matrices `S_3`) have `12/21` passing flags;
- Total passing `(A_0, flag)` pairs = `2592 / 3528`, and EVERY `A_0 ∈ GL_3(F_2)` has `≥ 12` passing flags. -/
theorem gl3_passing_flag_distribution :
    gl3Count = 168 ∧
    distCount 18 = 18 ∧
    distCount 16 = 108 ∧
    distCount 13 = 36 ∧
    distCount 12 = 6 ∧
    totalPass = 2592 ∧
    (∀ a : M3, det3 a = true → 12 ≤ countPassingFlags a) := by
  have hall : all7 (fun r0 => all7 (fun r1 => all7 (fun r2 =>
      !det3 (r0, r1, r2) || decide (12 ≤ countPassingFlags (r0, r1, r2))))) = true := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro a ha
  have ⟨h0, h1, h2⟩ := det3_rows_ne_zero a ha
  have h := (all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp hall a.1 h0) a.2.1 h1) a.2.2 h2
  simp only [ha, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

/-- Helper: every valid flag `(v, w)` with `v ≠ 0`, `w ≠ 0`, `v · w = 0` is realized by some `P ∈ GL_3(F_2)`. -/
lemma flag_exists_mat_check :
    all7 (fun v => all7 (fun w =>
      dot3 v w ||
      all7 (fun c1 => all7 (fun c2 =>
        let p : M3 := ((v.1, c1.1, c2.1), (v.2.1, c1.2.1, c2.2.1), (v.2.2, c1.2.2, c2.2.2))
        !(det3 p && (row2 (inv3 p) == w)))) == false)) = true := by
  decide

/-- **No Base Point in `GL_3(F_2)` Is Completely Obstructed**:
For EVERY `A_0 ∈ GL_3(F_2)`, there exists an invertible `P ∈ GL_3(F_2)` (`P * P_inv = 1`)
such that `Δ_3(A_0, P, P_inv)` satisfies all 8 obstruction equations of Propositions 2 and 3. -/
theorem gl3_every_basepoint_has_passing_flag (A0 : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hA0 : A0.det = 1) :
    ∃ P Pinv : Matrix (Fin 3) (Fin 3) (ZMod 2), P * Pinv = 1 ∧ passesObs8 (delta3 A0 P Pinv) := by
  have hge12 : 12 ≤ countPassingFlags (ofMat A0) :=
    gl3_passing_flag_distribution.2.2.2.2.2.2 (ofMat A0) ((det3_ofMat_iff A0).mpr hA0)
  -- Extract a passing flag `(v, w)` with `dot3 v w = false` and `geomPass (ofMat A0) v w = true`
  have hex_vw : ∃ v w : V3, v ≠ (false, false, false) ∧ w ≠ (false, false, false) ∧
      dot3 v w = false ∧ geomPass (ofMat A0) v w = true := by
    by_contra hno
    push Not at hno
    have h0 : countPassingFlags (ofMat A0) = 0 := by
      have hzero : ∀ v w : V3, v ≠ (false, false, false) → w ≠ (false, false, false) →
          (if !dot3 v w && geomPass (ofMat A0) v w then 1 else 0) = 0 := by
        intro v w hv hw
        cases hd : dot3 v w
        · have hg := hno v w hv hw hd
          have hgf : geomPass (ofMat A0) v w = false := Bool.eq_false_iff.mpr hg
          simp [hgf]
        · simp
      have hsum7_zero : ∀ f : V3 → ℕ, (∀ u : V3, u ≠ (false, false, false) → f u = 0) → sum7 f = 0 := by
        intro f hf
        simp only [sum7]
        rw [hf _ (by decide), hf _ (by decide), hf _ (by decide), hf _ (by decide),
            hf _ (by decide), hf _ (by decide), hf _ (by decide)]
      exact hsum7_zero _ fun v hv => hsum7_zero _ fun w hw => hzero v w hv hw
    omega
  obtain ⟨v, w, hv, hw, hdot, hgp⟩ := hex_vw
  -- Realize `(v, w)` by an invertible `p : M3` with `col0 p = v` and `row2 (inv3 p) = w`
  have hfl := (all7_iff _).mp ((all7_iff _).mp flag_exists_mat_check v hv) w hw
  simp only [hdot, Bool.false_or, beq_iff_eq] at hfl
  have hex_p : ∃ c1 c2 : V3,
      let p : M3 := ((v.1, c1.1, c2.1), (v.2.1, c1.2.1, c2.2.1), (v.2.2, c1.2.2, c2.2.2))
      det3 p = true ∧ row2 (inv3 p) = w := by
    by_contra hno
    push Not at hno
    have htrue : all7 (fun c1 => all7 (fun c2 =>
        let p : M3 := ((v.1, c1.1, c2.1), (v.2.1, c1.2.1, c2.2.1), (v.2.2, c1.2.2, c2.2.2))
        !(det3 p && (row2 (inv3 p) == w)))) = true := by
      rw [all7_iff]; intro c1 _; rw [all7_iff]; intro c2 _
      have h := hno c1 c2
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      cases hd : det3 ((v.1, c1.1, c2.1), (v.2.1, c1.2.1, c2.2.1), (v.2.2, c1.2.2, c2.2.2))
      · exact Or.inl rfl
      · exact Or.inr fun heq => h ⟨hd, heq⟩
    rw [htrue] at hfl; exact Bool.noConfusion hfl
  obtain ⟨c1, c2, hp_det, hrow2⟩ := hex_p
  let p : M3 := ((v.1, c1.1, c2.1), (v.2.1, c1.2.1, c2.2.1), (v.2.2, c1.2.2, c2.2.2))
  refine ⟨toMat p, toMat (inv3 p), toMat_mul_inv3 p hp_det, ?_⟩
  have hPdet : (toMat p).det = 1 := by rw [det_toMat, hp_det]; rfl
  have hobs := (passesObs8_delta3_iff_geomPass A0 (toMat p) hA0 hPdet).mpr
  rw [ofMat_toMat] at hobs
  exact hobs (by simpa [p, col0, hrow2] using hgp)

end GL3F2Classification

end PermSlices.Core
