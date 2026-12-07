import PermSlices.Core

/-!
# `PermSlices.Mod4Linearization`: Exact First-Order Mod-4 Lift Criterion & Image Dimension

Standalone module importing the foundational lemmas from `PermSlices.Core`
(pure core Lean 4 + Mathlib, zero `macro`/`syntax`/`notation`/`elab`, zero `sorry`).

## Setup
- `n ≥ 2`, `k` a field of characteristic 2;
- `R` a commutative ring with `4 = 0`, surjective quotient `π : R →+* k` (`R / 2R ≅ k`),
  and `ker(· 2 : R → R) = 2R` (encoded cleanly as `∀ x : R, 2 * x = 0 ↔ π x = 0`;
  standard examples include `R = ZMod 4` and `R = W_2(k)`);
- `U(t) = strictUpperU k n`, `P(t) = pathMat k n = (I_n + U(t))⁻¹`,
  `ℒ_eff = linMapEff k n : (Edge n × PairLE n → k) →ₗ[k] MvPolynomial (Fin n × Fin n) k`;
- Mod-2 obstruction polynomial
  `Δ_n(Ā_0, P̄)(t) := oddperm(Ā_0 + Ā_0 P̄ U(t) P̄⁻¹) - oddperm(Ā_0) ∈ k[t_{ij}]`.

## Main Theorems
1. **`prop_1_lift_iff_mem_range_linMapEff`** (Proposition 1, Part 1):
   For `A_0, P̃ ∈ GL_n(R)` reducing to `Ā_0, P̄ ∈ GL_n(k)`, there exists a linear matrix function
   `Y(t) = ∑_{i<j} t_{ij} D_{ij}` over `R` such that
   `perm_n(A_0 + A_0 P̃ (U(t) + 2 Y(t)) P̃⁻¹) = perm_n(A_0)` in `R[t_{ij}]`
   if and only if `Δ_n(Ā_0, P̄) ∈ Im(ℒ_eff)`.
2. **`prop_1_image_finrank`** (Proposition 1, Part 2):
   For every field `k` of characteristic 2 and every `n ≥ 2`:
   `dim_k Im(ℒ_eff) = C(n, 2) * C(n + 1, 2) - (n^3 + 8 - 7*n) / 2 = (n^4 + 14*n - (2*n^3 + n^2 + 16)) / 4`.
-/

namespace PermSlices.Mod4Linearization

open Matrix Finset PermSlices.Core

/-- Mod-2 obstruction polynomial `Δ_n(Ā_0, P̄)(t) = oddperm(Ā_0 + Ā_0 P̄ U(t) P̄⁻¹) - oddperm(Ā_0)`. -/
noncomputable def deltaN {k : Type*} [CommRing k] {n : ℕ}
    (A0 P Pinv : Matrix (Fin n) (Fin n) k) : MvPolynomial (Fin n × Fin n) k :=
  oddperm (A0.map MvPolynomial.C +
    (A0 * P).map MvPolynomial.C * strictUpperU k n * Pinv.map MvPolynomial.C) -
  MvPolynomial.C (oddperm A0)

/-- Alternating path matrix `∑_{r < n} (-1)^r U(t)^r`, exact inverse of `1 + U(t)` over any `CommRing R`. -/
noncomputable def altPathMat (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  ∑ r ∈ Finset.range n, ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • (strictUpperU R n) ^ r

lemma one_add_strictUpperU_mul_altPathMat (R : Type*) [CommRing R] (n : ℕ) :
    (1 + strictUpperU R n) * altPathMat R n = 1 := by
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · set U := strictUpperU R n
    have hUn : U ^ n = 0 := strictUpperU_pow_n_eq_zero R n
    have hsum : (1 + U) * altPathMat R n =
        (∑ r ∈ Finset.range n, ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • U ^ r) +
        (∑ r ∈ Finset.range n, ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • U ^ (r + 1)) := by
      rw [Matrix.add_mul, Matrix.one_mul]
      congr 1
      rw [altPathMat, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.mul_smul, pow_succ']
    rw [hsum]
    have hsplit1 : ∑ r ∈ Finset.range n, ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • U ^ r =
        1 + ∑ r ∈ Finset.range (n - 1), ((-1 : MvPolynomial (Fin n × Fin n) R) ^ (r + 1)) • U ^ (r + 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
      rw [Finset.sum_range_succ', pow_zero, pow_zero, one_smul, add_comm]
      rfl
    have hsplit2 : ∑ r ∈ Finset.range n, ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • U ^ (r + 1) =
        (∑ r ∈ Finset.range (n - 1), ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • U ^ (r + 1)) +
        ((-1 : MvPolynomial (Fin n × Fin n) R) ^ (n - 1)) • U ^ n := by
      rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
      rw [Finset.sum_range_succ]; rfl
    rw [hsplit1, hsplit2, hUn, smul_zero, add_zero, add_assoc, ← Finset.sum_add_distrib]
    have hzero : ∑ r ∈ Finset.range (n - 1),
        (((-1 : MvPolynomial (Fin n × Fin n) R) ^ (r + 1)) • U ^ (r + 1) +
         ((-1 : MvPolynomial (Fin n × Fin n) R) ^ r) • U ^ (r + 1)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← add_smul, pow_succ]
      have h0 : (-1 : MvPolynomial (Fin n × Fin n) R) ^ r * -1 + (-1) ^ r = 0 := by ring
      rw [h0, zero_smul]
    rw [hzero, add_zero]

lemma det_one_add_strictUpperU (R : Type*) [CommRing R] (n : ℕ) :
    (1 + strictUpperU R n).det = 1 := by
  have htri : (1 + strictUpperU R n).BlockTriangular id := by
    intro i j hij
    simp only [Matrix.add_apply, Matrix.one_apply, strictUpperU, Matrix.of_apply]
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬(i < j) := not_lt_of_gt hij
    simp [hne, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [strictUpperU]

lemma map_strictUpperU {R k : Type*} [CommRing R] [CommRing k] (π : R →+* k) (n : ℕ) :
    (strictUpperU R n).map (MvPolynomial.map π) = strictUpperU k n := by
  apply Matrix.ext; intro i j
  simp only [Matrix.map_apply, strictUpperU, Matrix.of_apply]
  split_ifs <;> simp

lemma map_altPathMat {R k : Type*} [CommRing R] [CommRing k] [CharP k 2] (π : R →+* k) (n : ℕ) :
    (altPathMat R n).map (MvPolynomial.map π) = pathMat k n := by
  have hmap_sum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R)),
      (∑ r ∈ s, f r).map (MvPolynomial.map π) = ∑ r ∈ s, (f r).map (MvPolynomial.map π) := by
    intro s f; apply Matrix.ext; intro i j; simp [Matrix.sum_apply, map_sum]
  have hmap_pow : ∀ (r : ℕ),
      ((strictUpperU R n) ^ r).map (MvPolynomial.map π) = (strictUpperU k n) ^ r := by
    intro r
    induction r with
    | zero =>
      apply Matrix.ext; intro i j
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ r ih =>
      rw [pow_succ, pow_succ, Matrix.map_mul (f := MvPolynomial.map π), ih, map_strictUpperU]
  simp only [altPathMat, pathMat, hmap_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  apply Matrix.ext; intro i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_neg, map_one,
    CharTwo.neg_eq, one_pow, one_mul]
  exact congrFun (congrFun (hmap_pow r) i) j

lemma pathMat_apply_eq_zero_of_gt (k : Type*) [CommRing k] {n : ℕ} (a b : Fin n) (hab : b < a) :
    pathMat k n a b = 0 := by
  simp only [pathMat, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  exact strictUpperU_pow_apply_eq_zero k n r a b (by have : b.val < a.val := hab; omega)

/-- Relating `linOpL k n Y` on entrywise-linear `Y = ∑_e t_e D_e` to `linMapEff k n`. -/
lemma linOpL_eq_linMapEff (k : Type*) [CommRing k] {n : ℕ}
    (D : Edge n → Matrix (Fin n) (Fin n) k) :
    linOpL k n (∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) k) • (D e).map MvPolynomial.C) =
      linMapEff k n (fun x => D x.1 x.2.1.2 x.2.1.1) := by
  simp only [linOpL, linMapEff, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Finset.mul_sum]
  have hswap : ∑ a : Fin n, ∑ e : Edge n, ∑ b : Fin n,
      pathMat k n a b * (MvPolynomial.X e.1 * MvPolynomial.C (D e b a)) =
      ∑ e : Edge n, ∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.C (D e b a) * (MvPolynomial.X e.1 * pathMat k n a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), hswap, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  rw [← Fintype.sum_prod_type']
  symm
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2)
    (fun p => by simp)
    (fun p => MvPolynomial.C (D e p.2 p.1) * (MvPolynomial.X e.1 * pathMat k n p.1 p.2))]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨a, b⟩ _ hnot => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
  rw [pathMat_apply_eq_zero_of_gt k a b hnot, mul_zero, mul_zero]

lemma map_oddperm {S T : Type*} [CommRing S] [CommRing T] {n : ℕ}
    (f : S →+* T) (M : Matrix (Fin n) (Fin n) S) :
    f (oddperm M) = oddperm (M.map f) := by
  simp only [oddperm, map_sum, map_prod, Matrix.map_apply]

/-- **Proposition 1, Part (1) (Exact Mod-4 Lift Criterion)**:
Let `R` be a commutative ring with surjective quotient `π : R →+* k` onto a field `k` of
characteristic 2 such that `ker(· 2 : R → R) = ker π` (i.e. `2 * x = 0 ↔ π x = 0`, which
automatically implies `4 = 0`; standard cases: `R = ZMod 4` or `R = W_2(k)`).
For any `A_0, P̃ ∈ GL_n(R)` with reductions `Ā_0, P̄ ∈ GL_n(k)`, there exists a linear matrix
function `Y(t) = ∑_{i<j} t_{ij} D_{ij}` over `R` such that
`perm_n(A_0 + A_0 P̃ (U(t) + 2 Y(t)) P̃⁻¹) = perm_n(A_0)` in `R[t_{ij}]`
if and only if `Δ_n(Ā_0, P̄) ∈ Im(ℒ_eff) ⊂ k[t_{ij}]`. -/
theorem prop_1_lift_iff_mem_range_linMapEff
    {R k : Type*} [CommRing R] [Field k] [CharP k 2]
    (π : R →+* k) (hπ_surj : Function.Surjective π)
    (h2_iff : ∀ x : R, (2 : R) * x = 0 ↔ π x = 0)
    {n : ℕ} (A0 P Pinv : Matrix (Fin n) (Fin n) R)
    (hA0 : IsUnit A0.det) (hPP : P * Pinv = 1) :
    (∃ D : Edge n → Matrix (Fin n) (Fin n) R,
      let Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
        ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) R) • (D e).map MvPolynomial.C
      let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
        A0.map (MvPolynomial.C (σ := Fin n × Fin n)) * P.map (MvPolynomial.C (σ := Fin n × Fin n)) *
          (strictUpperU R n + (2 : MvPolynomial (Fin n × Fin n) R) • Y) *
          Pinv.map (MvPolynomial.C (σ := Fin n × Fin n))
      (A0.map (MvPolynomial.C (σ := Fin n × Fin n)) + X).permanent =
        (A0.map (MvPolynomial.C (σ := Fin n × Fin n))).permanent) ↔
    deltaN (A0.map π) (P.map π) (Pinv.map π) ∈ LinearMap.range (linMapEff k n) := by
  have h4R : (4 : R) = 0 := by
    have h22 : (2 : R) * 2 = 0 := (h2_iff 2).mpr (by rw [map_ofNat]; exact CharTwo.two_eq_zero)
    have h4eq : (4 : R) = 2 * 2 := by norm_num
    rw [h4eq, h22]
  have h4P : (4 : MvPolynomial (Fin n × Fin n) R) = 0 := by
    have : (4 : MvPolynomial (Fin n × Fin n) R) = MvPolynomial.C 4 := (map_ofNat MvPolynomial.C 4).symm
    rw [this, h4R, map_zero]
  have h2P_iff : ∀ f : MvPolynomial (Fin n × Fin n) R,
      (2 : MvPolynomial (Fin n × Fin n) R) * f = 0 ↔ MvPolynomial.map π f = 0 := by
    intro f
    have hC2 : (2 : MvPolynomial (Fin n × Fin n) R) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
    rw [hC2]
    constructor
    · intro h
      ext m
      have hm := congrArg (fun p : MvPolynomial (Fin n × Fin n) R => p.coeff m) h
      simp only [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hm
      simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact (h2_iff (f.coeff m)).mp hm
    · intro h
      ext m
      have hm := congrArg (fun p : MvPolynomial (Fin n × Fin n) k => p.coeff m) h
      simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hm
      simp only [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact (h2_iff (f.coeff m)).mpr hm
  let C_R : R →+* MvPolynomial (Fin n × Fin n) R := MvPolynomial.C
  let C_k : k →+* MvPolynomial (Fin n × Fin n) k := MvPolynomial.C
  have hPP_R : P.map C_R * Pinv.map C_R = 1 := by
    rw [← Matrix.map_mul (f := C_R), hPP, Matrix.map_one C_R (map_zero _) (map_one _)]
  have hA0_unit_k : (A0.map π).det ≠ 0 := by
    have hu : IsUnit (π A0.det) := hA0.map π
    have hdet : (A0.map π).det = π A0.det := (RingHom.map_det π A0).symm
    rw [hdet]; exact hu.ne_zero
  have hcarry_iff : ∀ D : Edge n → Matrix (Fin n) (Fin n) R,
      (let Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
        ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) R) • (D e).map C_R
       let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
        A0.map C_R * P.map C_R * (strictUpperU R n + (2 : MvPolynomial (Fin n × Fin n) R) • Y) * Pinv.map C_R
       (A0.map C_R + X).permanent = (A0.map C_R).permanent) ↔
      deltaN (A0.map π) (P.map π) (Pinv.map π) =
        MvPolynomial.C (A0.map π).det *
          linMapEff k n (fun x => π (D x.1 x.2.1.2 x.2.1.1)) := by
    intro D
    dsimp only
    let Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
      ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) R) • (D e).map C_R
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
      A0.map C_R * P.map C_R * (1 + strictUpperU R n) * Pinv.map C_R
    let δ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
      A0.map C_R * P.map C_R * Y * Pinv.map C_R
    have hsplit : A0.map C_R + A0.map C_R * P.map C_R *
        (strictUpperU R n + (2 : MvPolynomial (Fin n × Fin n) R) • Y) * Pinv.map C_R =
        M + (2 : MvPolynomial (Fin n × Fin n) R) • δ := by
      simp only [M, δ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      have h1 : A0.map C_R * P.map C_R * Pinv.map C_R = A0.map C_R := by
        rw [Matrix.mul_assoc, hPP_R, Matrix.mul_one]
      rw [h1, add_assoc]
    have hcar := linearization_mod4_carry h4P (A0.map C_R) (P.map C_R) (Pinv.map C_R)
      (strictUpperU R n) (altPathMat R n) Y hPP_R
      (one_add_strictUpperU_mul_altPathMat R n) (det_one_add_strictUpperU R n)
    change (M + (2 : MvPolynomial (Fin n × Fin n) R) • δ).permanent - (A0.map C_R).permanent =
      2 * (oddperm M - oddperm (A0.map C_R) + (A0.map C_R).det * (altPathMat R n * Y).trace) at hcar
    rw [hsplit, ← sub_eq_zero, hcar, h2P_iff]
    have hmap_C : ∀ (X : Matrix (Fin n) (Fin n) R),
        (X.map C_R).map (MvPolynomial.map π) = (X.map π).map C_k := by
      intro X; apply Matrix.ext; intro i j; simp [C_R, C_k]
    have hmap_M : M.map (MvPolynomial.map π) =
        (A0.map π).map C_k + ((A0.map π) * (P.map π)).map C_k * strictUpperU k n * (Pinv.map π).map C_k := by
      simp only [M, Matrix.map_mul (f := MvPolynomial.map π), hmap_C]
      have h1U : (1 + strictUpperU R n).map (MvPolynomial.map π) = 1 + strictUpperU k n := by
        apply Matrix.ext; intro i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, strictUpperU, Matrix.of_apply]
        split_ifs <;> simp
      rw [h1U, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.map_mul (f := C_k)]
      have hPP_k : (P.map π).map C_k * (Pinv.map π).map C_k = 1 := by
        rw [← Matrix.map_mul (f := C_k), ← Matrix.map_mul (f := π), hPP,
            Matrix.map_one π (map_zero _) (map_one _), Matrix.map_one C_k (map_zero _) (map_one _)]
      rw [Matrix.mul_assoc ((A0.map π).map C_k), hPP_k, Matrix.mul_one]
    have hmap_oddA0 : MvPolynomial.map π (oddperm (A0.map C_R)) = C_k (oddperm (A0.map π)) := by
      rw [← map_oddperm C_R A0, MvPolynomial.map_C, map_oddperm π A0]
    have hmap_detA0 : MvPolynomial.map π (A0.map C_R).det = C_k (A0.map π).det := by
      have h1 : (A0.map C_R).det = C_R A0.det := (RingHom.map_det C_R A0).symm
      have h2 : (A0.map π).det = π A0.det := (RingHom.map_det π A0).symm
      rw [h1, h2, MvPolynomial.map_C]
    have hmap_Y : Y.map (MvPolynomial.map π) =
        ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) k) • ((D e).map π).map C_k := by
      apply Matrix.ext; intro i j
      simp only [Y, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C, C_R, C_k]
    have hmap_tr : MvPolynomial.map π (altPathMat R n * Y).trace =
        linMapEff k n (fun x => π (D x.1 x.2.1.2 x.2.1.1)) := by
      have htr : MvPolynomial.map π (altPathMat R n * Y).trace =
          ((altPathMat R n).map (MvPolynomial.map π) * Y.map (MvPolynomial.map π)).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
      rw [htr, map_altPathMat π n, hmap_Y]
      exact linOpL_eq_linMapEff k (fun e => (D e).map π)
    rw [map_add, map_sub, map_oddperm (MvPolynomial.map π) M, hmap_M, hmap_oddA0,
        map_mul, hmap_detA0, hmap_tr]
    change deltaN (A0.map π) (P.map π) (Pinv.map π) +
        C_k (A0.map π).det * linMapEff k n (fun x => π (D x.1 x.2.1.2 x.2.1.1)) = 0 ↔ _
    exact CharTwo.add_eq_zero
  constructor
  · rintro ⟨D, hD⟩
    have heq := (hcarry_iff D).mp hD
    refine ⟨fun x => (A0.map π).det * π (D x.1 x.2.1.2 x.2.1.1), ?_⟩
    have hsmul : linMapEff k n (fun x => (A0.map π).det * π (D x.1 x.2.1.2 x.2.1.1)) =
        (A0.map π).det • linMapEff k n (fun x => π (D x.1 x.2.1.2 x.2.1.1)) := by
      rw [← LinearMap.map_smul]; rfl
    rw [hsmul, MvPolynomial.smul_eq_C_mul, ← heq]
  · rintro ⟨c, hc⟩
    choose lift hlift using hπ_surj
    let D : Edge n → Matrix (Fin n) (Fin n) R := fun e =>
      Matrix.of fun b a => if h : a ≤ b then lift ((A0.map π).det⁻¹ * c (e, ⟨(a, b), h⟩)) else 0
    refine ⟨D, (hcarry_iff D).mpr ?_⟩
    have hcoeff_eq : (fun x : Edge n × PairLE n => π (D x.1 x.2.1.2 x.2.1.1)) =
        (A0.map π).det⁻¹ • c := by
      ext ⟨e, ⟨⟨a, b⟩, hab⟩⟩
      simp only [D, Matrix.of_apply, hab, ↓reduceDIte, hlift, Pi.smul_apply, smul_eq_mul]
    rw [hcoeff_eq, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hA0_unit_k, map_one, one_mul, hc]

/-- Cardinality of `PairLE n` is `C(n + 1, 2)`. -/
lemma card_PairLE (n : ℕ) : Fintype.card (PairLE n) = Nat.choose (n + 1) 2 := by
  have heq : PairLE n ≃ Fin n ⊕ Edge n :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
        if h : a = b then Sum.inl a else Sum.inr ⟨(a, b), lt_of_le_of_ne hab h⟩
      invFun := fun
        | Sum.inl a => ⟨(a, a), le_refl _⟩
        | Sum.inr ⟨⟨a, b⟩, hab⟩ => ⟨(a, b), le_of_lt hab⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun
        | Sum.inl a => by simp
        | Sum.inr ⟨⟨a, b⟩, hab⟩ => by simp [ne_of_lt hab] }
  rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin, card_Edge n,
      Nat.choose_succ_succ, Nat.choose_one_right]

/-- **Proposition 1, Part (2) (Exact Image Dimension of `ℒ_eff`)**:
For every field `k` of characteristic 2 and every `n ≥ 2`:
`dim_k Im(ℒ_eff) = C(n, 2) * C(n + 1, 2) - (n^3 + 8 - 7*n) / 2 = (n^4 + 14*n - (2*n^3 + n^2 + 16)) / 4`. -/
theorem prop_1_image_finrank (k : Type*) [Field k] [CharP k 2] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank k (LinearMap.range (linMapEff k n)) =
      Nat.choose n 2 * Nat.choose (n + 1) 2 - (n ^ 3 + 8 - 7 * n) / 2 ∧
    4 * Module.finrank k (LinearMap.range (linMapEff k n)) + 2 * n ^ 3 + n ^ 2 + 16 =
      n ^ 4 + 14 * n ∧
    Module.finrank k (LinearMap.range (linMapEff k n)) =
      (n ^ 4 + 14 * n - (2 * n ^ 3 + n ^ 2 + 16)) / 4 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (linMapEff k n)
  rw [Module.finrank_pi, Fintype.card_prod, card_Edge n, card_PairLE n,
      prop_4_kernel_finrank k n hn] at hrk
  have h1 : Module.finrank k (LinearMap.range (linMapEff k n)) =
      Nat.choose n 2 * Nat.choose (n + 1) 2 - (n ^ 3 + 8 - 7 * n) / 2 := by omega
  have hch1 : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hch2 : 2 * Nat.choose (n + 1) 2 = (n + 1) * n := by
    rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
    have hev : 2 ∣ (n + 1) * n := by
      simpa [Nat.add_sub_cancel] using (Nat.even_mul_pred_self (n + 1)).two_dvd
    exact Nat.mul_div_cancel' hev
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hge2 : n ^ 2 ≤ n ^ 4 := by nlinarith
  have hge1 : 7 * n ≤ n ^ 3 + 8 := by nlinarith
  have hprod : 4 * (Nat.choose n 2 * Nat.choose (n + 1) 2) = n ^ 4 - n ^ 2 := by
    have hmul : 4 * (Nat.choose n 2 * Nat.choose (n + 1) 2) =
        (2 * Nat.choose n 2) * (2 * Nat.choose (n + 1) 2) := by ring
    rw [hmul, hch1, hch2]
    zify [show 1 ≤ n by omega, hge2]
    ring
  have hker2 : 2 * ((n ^ 3 + 8 - 7 * n) / 2) = n ^ 3 + 8 - 7 * n := by
    have harith := prop_4_kernel_decomp_arith n hn
    omega
  have h4eq : 4 * Module.finrank k (LinearMap.range (linMapEff k n)) + 2 * n ^ 3 + n ^ 2 + 16 =
      n ^ 4 + 14 * n := by
    have h4rk : 4 * Module.finrank k (LinearMap.range (linMapEff k n)) +
        4 * ((n ^ 3 + 8 - 7 * n) / 2) = 4 * (Nat.choose n 2 * Nat.choose (n + 1) 2) := by omega
    rw [hprod] at h4rk
    omega
  exact ⟨h1, h4eq, by omega⟩

end PermSlices.Mod4Linearization
