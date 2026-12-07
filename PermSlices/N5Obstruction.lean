import PermSlices.Mod4Linearization

/-!
# `PermSlices.N5Obstruction`: Certified Mod-4 Global Non-Existence at `n = 5`

Standalone certificate file importing `PermSlices.Mod4Linearization` (pure core Lean 4 + Mathlib,
zero `macro`/`syntax`/`notation`/`elab`, zero `sorry`, zero `native_decide`).

## Main Results
For the explicit unimodular base point `A0_5_Z4 ∈ SL_5(ZMod 4)` (0 on `(0,0),(1,1),(2,2),(3,3)`,
1 elsewhere, `det = 1`) and its mod-2 reduction `A0_5_F2 ∈ GL_5(ZMod 2)`:
1. **`deltaN_conj_perm`** and **`mem_range_linMapEff_borel_inv`**:
   General-`n` permutation conjugation invariance and Borel right-multiplication invariance
   of `deltaN A0 P Pinv ∈ LinearMap.range (linMapEff k n)`.
2. **`witnesses20_annihilate_range`**:
   All 20 explicit sparse degree-≤3 coker functionals (`10` single-monomial degree-3 support
   obstructions and `10` sparse 2-to-3-monomial linear/cross-degree coker functionals of degree 2–3)
   vanish identically on `LinearMap.range (linMapEff (ZMod 2) 5)`.
3. **`prop_2A_delta5_not_mem_range`**:
   For EVERY invertible `P, Pinv : Matrix (Fin 5) (Fin 5) (ZMod 2)` with `P * Pinv = 1`
   (all `|GL_5(F_2)| = 9,999,360` matrices, reduced via Borel invariance to `9,765` flags and via
   `S_4`-symmetry of `A0_5_F2` to `693` certified orbit representatives),
   `deltaN A0_5_F2 P Pinv ∉ LinearMap.range (linMapEff (ZMod 2) 5)`.
4. **`prop_2A_no_mod4_slice`**:
   No `ZMod 4` first-order `perm_5`-flat slice exists at `A0_5_Z4` for any `P ∈ GL_5(ZMod 4)`.
-/

namespace PermSlices.N5Obstruction

open Matrix Finset PermSlices.Core PermSlices.Mod4Linearization

/-! ## Section 1: General-`n` Permutation & Borel Invariance -/

/-- Permutation matrix `(permMat k σ) i j = if σ i = j then 1 else 0`. -/
def permMat (k : Type*) [CommRing k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if σ i = j then 1 else 0

lemma permMat_mul_inv (k : Type*) [CommRing k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat k σ * permMat k σ⁻¹ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : i = j
    · subst h; simp
    · simp [h]
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_conj_apply {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (permMat R σ * M * permMat R σ⁻¹) i j = M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hne : σ⁻¹ x ≠ j := fun h => hx (by simp [← h])
    simp only [hne, ite_false, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `oddperm` is invariant under simultaneous row/column conjugation `M ↦ Π(σ) M Π(σ⁻¹)`. -/
lemma oddperm_conj_perm {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) R) :
    oddperm (permMat R σ * M * permMat R σ⁻¹) = oddperm M := by
  rw [oddperm, oddperm]
  refine Finset.sum_bij (fun τ _ => σ * τ * σ⁻¹) ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, hτ]
  · intro τ1 _ τ2 _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro τ hτ
    refine ⟨σ⁻¹ * τ * σ, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul, hτ]
  · intro τ _
    simp_rw [permMat_conj_apply]
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [Equiv.Perm.mul_apply]

/-- **`S_n`-conjugation invariance of `deltaN`**:
if `Π(σ) * A0 * Π(σ⁻¹) = A0`, then `deltaN A0 (Π(σ) * P) (Pinv * Π(σ⁻¹)) = deltaN A0 P Pinv`. -/
theorem deltaN_conj_perm {k : Type*} [CommRing k] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A0 P Pinv : Matrix (Fin n) (Fin n) k)
    (hA0 : permMat k σ * A0 * permMat k σ⁻¹ = A0) :
    deltaN A0 (permMat k σ * P) (Pinv * permMat k σ⁻¹) = deltaN A0 P Pinv := by
  let Ck : k →+* MvPolynomial (Fin n × Fin n) k := MvPolynomial.C
  have hmap_perm : ∀ τ : Equiv.Perm (Fin n),
      (permMat k τ).map Ck = permMat (MvPolynomial (Fin n × Fin n) k) τ := by
    intro τ; ext i j; simp only [Matrix.map_apply, permMat, Matrix.of_apply]; split_ifs <;> simp
  have hP1 : A0 * (permMat k σ * P) = permMat k σ * (A0 * P) := by
    calc A0 * (permMat k σ * P) = (permMat k σ * A0 * permMat k σ⁻¹) * (permMat k σ * P) := by rw [hA0]
      _ = permMat k σ * A0 * (permMat k σ⁻¹ * permMat k σ) * P := by simp only [Matrix.mul_assoc]
      _ = permMat k σ * A0 * 1 * P := by
            have hinv : permMat k σ⁻¹ * permMat k σ = 1 := by simpa using permMat_mul_inv k σ⁻¹
            rw [hinv]
      _ = permMat k σ * (A0 * P) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hM : A0.map Ck + (A0 * (permMat k σ * P)).map Ck * strictUpperU k n * (Pinv * permMat k σ⁻¹).map Ck =
      permMat (MvPolynomial (Fin n × Fin n) k) σ *
        (A0.map Ck + (A0 * P).map Ck * strictUpperU k n * Pinv.map Ck) *
      permMat (MvPolynomial (Fin n × Fin n) k) σ⁻¹ := by
    have hA0C : permMat (MvPolynomial (Fin n × Fin n) k) σ * A0.map Ck *
        permMat (MvPolynomial (Fin n × Fin n) k) σ⁻¹ = A0.map Ck := by
      rw [← hmap_perm σ, ← hmap_perm σ⁻¹, ← Matrix.map_mul (f := Ck), ← Matrix.map_mul (f := Ck), hA0]
    simp only [Matrix.mul_add, Matrix.add_mul, hA0C, hP1, Matrix.map_mul (f := Ck), hmap_perm, Matrix.mul_assoc]
  rw [deltaN, deltaN]
  change oddperm (A0.map Ck + (A0 * (permMat k σ * P)).map Ck * strictUpperU k n * (Pinv * permMat k σ⁻¹).map Ck) - _ = _
  rw [hM, oddperm_conj_perm]

/-- **General-`n` Borel Invariance Theorem**:
Over any field `k` of characteristic 2, right-multiplying `P` by any invertible upper-triangular
matrix `B` (`B * Binv = 1`, both upper-triangular) preserves `deltaN A0 P Pinv ∈ LinearMap.range (linMapEff k n)`. -/
theorem mem_range_linMapEff_borel_inv {k : Type*} [Field k] [CharP k 2] {n : ℕ}
    (A0 P Pinv B Binv : Matrix (Fin n) (Fin n) k)
    (hBB : B * Binv = 1) (hBB' : Binv * B = 1)
    (hB_up : ∀ i j : Fin n, j < i → B i j = 0)
    (hBi_up : ∀ i j : Fin n, j < i → Binv i j = 0) :
    deltaN A0 (P * B) (Binv * Pinv) ∈ LinearMap.range (linMapEff k n) ↔
      deltaN A0 P Pinv ∈ LinearMap.range (linMapEff k n) := by
  -- Prove the forward direction for any upper-triangular `(B, Binv)` and apply symmetrically
  suffices hdir : ∀ (P1 P1inv B1 B1inv : Matrix (Fin n) (Fin n) k),
      B1 * B1inv = 1 → B1inv * B1 = 1 →
      (∀ i j : Fin n, j < i → B1 i j = 0) →
      (∀ i j : Fin n, j < i → B1inv i j = 0) →
      deltaN A0 P1 P1inv ∈ LinearMap.range (linMapEff k n) →
      deltaN A0 (P1 * B1) (B1inv * P1inv) ∈ LinearMap.range (linMapEff k n) by
    constructor
    · intro h
      have h2 := hdir (P * B) (Binv * Pinv) Binv B hBB' hBB hBi_up hB_up h
      have hPB : P * B * Binv = P := by rw [Matrix.mul_assoc, hBB, Matrix.mul_one]
      have hBP : B * (Binv * Pinv) = Pinv := by rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
      rwa [hPB, hBP] at h2
    · exact hdir P Pinv B Binv hBB hBB' hB_up hBi_up
  intro P1 P1inv B1 B1inv hB1 hB1' hB1_up hB1i_up hmem
  let Ck : k →+* MvPolynomial (Fin n × Fin n) k := MvPolynomial.C
  let B1C := B1.map Ck
  let B1iC := B1inv.map Ck
  have hB1C : B1C * B1iC = 1 := by
    rw [← Matrix.map_mul (f := Ck), hB1, Matrix.map_one Ck (map_zero _) (map_one _)]
  have hB1iC : B1iC * B1C = 1 := by
    rw [← Matrix.map_mul (f := Ck), hB1', Matrix.map_one Ck (map_zero _) (map_one _)]
  -- Algebra endomorphism `φ` sending `U` to `B1 * U * B1⁻¹`
  let φ : MvPolynomial (Fin n × Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin n) k :=
    MvPolynomial.aeval fun p : Fin n × Fin n =>
      if p.1 < p.2 then (B1C * strictUpperU k n * B1iC) p.1 p.2 else MvPolynomial.X p
  have hφ_strict : ∀ i j : Fin n, ¬(i < j) → (B1C * strictUpperU k n * B1iC) i j = 0 := by
    intro i j hnot
    simp only [Matrix.mul_apply, B1C, B1iC, Matrix.map_apply, strictUpperU, Matrix.of_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hbj : j < b
    · rw [hB1i_up b j hbj, map_zero, mul_zero]
    · have hjb : b ≤ j := not_lt.mp hbj
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
      by_cases hab : a < b
      · have hai : a < i := lt_of_lt_of_le (lt_of_lt_of_le hab hjb) (not_lt.mp hnot)
        rw [hB1_up i a hai, map_zero, zero_mul]
      · simp [hab]
  have hφU : (strictUpperU k n).map φ.toRingHom = B1C * strictUpperU k n * B1iC := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, strictUpperU, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, φ]
    by_cases hij : i < j
    · simp [hij]
    · simp only [hij, ite_false]; exact (hφ_strict i j hij).symm
  have hφ_C : ∀ (M : Matrix (Fin n) (Fin n) k), (M.map Ck).map φ.toRingHom = M.map Ck := by
    intro M; apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ck, φ, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  -- `φ (deltaN A0 P1 P1inv) = deltaN A0 (P1 * B1) (B1inv * P1inv)`
  have hφ_delta : φ (deltaN A0 P1 P1inv) = deltaN A0 (P1 * B1) (B1inv * P1inv) := by
    simp only [deltaN, map_sub]
    have h1 : φ (oddperm (A0.map Ck + (A0 * P1).map Ck * strictUpperU k n * P1inv.map Ck)) =
        oddperm ((A0.map Ck + (A0 * P1).map Ck * strictUpperU k n * P1inv.map Ck).map φ.toRingHom) :=
      map_oddperm φ.toRingHom _
    have h2 : φ (Ck (oddperm A0)) = Ck (oddperm A0) := by
      simp [Ck, φ, MvPolynomial.algebraMap_eq]
    rw [h1, h2]
    congr 2
    have hadd : (A0.map Ck + (A0 * P1).map Ck * strictUpperU k n * P1inv.map Ck).map φ.toRingHom =
        (A0.map Ck).map φ.toRingHom +
        ((A0 * P1).map Ck).map φ.toRingHom * (strictUpperU k n).map φ.toRingHom * (P1inv.map Ck).map φ.toRingHom := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul]
    rw [hadd, hφ_C, hφ_C, hφ_C, hφU]
    simp only [B1C, B1iC, Ck, Matrix.map_mul (f := Ck), Matrix.mul_assoc]
  -- `φ` maps `pathMat k n` to `B1C * pathMat k n * B1iC`
  have hφ_pow : ∀ r : ℕ, ((strictUpperU k n) ^ r).map φ.toRingHom = B1C * (strictUpperU k n ^ r) * B1iC := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, hB1C]
      apply Matrix.ext; intro i j
      simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ r ih =>
      rw [pow_succ, Matrix.map_mul (f := φ.toRingHom), ih, hφU]
      calc B1C * strictUpperU k n ^ r * B1iC * (B1C * strictUpperU k n * B1iC)
          = B1C * strictUpperU k n ^ r * (B1iC * B1C) * strictUpperU k n * B1iC := by simp only [Matrix.mul_assoc]
        _ = B1C * (strictUpperU k n ^ r * strictUpperU k n) * B1iC := by rw [hB1iC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hφ_path : (pathMat k n).map φ.toRingHom = B1C * pathMat k n * B1iC := by
    have hsum : (∑ r ∈ Finset.range n, (strictUpperU k n) ^ r).map φ.toRingHom =
        ∑ r ∈ Finset.range n, ((strictUpperU k n) ^ r).map φ.toRingHom := by
      apply Matrix.ext; intro i j; simp [Matrix.sum_apply, map_sum]
    rw [pathMat, hsum]
    simp_rw [hφ_pow]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  -- Given `c` with `linMapEff k n c = deltaN A0 P1 P1inv`, construct `D'` so `linOpL k n Y' = φ (linMapEff k n c)`
  rcases hmem with ⟨c, hc⟩
  let D : Edge n → Matrix (Fin n) (Fin n) k := fun e =>
    Matrix.of fun b a => if h : a ≤ b then c (e, ⟨(a, b), h⟩) else 0
  let Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
    ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) k) • (D e).map Ck
  have hY_eq : linOpL k n Y = linMapEff k n c := by
    rw [linOpL_eq_linMapEff]
    congr 1; ext ⟨e, ⟨⟨a, b⟩, hab⟩⟩; simp [D, hab]
  -- `φ(X e) = ∑ f : Edge n, C (coeff_f) * X f`
  have hφ_X : ∀ e : Edge n, φ (MvPolynomial.X e.1) =
      ∑ f : Edge n, Ck (B1 e.1.1 f.1.1 * B1inv f.1.2 e.1.2) * MvPolynomial.X f.1 := by
    intro e
    simp only [φ, MvPolynomial.aeval_X, e.2, ↓reduceIte, Matrix.mul_apply, B1C, B1iC,
      Matrix.map_apply, strictUpperU, Matrix.of_apply, Ck, map_mul]
    have h1 : ∑ x : Fin n, (∑ y : Fin n, MvPolynomial.C (B1 e.1.1 y) *
          if y < x then MvPolynomial.X (y, x) else 0) * MvPolynomial.C (B1inv x e.1.2) =
        ∑ p : Fin n × Fin n, if p.1 < p.2 then
          MvPolynomial.C (B1 e.1.1 p.1) * MvPolynomial.C (B1inv p.2 e.1.2) * MvPolynomial.X p else 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [h1]
    symm
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (fun p => by simp)
        (fun p => MvPolynomial.C (B1 e.1.1 p.1) * MvPolynomial.C (B1inv p.2 e.1.2) * MvPolynomial.X p)]
    rw [Finset.sum_filter]
  -- Define `D' f := ∑ e : Edge n, (B1 e.1.1 f.1.1 * B1inv f.1.2 e.1.2) • (B1inv * D e * B1)`
  let D' : Edge n → Matrix (Fin n) (Fin n) k := fun f =>
    ∑ e : Edge n, (B1 e.1.1 f.1.1 * B1inv f.1.2 e.1.2) • (B1inv * D e * B1)
  have hY'_eq : B1iC * Y.map φ.toRingHom * B1C =
      ∑ f : Edge n, (MvPolynomial.X f.1 : MvPolynomial (Fin n × Fin n) k) • (D' f).map Ck := by
    apply Matrix.ext; intro i j
    have hφ_C1 : ∀ a : k, φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by
      simp [φ, MvPolynomial.algebraMap_eq]
    simp only [Y, D', Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ_X, hφ_C1,
      B1C, B1iC, Ck]
    simp only [Finset.sum_mul, Finset.mul_sum]
    trans (∑ y : Fin n, ∑ f : Edge n, ∑ e : Edge n, ∑ x : Fin n,
      MvPolynomial.X f.1 *
        (MvPolynomial.C (B1 e.1.1 f.1.1) * MvPolynomial.C (B1inv f.1.2 e.1.2) *
          (MvPolynomial.C (B1inv i x) * MvPolynomial.C (D e x y) * MvPolynomial.C (B1 y j))))
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      trans (∑ e : Edge n, ∑ f : Edge n, ∑ x : Fin n,
        MvPolynomial.X f.1 *
          (MvPolynomial.C (B1 e.1.1 f.1.1) * MvPolynomial.C (B1inv f.1.2 e.1.2) *
            (MvPolynomial.C (B1inv i x) * MvPolynomial.C (D e x y) * MvPolynomial.C (B1 y j))))
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun x _ => ?_
        ring
      · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
  refine ⟨fun x => D' x.1 x.2.1.2 x.2.1.1, ?_⟩
  rw [← linOpL_eq_linMapEff k D', ← hY'_eq, ← hφ_delta, ← hc, ← hY_eq]
  simp only [linOpL]
  have htr_map : φ (pathMat k n * Y).trace = ((pathMat k n).map φ.toRingHom * Y.map φ.toRingHom).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [htr_map, hφ_path]
  calc (pathMat k n * (B1iC * Y.map φ.toRingHom * B1C)).trace
      = (B1C * (pathMat k n * (B1iC * Y.map φ.toRingHom))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = (B1C * pathMat k n * B1iC * Y.map φ.toRingHom).trace := by
          simp only [Matrix.mul_assoc]

/-! ## Section 2: Base Point `A0_5` and Its `S_4`-Symmetry -/

/-- Explicit unimodular base point `A_0^{(5)} ∈ SL_5(ZMod 4)` (0 on `(0,0),(1,1),(2,2),(3,3)`, 1 elsewhere). -/
def A0_5_Z4 : Matrix (Fin 5) (Fin 5) (ZMod 4) :=
  Matrix.of fun i j => if i = j ∧ i.val < 4 then 0 else 1

/-- Mod-2 reduction `Ā_0^{(5)} ∈ GL_5(ZMod 2)`. -/
def A0_5_F2 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j => if i = j ∧ i.val < 4 then 0 else 1

lemma A0_5_Z4_map_eq : A0_5_Z4.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = A0_5_F2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit inverse of `A0_5_Z4` over `ZMod 4`. -/
def A0_5_Z4_inv : Matrix (Fin 5) (Fin 5) (ZMod 4) :=
  Matrix.of fun i j =>
    if i.val < 4 then (if i = j then 3 else if j = 4 then 1 else 0)
    else (if j = 4 then 1 else 1)

lemma A0_5_Z4_mul_inv : A0_5_Z4 * A0_5_Z4_inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma A0_5_Z4_det_isUnit : IsUnit A0_5_Z4.det :=
  isUnit_iff_exists_inv.mpr ⟨A0_5_Z4_inv.det, by rw [← Matrix.det_mul, A0_5_Z4_mul_inv, Matrix.det_one]⟩

/-- `A0_5_F2` is invariant under conjugation by every `σ ∈ S_5` fixing index `4`. -/
lemma A0_5_F2_s4_inv (σ : Equiv.Perm (Fin 5)) (h4 : σ 4 = 4) :
    permMat (ZMod 2) σ * A0_5_F2 * permMat (ZMod 2) σ⁻¹ = A0_5_F2 := by
  ext i j
  rw [permMat_conj_apply]
  simp only [A0_5_F2, Matrix.of_apply]
  have hiff : (σ i = σ j ∧ (σ i).val < 4) ↔ (i = j ∧ i.val < 4) := by
    constructor
    · rintro ⟨hij, hlt⟩
      have heq : i = j := σ.injective hij
      have hne4 : i ≠ 4 := fun h => by subst h; rw [h4] at hlt; omega
      exact ⟨heq, by omega⟩
    · rintro ⟨rfl, hlt⟩
      have hne4 : σ i ≠ 4 := fun h => by
        have : i = 4 := σ.injective (h.trans h4.symm)
        omega
      exact ⟨rfl, by omega⟩
  simp only [hiff]

/-! ## Section 3: The 20 Degree-≤3 Coker Witnesses & Proof That They Annihilate `Im(ℒ_eff)` -/

/-- The 10 edges of `Edge 5`, indexed by `Fin 10`. -/
def edge5Val : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4)
  | 9 => (3, 4)


lemma edge5Val_inj : Function.Injective edge5Val := by
  intro e1 e2 h; fin_cases e1 <;> fin_cases e2 <;> simp_all [edge5Val]


/-- The 4 monomial shapes occurring across all 20 coker witnesses (all degree 2 or 3). -/
inductive Mon5Shape where
  | d2_sq (e0 : Fin 10)
  | d2_11 (e0 e1 : Fin 10)
  | d3_12 (e0 e1 : Fin 10)
  | d3_111 (e0 e1 e2 : Fin 10)
  deriving DecidableEq

/-- Exact `MvPolynomial` exponent `Finsupp` of a `Mon5Shape`. -/
noncomputable def toFinsupp5 : Mon5Shape → ((Fin 5 × Fin 5) →₀ ℕ)
  | .d2_sq e0 => Finsupp.single (edge5Val e0) 2
  | .d2_11 e0 e1 => Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 1
  | .d3_12 e0 e1 => Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 2
  | .d3_111 e0 e1 e2 =>
      Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 1 + Finsupp.single (edge5Val e2) 1

/-- Exponent count of edge `e : Fin 10` in a `Mon5Shape` (computable!). -/
def mon5Count (m : Mon5Shape) (e : Fin 10) : ℕ :=
  match m with
  | .d2_sq e0 => if e0 = e then 2 else 0
  | .d2_11 e0 e1 => (if e0 = e then 1 else 0) + (if e1 = e then 1 else 0)
  | .d3_12 e0 e1 => (if e0 = e then 1 else 0) + (if e1 = e then 2 else 0)
  | .d3_111 e0 e1 e2 => (if e0 = e then 1 else 0) + (if e1 = e then 1 else 0) + (if e2 = e then 1 else 0)

lemma toFinsupp5_apply_edge (m : Mon5Shape) (e : Fin 10) :
    toFinsupp5 m (edge5Val e) = mon5Count m e := by
  cases m <;> simp [toFinsupp5, mon5Count, Finsupp.single_apply, edge5Val_inj.eq_iff]

/-- Linear functional `ℓ_w(f) = ∑_{m ∈ w} f.coeff (toFinsupp5 m)` over `ZMod 2`. -/
noncomputable def evalWitnessPoly (w : List Mon5Shape) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) : ZMod 2 :=
  (w.map fun m => f.coeff (toFinsupp5 m)).sum

lemma evalWitnessPoly_add (w : List Mon5Shape) (f g : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) :
    evalWitnessPoly w (f + g) = evalWitnessPoly w f + evalWitnessPoly w g := by
  induction w with
  | nil => simp [evalWitnessPoly]
  | cons m ws ih =>
    simp only [evalWitnessPoly, List.map_cons, List.sum_cons] at ih ⊢
    have hadd : (f + g).coeff (toFinsupp5 m) = f.coeff (toFinsupp5 m) + g.coeff (toFinsupp5 m) := by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [hadd, ih]; ring

lemma evalWitnessPoly_C_mul (w : List Mon5Shape) (c : ZMod 2) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) :
    evalWitnessPoly w (MvPolynomial.C c * f) = c * evalWitnessPoly w f := by
  induction w with
  | nil => simp [evalWitnessPoly]
  | cons m ws ih =>
    simp only [evalWitnessPoly, List.map_cons, List.sum_cons] at ih ⊢
    rw [MvPolynomial.coeff_C_mul, ih]; ring

lemma evalWitnessPoly_sum {ι : Type*} (w : List Mon5Shape) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) :
    evalWitnessPoly w (∑ i ∈ s, f i) = ∑ i ∈ s, evalWitnessPoly w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction w with
    | nil => rfl
    | cons m ws ih =>
      simp only [evalWitnessPoly, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply, zero_add] at ih ⊢
      exact ih
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalWitnessPoly_add, ih]

/-- The 20 sparse degree-≤3 coker witnesses covering all 693 `S_4`-orbits of flags in `GL_5(F_2)/B_5(F_2)`.
Every witness uses only degree-2 and degree-3 shapes (`d2_sq`, `d2_11`, `d3_12`, `d3_111`). -/
def witnesses20 (wi : Fin 20) : List Mon5Shape :=
  match wi.val with
  | 0  => [.d3_12 0 9]
  | 1  => [.d3_12 4 9]
  | 2  => [.d2_sq 8, .d3_111 7 8 9]
  | 3  => [.d3_12 1 5]
  | 4  => [.d3_12 0 7]
  | 5  => [.d3_12 8 2]
  | 6  => [.d3_12 7 6]
  | 7  => [.d2_sq 2, .d3_111 0 2 5]
  | 8  => [.d3_12 3 4]
  | 9  => [.d3_12 6 7]
  | 10 => [.d2_sq 3, .d3_111 0 3 6]
  | 11 => [.d2_sq 1, .d3_111 0 1 4]
  | 12 => [.d2_sq 5, .d3_111 4 5 7]
  | 13 => [.d3_12 5 0, .d3_111 0 1 7]
  | 14 => [.d3_12 6 1]
  | 15 => [.d2_sq 6, .d3_111 4 6 8]
  | 16 => [.d3_12 8 4, .d3_111 4 5 9]
  | 17 => [.d2_11 2 6, .d3_111 0 5 6, .d3_111 2 5 9]
  | 18 => [.d3_12 6 0, .d3_111 0 2 9]
  | 19 => [.d3_12 1 7, .d3_111 0 5 7]
  | _  => []

/-- Explicit list of strictly increasing paths from `a` to `b` in `Fin 5` (each path as a list of `Fin 10` edge indices). -/
def paths5 : Fin 5 → Fin 5 → List (List (Fin 10))
  | 0, 0 => [[]]
  | 0, 1 => [[0]]
  | 0, 2 => [[1], [0, 4]]
  | 0, 3 => [[2], [0, 5], [1, 7], [0, 4, 7]]
  | 0, 4 => [[3], [0, 6], [1, 8], [2, 9], [0, 4, 8], [0, 5, 9], [1, 7, 9], [0, 4, 7, 9]]
  | 1, 1 => [[]]
  | 1, 2 => [[4]]
  | 1, 3 => [[5], [4, 7]]
  | 1, 4 => [[6], [4, 8], [5, 9], [4, 7, 9]]
  | 2, 2 => [[]]
  | 2, 3 => [[7]]
  | 2, 4 => [[8], [7, 9]]
  | 3, 3 => [[]]
  | 3, 4 => [[9]]
  | 4, 4 => [[]]
  | _, _ => []

noncomputable def pathListPoly (ps : List (List (Fin 10))) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2) :=
  (ps.map fun p => (p.map fun e => MvPolynomial.X (edge5Val e)).prod).sum

lemma pathMat_5_eq_pathListPoly (a b : Fin 5) :
    pathMat (ZMod 2) 5 a b = pathListPoly (paths5 a b) := by
  have hrec : ∀ (a b : Fin 5), pathMat (ZMod 2) 5 a b =
      (if a = b then 1 else 0) +
        ∑ c : Fin 5, (if a < c then MvPolynomial.X (a, c) else 0) * pathMat (ZMod 2) 5 c b := by
    intro a b
    have hmul := congrFun (congrFun (one_add_strictUpperU_mul_pathMat (ZMod 2) 5) a) b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, strictUpperU, Matrix.of_apply,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hmul
    exact CharTwo.add_eq_zero.mp (by
      have h1 : pathMat (ZMod 2) 5 a b +
          ∑ x : Fin 5, (if a < x then MvPolynomial.X (a, x) else 0) * pathMat (ZMod 2) 5 x b +
          (if a = b then 1 else 0) = 0 := by
        simp only [ite_mul, zero_mul]
        rw [hmul, CharTwo.add_self_eq_zero]
      calc pathMat (ZMod 2) 5 a b +
            ((if a = b then 1 else 0) +
              ∑ x : Fin 5, (if a < x then MvPolynomial.X (a, x) else 0) * pathMat (ZMod 2) 5 x b)
          = pathMat (ZMod 2) 5 a b +
              ∑ x : Fin 5, (if a < x then MvPolynomial.X (a, x) else 0) * pathMat (ZMod 2) 5 x b +
              (if a = b then 1 else 0) := by ring
        _ = 0 := h1)
  -- Prove by descending induction on `a.val` (only 5 cases: 4, 3, 2, 1, 0!)
  have h4 : ∀ b : Fin 5, pathMat (ZMod 2) 5 4 b = pathListPoly (paths5 4 b) := by
    intro b; rw [hrec 4 b]
    fin_cases b <;> simp [Fin.sum_univ_five, paths5, pathListPoly, edge5Val]
  have h3 : ∀ b : Fin 5, pathMat (ZMod 2) 5 3 b = pathListPoly (paths5 3 b) := by
    intro b; rw [hrec 3 b]
    fin_cases b <;> simp [Fin.sum_univ_five, h4, paths5, pathListPoly, edge5Val]
  have h2 : ∀ b : Fin 5, pathMat (ZMod 2) 5 2 b = pathListPoly (paths5 2 b) := by
    intro b; rw [hrec 2 b]
    fin_cases b <;> simp [Fin.sum_univ_five, h3, h4, paths5, pathListPoly, edge5Val, add_comm]
  have h1 : ∀ b : Fin 5, pathMat (ZMod 2) 5 1 b = pathListPoly (paths5 1 b) := by
    intro b; rw [hrec 1 b]
    fin_cases b <;> simp [Fin.sum_univ_five, h2, h3, h4, paths5, pathListPoly, edge5Val] <;> ring
  have h0 : ∀ b : Fin 5, pathMat (ZMod 2) 5 0 b = pathListPoly (paths5 0 b) := by
    intro b; rw [hrec 0 b]
    fin_cases b <;> simp [Fin.sum_univ_five, h1, h2, h3, h4, paths5, pathListPoly, edge5Val] <;> ring
  fin_cases a
  · exact h0 b
  · exact h1 b
  · exact h2 b
  · exact h3 b
  · exact h4 b

/-- Check whether a list of edges `es : List (Fin 10)` has the exact same edge multiplicities as `m : Mon5Shape`. -/
def edgesMatchMon (es : List (Fin 10)) (m : Mon5Shape) : Bool :=
  (List.finRange 10).all fun e => es.count e == mon5Count m e

lemma prod_X_eq_monomial (es : List (Fin 10)) :
    (es.map fun e => (MvPolynomial.X (edge5Val e) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))).prod =
      MvPolynomial.monomial (es.map (fun e => Finsupp.single (edge5Val e) 1)).sum 1 := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

lemma prod_X_coeff_mon5 (es : List (Fin 10)) (m : Mon5Shape) :
    ((es.map fun e => (MvPolynomial.X (edge5Val e) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))).prod).coeff (toFinsupp5 m) =
      if edgesMatchMon es m then 1 else 0 := by
  rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial]
  have hsum_apply : ∀ (x : Fin 5 × Fin 5),
      (es.map (fun e => Finsupp.single (edge5Val e) 1)).sum x =
        (es.filter fun e => edge5Val e == x).length := by
    intro x
    induction es with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
        List.filter_cons]
      by_cases h : edge5Val e = x
      · simp [h, add_comm]
      · simp [h]
  have hiff : ((es.map (fun e => Finsupp.single (edge5Val e) 1)).sum = toFinsupp5 m) ↔
      edgesMatchMon es m = true := by
    simp only [edgesMatchMon, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    constructor
    · intro h e
      have he := congrArg (fun f : (Fin 5 × Fin 5) →₀ ℕ => f (edge5Val e)) h
      rw [hsum_apply, toFinsupp5_apply_edge] at he
      have hcnt : es.count e = (es.filter fun e' => edge5Val e' == edge5Val e).length := by
        rw [List.count_eq_length_filter]
        congr 1; apply List.filter_congr; intro x _
        simp [edge5Val_inj.eq_iff]
      rw [hcnt]; exact he
    · intro h
      ext x
      by_cases hx : ∃ e : Fin 10, edge5Val e = x
      · rcases hx with ⟨e, rfl⟩
        rw [hsum_apply, toFinsupp5_apply_edge, ← h e, List.count_eq_length_filter]
        congr 1; apply List.filter_congr; intro y _
        simp [edge5Val_inj.eq_iff]
      · push Not at hx
        have hL : (es.map (fun e => Finsupp.single (edge5Val e) 1)).sum x = 0 := by
          rw [hsum_apply]
          have hf : es.filter (fun e => edge5Val e == x) = [] := by
            rw [List.filter_eq_nil_iff]; intro y _; simp [hx y]
          rw [hf]; rfl
        have hR : toFinsupp5 m x = 0 := by
          cases m <;> simp [toFinsupp5, hx]
        rw [hL, hR]
  by_cases hm : edgesMatchMon es m = true
  · simp [hm, hiff.mpr hm]
  · have hne : (es.map (fun e => Finsupp.single (edge5Val e) 1)).sum ≠ toFinsupp5 m :=
      fun heq => hm (hiff.mp heq)
    simp [hm, hne]

def genWitnessZeroB (wi : Fin 20) (e : Fin 10) (a b : Fin 5) : Bool :=
  let hits := (witnesses20 wi).foldl (fun acc m =>
    (paths5 a b).foldl (fun acc2 p => xor acc2 (edgesMatchMon (e :: p) m)) acc) false
  !hits

lemma witnesses20_annihilate_gens_check :
    (List.finRange 20).all (fun wi =>
      (List.finRange 10).all (fun e =>
        (List.finRange 5).all (fun a =>
          (List.finRange 5).all (fun b => genWitnessZeroB wi e a b)))) = true := by
  decide

lemma edge5_surj (e : Edge 5) : ∃ e0 : Fin 10, edge5Val e0 = e.1 := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  have hij' : i.val < j.val := hij
  fin_cases i <;> fin_cases j <;> dsimp at hij'
  all_goals first
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
    | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | omega

/-- **All 20 Degree-≤3 Coker Witnesses Annihilate `Im(ℒ_eff)` at `n = 5`**. -/
theorem witnesses20_annihilate_range (wi : Fin 20)
    (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))
    (hf : f ∈ LinearMap.range (linMapEff (ZMod 2) 5)) :
    evalWitnessPoly (witnesses20 wi) f = 0 := by
  rcases hf with ⟨c, rfl⟩
  simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
  rw [evalWitnessPoly_sum]
  refine Finset.sum_eq_zero fun ⟨e, ⟨⟨a, b⟩, hab⟩⟩ _ => ?_
  rw [evalWitnessPoly_C_mul]
  rcases edge5_surj e with ⟨e0, he0⟩
  have hgen0 : evalWitnessPoly (witnesses20 wi) (MvPolynomial.X e.1 * pathMat (ZMod 2) 5 a b) = 0 := by
    rw [← he0, pathMat_5_eq_pathListPoly]
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp witnesses20_annihilate_gens_check wi (List.mem_finRange _))
      e0 (List.mem_finRange _)) a (List.mem_finRange _)) b (List.mem_finRange _)
    simp only [genWitnessZeroB, Bool.not_eq_true'] at hchk
    let toZ5 : Bool → ZMod 2 := fun b => if b then 1 else 0
    have hfold_eq : ∀ (ws : List Mon5Shape) (init : Bool),
        toZ5 (ws.foldl (fun acc m => (paths5 a b).foldl (fun acc2 p => xor acc2 (edgesMatchMon (e0 :: p) m)) acc) init) =
        toZ5 init +
          evalWitnessPoly ws (MvPolynomial.X (edge5Val e0) * pathListPoly (paths5 a b)) := by
      intro ws
      induction ws with
      | nil => intro init; simp [evalWitnessPoly]
      | cons m ms ih =>
        intro init
        rw [List.foldl_cons, ih]
        simp only [evalWitnessPoly, List.map_cons, List.sum_cons]
        have hinner : ∀ (ps : List (List (Fin 10))) (b0 : Bool),
            toZ5 (ps.foldl (fun acc2 p => xor acc2 (edgesMatchMon (e0 :: p) m)) b0) =
            toZ5 b0 + (MvPolynomial.X (edge5Val e0) * pathListPoly ps).coeff (toFinsupp5 m) := by
          intro ps
          induction ps with
          | nil =>
            intro b0
            simp [pathListPoly, AddMonoidAlgebra.coeff_zero]
          | cons p ps' ihp =>
            intro b0
            rw [List.foldl_cons, ihp]
            have hps : MvPolynomial.X (edge5Val e0) * pathListPoly (p :: ps') =
                ((e0 :: p).map fun e => (MvPolynomial.X (edge5Val e) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))).prod +
                MvPolynomial.X (edge5Val e0) * pathListPoly ps' := by
              simp [pathListPoly, mul_add]
            rw [hps]
            have hadd : (((e0 :: p).map fun e => (MvPolynomial.X (edge5Val e) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))).prod +
                MvPolynomial.X (edge5Val e0) * pathListPoly ps').coeff (toFinsupp5 m) =
                (((e0 :: p).map fun e => (MvPolynomial.X (edge5Val e) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))).prod).coeff (toFinsupp5 m) +
                (MvPolynomial.X (edge5Val e0) * pathListPoly ps').coeff (toFinsupp5 m) := by
              rw [AddMonoidAlgebra.coeff_add]; rfl
            rw [hadd, prod_X_coeff_mon5]
            have hxor : toZ5 (xor b0 (edgesMatchMon (e0 :: p) m)) =
                toZ5 b0 + if edgesMatchMon (e0 :: p) m then (1 : ZMod 2) else 0 := by
              cases b0 <;> cases edgesMatchMon (e0 :: p) m <;> decide
            rw [hxor]; ring
        rw [hinner (paths5 a b) init]; ring
    have h0 := hfold_eq (witnesses20 wi) false
    rw [hchk] at h0
    simpa [toZ5] using h0.symm
  rw [hgen0, mul_zero]

/-! ## Section 4: Boolean Model of `M_5(F_2)` & Symbolic 6-Shape Coefficient Bridge -/

abbrev V5 := Bool × Bool × Bool × Bool × Bool
abbrev M5 := V5 × V5 × V5 × V5 × V5

def toZ5 (b : Bool) : ZMod 2 := if b then 1 else 0
def ofZ5 (x : ZMod 2) : Bool := x == 1

lemma toZ5_xor (a b : Bool) : toZ5 (xor a b) = toZ5 a + toZ5 b := by cases a <;> cases b <;> decide
lemma toZ5_and (a b : Bool) : toZ5 (a && b) = toZ5 a * toZ5 b := by cases a <;> cases b <;> decide
lemma toZ5_ofZ5 (x : ZMod 2) : toZ5 (ofZ5 x) = x := by fin_cases x <;> rfl

def getV5 (v : V5) : Fin 5 → Bool
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2.1 | 4 => v.2.2.2.2

def getM5 (m : M5) : Fin 5 → Fin 5 → Bool
  | 0 => getV5 m.1 | 1 => getV5 m.2.1 | 2 => getV5 m.2.2.1 | 3 => getV5 m.2.2.2.1 | 4 => getV5 m.2.2.2.2

def toMat5 (m : M5) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j => toZ5 (getM5 m i j)

def ofMat5 (A : Matrix (Fin 5) (Fin 5) (ZMod 2)) : M5 :=
  ((ofZ5 (A 0 0), ofZ5 (A 0 1), ofZ5 (A 0 2), ofZ5 (A 0 3), ofZ5 (A 0 4)),
   (ofZ5 (A 1 0), ofZ5 (A 1 1), ofZ5 (A 1 2), ofZ5 (A 1 3), ofZ5 (A 1 4)),
   (ofZ5 (A 2 0), ofZ5 (A 2 1), ofZ5 (A 2 2), ofZ5 (A 2 3), ofZ5 (A 2 4)),
   (ofZ5 (A 3 0), ofZ5 (A 3 1), ofZ5 (A 3 2), ofZ5 (A 3 3), ofZ5 (A 3 4)),
   (ofZ5 (A 4 0), ofZ5 (A 4 1), ofZ5 (A 4 2), ofZ5 (A 4 3), ofZ5 (A 4 4)))


def dot5 (u v : V5) : Bool :=
  xor (xor (u.1 && v.1) (u.2.1 && v.2.1))
      (xor (xor (u.2.2.1 && v.2.2.1) (u.2.2.2.1 && v.2.2.2.1)) (u.2.2.2.2 && v.2.2.2.2))

def col5 (m : M5) (j : Fin 5) : V5 :=
  (getM5 m 0 j, getM5 m 1 j, getM5 m 2 j, getM5 m 3 j, getM5 m 4 j)


def mul5 (a b : M5) : M5 :=
  let c0 := col5 b 0; let c1 := col5 b 1; let c2 := col5 b 2; let c3 := col5 b 3; let c4 := col5 b 4
  ((dot5 a.1 c0, dot5 a.1 c1, dot5 a.1 c2, dot5 a.1 c3, dot5 a.1 c4),
   (dot5 a.2.1 c0, dot5 a.2.1 c1, dot5 a.2.1 c2, dot5 a.2.1 c3, dot5 a.2.1 c4),
   (dot5 a.2.2.1 c0, dot5 a.2.2.1 c1, dot5 a.2.2.1 c2, dot5 a.2.2.1 c3, dot5 a.2.2.1 c4),
   (dot5 a.2.2.2.1 c0, dot5 a.2.2.2.1 c1, dot5 a.2.2.2.1 c2, dot5 a.2.2.2.1 c3, dot5 a.2.2.2.1 c4),
   (dot5 a.2.2.2.2 c0, dot5 a.2.2.2.2 c1, dot5 a.2.2.2.2 c2, dot5 a.2.2.2.2 c3, dot5 a.2.2.2.2 c4))

def id5 : M5 :=
  ((true, false, false, false, false),
   (false, true, false, false, false),
   (false, false, true, false, false),
   (false, false, false, true, false),
   (false, false, false, false, true))

def A0_5_B : M5 :=
  ((false, true, true, true, true),
   (true, false, true, true, true),
   (true, true, false, true, true),
   (true, true, true, false, true),
   (true, true, true, true, true))

def a05B (i j : Fin 5) : Bool := getM5 A0_5_B i j

lemma v5_eq_of_beq {a b : V5} (h : (a == b) = true) : a = b := by
  have hpair : ∀ {α β : Type} [BEq α] [BEq β],
      (∀ x y : α, (x == y) = true → x = y) →
      (∀ x y : β, (x == y) = true → x = y) →
      ∀ p q : α × β, (p == q) = true → p = q := by
    intro _ _ _ _ ha hb ⟨a1, b1⟩ ⟨a2, b2⟩ hp
    simp only [BEq.beq, Bool.and_eq_true] at hp
    exact Prod.ext (ha _ _ hp.1) (hb _ _ hp.2)
  have hb : ∀ x y : Bool, (x == y) = true → x = y := by intro x y; cases x <;> cases y <;> decide
  exact hpair hb (hpair hb (hpair hb (hpair hb hb))) a b h

lemma m5_eq_of_beq {a b : M5} (h : (a == b) = true) : a = b := by
  have hpair : ∀ {α β : Type} [BEq α] [BEq β],
      (∀ x y : α, (x == y) = true → x = y) →
      (∀ x y : β, (x == y) = true → x = y) →
      ∀ p q : α × β, (p == q) = true → p = q := by
    intro _ _ _ _ ha hb ⟨a1, b1⟩ ⟨a2, b2⟩ hp
    simp only [BEq.beq, Bool.and_eq_true] at hp
    exact Prod.ext (ha _ _ hp.1) (hb _ _ hp.2)
  exact hpair (fun _ _ => v5_eq_of_beq)
    (hpair (fun _ _ => v5_eq_of_beq)
      (hpair (fun _ _ => v5_eq_of_beq)
        (hpair (fun _ _ => v5_eq_of_beq) (fun _ _ => v5_eq_of_beq)))) a b h

lemma toMat5_id5 : toMat5 id5 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma toMat5_A0_5_B : toMat5 A0_5_B = A0_5_F2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

lemma mul5_toMat5 (a b : M5) : toMat5 (mul5 a b) = toMat5 a * toMat5 b := by
  ext i j
  rcases a with ⟨r0, r1, r2, r3, r4⟩
  rcases b with ⟨s0, s1, s2, s3, s4⟩
  fin_cases i <;> fin_cases j <;>
    simp [toMat5, mul5, getM5, getV5, dot5, col5, Matrix.mul_apply, Fin.sum_univ_five,
      toZ5_xor, toZ5_and] <;> ring

/-- Balanced 6-round pairwise XOR (reduces any list of length ≤ 64 in depth 6). -/
def pairXor : List Bool → List Bool
  | [] => []
  | [x] => [x]
  | x :: y :: rest => xor x y :: pairXor rest

def xor64 (l : List Bool) : Bool :=
  match pairXor (pairXor (pairXor (pairXor (pairXor (pairXor l))))) with
  | b :: _ => b
  | [] => false

lemma pairXor_sum (l : List Bool) :
    ((pairXor l).map toZ5).sum = (l.map toZ5).sum := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x :: y :: rest =>
    simp only [pairXor, List.map_cons, List.sum_cons, toZ5_xor, pairXor_sum rest]
    ring

lemma pairXor_len (l : List Bool) : 2 * (pairXor l).length ≤ l.length + 1 := by
  match l with
  | [] => simp [pairXor]
  | [x] => simp [pairXor]
  | x :: y :: rest =>
    simp only [pairXor, List.length_cons]
    have := pairXor_len rest; omega

lemma toZ5_xor64 (l : List Bool) (hl : l.length ≤ 64) :
    toZ5 (xor64 l) = (l.map toZ5).sum := by
  have h1 := pairXor_len l
  have h2 := pairXor_len (pairXor l)
  have h3 := pairXor_len (pairXor (pairXor l))
  have h4 := pairXor_len (pairXor (pairXor (pairXor l)))
  have h5 := pairXor_len (pairXor (pairXor (pairXor (pairXor l))))
  have h6 := pairXor_len (pairXor (pairXor (pairXor (pairXor (pairXor l)))))
  have hlen : (pairXor (pairXor (pairXor (pairXor (pairXor (pairXor l)))))).length ≤ 1 := by omega
  have hsum : ((pairXor (pairXor (pairXor (pairXor (pairXor (pairXor l)))))).map toZ5).sum =
      (l.map toZ5).sum := by
    simp only [pairXor_sum]
  rw [← hsum]
  unfold xor64
  match h : pairXor (pairXor (pairXor (pairXor (pairXor (pairXor l))))) with
  | [] => simp [toZ5]
  | [b] => simp
  | _ :: _ :: _ => rw [h] at hlen; simp at hlen

/-- All 60 odd permutations of `Fin 5` as explicit 5-tuples `(σ 0, σ 1, σ 2, σ 3, σ 4)`. -/
def oddPerms5B : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2,4,3), (0,1,3,2,4), (0,1,4,3,2), (0,2,1,3,4), (0,2,3,4,1), (0,2,4,1,3),
   (0,3,1,4,2), (0,3,2,1,4), (0,3,4,2,1), (0,4,1,2,3), (0,4,2,3,1), (0,4,3,1,2),
   (1,0,2,3,4), (1,0,3,4,2), (1,0,4,2,3), (1,2,0,4,3), (1,2,3,0,4), (1,2,4,3,0),
   (1,3,0,2,4), (1,3,2,4,0), (1,3,4,0,2), (1,4,0,3,2), (1,4,2,0,3), (1,4,3,2,0),
   (2,0,1,4,3), (2,0,3,1,4), (2,0,4,3,1), (2,1,0,3,4), (2,1,3,4,0), (2,1,4,0,3),
   (2,3,0,4,1), (2,3,1,0,4), (2,3,4,1,0), (2,4,0,1,3), (2,4,1,3,0), (2,4,3,0,1),
   (3,0,1,2,4), (3,0,2,4,1), (3,0,4,1,2), (3,1,0,4,2), (3,1,2,0,4), (3,1,4,2,0),
   (3,2,0,1,4), (3,2,1,4,0), (3,2,4,0,1), (3,4,0,2,1), (3,4,1,0,2), (3,4,2,1,0),
   (4,0,1,3,2), (4,0,2,1,3), (4,0,3,2,1), (4,1,0,2,3), (4,1,2,3,0), (4,1,3,0,2),
   (4,2,0,3,1), (4,2,1,0,3), (4,2,3,1,0), (4,3,0,1,2), (4,3,1,2,0), (4,3,2,0,1)]

def lt5 (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 2 | 1, 3 | 1, 4 | 2, 3 | 2, 4 | 3, 4 => true
  | _, _ => false

def invParity5 (p0 p1 p2 p3 p4 : Fin 5) : Bool :=
  xor (lt5 p1 p0) (xor (lt5 p2 p0) (xor (lt5 p3 p0) (xor (lt5 p4 p0)
    (xor (lt5 p2 p1) (xor (lt5 p3 p1) (xor (lt5 p4 p1)
      (xor (lt5 p3 p2) (xor (lt5 p4 p2) (lt5 p4 p3)))))))))

def swap5 (a b x : Fin 5) : Fin 5 := if x = a then b else if x = b then a else x

lemma swap5_eq (a b x : Fin 5) : swap5 a b x = Equiv.swap a b x := by
  simp [swap5, Equiv.swap_apply_def]

def allDistinct5 (p0 p1 p2 p3 p4 : Fin 5) : Bool :=
  p0 != p1 && p0 != p2 && p0 != p3 && p0 != p4 &&
  p1 != p2 && p1 != p3 && p1 != p4 &&
  p2 != p3 && p2 != p4 && p3 != p4

def swapPairs5 : List (Fin 5 × Fin 5) :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

lemma invParity5_swap_check :
    swapPairs5.all (fun (a, b) =>
      (List.finRange 5).all (fun p0 =>
        (List.finRange 5).all (fun p1 => p1 == p0 ||
          (List.finRange 5).all (fun p2 => p2 == p0 || p2 == p1 ||
            (List.finRange 5).all (fun p3 => p3 == p0 || p3 == p1 || p3 == p2 ||
              (List.finRange 5).all (fun p4 => p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
                (invParity5 (swap5 a b p0) (swap5 a b p1) (swap5 a b p2) (swap5 a b p3) (swap5 a b p4) ==
                  !(invParity5 p0 p1 p2 p3 p4)))))))) = true := by
  decide

lemma oddPerms5B_all_valid :
    oddPerms5B.all (fun (p0, p1, p2, p3, p4) =>
      allDistinct5 p0 p1 p2 p3 p4 && invParity5 p0 p1 p2 p3 p4) = true := by
  decide

lemma oddPerms5B_mem_check :
    (List.finRange 5).all (fun p0 =>
      (List.finRange 5).all (fun p1 => p1 == p0 ||
        (List.finRange 5).all (fun p2 => p2 == p0 || p2 == p1 ||
          (List.finRange 5).all (fun p3 => p3 == p0 || p3 == p1 || p3 == p2 ||
            (List.finRange 5).all (fun p4 => p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 ||
              (oddPerms5B.contains (p0, p1, p2, p3, p4) == invParity5 p0 p1 p2 p3 p4)))))) = true := by
  decide

lemma invParity5_swap_mul (a b : Fin 5) (hab : a ≠ b) (σ : Equiv.Perm (Fin 5)) :
    invParity5 ((Equiv.swap a b * σ) 0) ((Equiv.swap a b * σ) 1) ((Equiv.swap a b * σ) 2)
      ((Equiv.swap a b * σ) 3) ((Equiv.swap a b * σ) 4) =
      !(invParity5 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)) := by
  have hlt_case : ∀ x y : Fin 5, (x, y) ∈ swapPairs5 →
      invParity5 ((Equiv.swap x y * σ) 0) ((Equiv.swap x y * σ) 1) ((Equiv.swap x y * σ) 2)
        ((Equiv.swap x y * σ) 3) ((Equiv.swap x y * σ) 4) =
        !(invParity5 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4)) := by
    intro x y hxy
    have h := List.all_eq_true.mp invParity5_swap_check (x, y) hxy
    have h0 := List.all_eq_true.mp h (σ 0) (List.mem_finRange _)
    have h1 := List.all_eq_true.mp h0 (σ 1) (List.mem_finRange _)
    have hne10 : (σ 1 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [hne10, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 (σ 2) (List.mem_finRange _)
    have hne20 : (σ 2 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have hne21 : (σ 2 == σ 1) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [hne20, hne21, Bool.false_or] at h2
    have h3 := List.all_eq_true.mp h2 (σ 3) (List.mem_finRange _)
    have hne30 : (σ 3 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have hne31 : (σ 3 == σ 1) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have hne32 : (σ 3 == σ 2) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [hne30, hne31, hne32, Bool.false_or] at h3
    have h4 := List.all_eq_true.mp h3 (σ 4) (List.mem_finRange _)
    have hne40 : (σ 4 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have hne41 : (σ 4 == σ 1) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have hne42 : (σ 4 == σ 2) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have hne43 : (σ 4 == σ 3) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [hne40, hne41, hne42, hne43, Bool.false_or, beq_iff_eq, swap5_eq] at h4
    exact h4
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · apply hlt_case a b
    fin_cases a <;> fin_cases b <;> simp_all [swapPairs5]
  · rw [Equiv.swap_comm]
    apply hlt_case b a
    fin_cases a <;> fin_cases b <;> simp_all [swapPairs5]

lemma sign_eq_neg_one_iff_invParity5 (σ : Equiv.Perm (Fin 5)) :
    Equiv.Perm.sign σ = -1 ↔ invParity5 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) = true := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => decide
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, invParity5_swap_mul x y hxy f]
    rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp [h] at ih ⊢ <;> simp [ih]

lemma oddperm_fin5 {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    oddperm M = (oddPerms5B.map fun (p0, p1, p2, p3, p4) =>
      M p0 0 * M p1 1 * M p2 2 * M p3 3 * M p4 4).sum := by
  let toTuple : Equiv.Perm (Fin 5) → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    fun σ => (σ 0, σ 1, σ 2, σ 3, σ 4)
  have hnodup : oddPerms5B.Nodup := by decide
  have hmem_iff : ∀ (p0 p1 p2 p3 p4 : Fin 5),
      (p0, p1, p2, p3, p4) ∈ oddPerms5B ↔
        allDistinct5 p0 p1 p2 p3 p4 = true ∧ invParity5 p0 p1 p2 p3 p4 = true := by
    intro p0 p1 p2 p3 p4
    constructor
    · intro hmem
      have hv := List.all_eq_true.mp oddPerms5B_all_valid (p0, p1, p2, p3, p4) hmem
      exact Bool.and_eq_true_iff.mp hv
    · rintro ⟨hdist, hpar⟩
      simp only [allDistinct5, Bool.and_eq_true, bne_iff_ne] at hdist
      rcases hdist with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
      have h0 := List.all_eq_true.mp oddPerms5B_mem_check p0 (List.mem_finRange _)
      have h1 := List.all_eq_true.mp h0 p1 (List.mem_finRange _)
      have h10 : (p1 == p0) = false := beq_false_of_ne (Ne.symm h01)
      simp only [h10, Bool.false_or] at h1
      have h2 := List.all_eq_true.mp h1 p2 (List.mem_finRange _)
      have h20 : (p2 == p0) = false := beq_false_of_ne (Ne.symm h02)
      have h21 : (p2 == p1) = false := beq_false_of_ne (Ne.symm h12)
      simp only [h20, h21, Bool.false_or] at h2
      have h3 := List.all_eq_true.mp h2 p3 (List.mem_finRange _)
      have h30 : (p3 == p0) = false := beq_false_of_ne (Ne.symm h03)
      have h31 : (p3 == p1) = false := beq_false_of_ne (Ne.symm h13)
      have h32 : (p3 == p2) = false := beq_false_of_ne (Ne.symm h23)
      simp only [h30, h31, h32, Bool.false_or] at h3
      have h4 := List.all_eq_true.mp h3 p4 (List.mem_finRange _)
      have h40 : (p4 == p0) = false := beq_false_of_ne (Ne.symm h04)
      have h41 : (p4 == p1) = false := beq_false_of_ne (Ne.symm h14)
      have h42 : (p4 == p2) = false := beq_false_of_ne (Ne.symm h24)
      have h43 : (p4 == p3) = false := beq_false_of_ne (Ne.symm h34)
      simp only [h40, h41, h42, h43, Bool.false_or, beq_iff_eq, hpar] at h4
      exact List.contains_iff_mem.mp h4
  rw [oddperm, ← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun σ _ => toTuple σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sign_eq_neg_one_iff_invParity5] at hσ
    rw [List.mem_toFinset, hmem_iff]
    refine ⟨?_, hσ⟩
    simp only [allDistinct5, Bool.and_eq_true, bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨σ.injective.ne (by decide), σ.injective.ne (by decide)⟩, σ.injective.ne (by decide)⟩,
      σ.injective.ne (by decide)⟩, σ.injective.ne (by decide)⟩, σ.injective.ne (by decide)⟩,
      σ.injective.ne (by decide)⟩, σ.injective.ne (by decide)⟩, σ.injective.ne (by decide)⟩,
      σ.injective.ne (by decide)⟩
  · intro σ1 _ σ2 _ h
    ext i
    simp only [toTuple, Prod.mk.injEq] at h
    fin_cases i
    · exact congrArg Fin.val h.1
    · exact congrArg Fin.val h.2.1
    · exact congrArg Fin.val h.2.2.1
    · exact congrArg Fin.val h.2.2.2.1
    · exact congrArg Fin.val h.2.2.2.2
  · rintro ⟨p0, p1, p2, p3, p4⟩ hp
    rw [List.mem_toFinset, hmem_iff] at hp
    rcases hp with ⟨hdist, hpar⟩
    simp only [allDistinct5, Bool.and_eq_true, bne_iff_ne] at hdist
    rcases hdist with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
    let f : Fin 5 → Fin 5 | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact absurd hij h01
      · exact absurd hij h02
      · exact absurd hij h03
      · exact absurd hij h04
      · exact absurd hij.symm h01
      · exact absurd hij h12
      · exact absurd hij h13
      · exact absurd hij h14
      · exact absurd hij.symm h02
      · exact absurd hij.symm h12
      · exact absurd hij h23
      · exact absurd hij h24
      · exact absurd hij.symm h03
      · exact absurd hij.symm h13
      · exact absurd hij.symm h23
      · exact absurd hij h34
      · exact absurd hij.symm h04
      · exact absurd hij.symm h14
      · exact absurd hij.symm h24
      · exact absurd hij.symm h34
    let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨σ, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sign_eq_neg_one_iff_invParity5]
    exact hpar
  · intro σ _
    simp only [toTuple, Fin.prod_univ_five]

/-- Linear polynomial in the 10 edges `Edge 5`. -/
noncomputable def lin5 (c : ZMod 2) (m : Fin 10 → ZMod 2) : MvPolynomial (Fin 5 × Fin 5) (ZMod 2) :=
  MvPolynomial.C c + ∑ e : Fin 10, MvPolynomial.C (m e) * MvPolynomial.X (edge5Val e)

lemma lin5_mul_coeff (c : ZMod 2) (m : Fin 10 → ZMod 2) (p : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))
    (μ : (Fin 5 × Fin 5) →₀ ℕ) :
    (lin5 c m * p).coeff μ =
      c * p.coeff μ +
      ∑ e : Fin 10, m e * (if edge5Val e ∈ μ.support then p.coeff (μ - Finsupp.single (edge5Val e) 1) else 0) := by
  have hadd : ∀ x y : MvPolynomial (Fin 5 × Fin 5) (ZMod 2), (x + y).coeff μ = x.coeff μ + y.coeff μ := by
    intro x y; rw [AddMonoidAlgebra.coeff_add]; rfl
  have hsum : ∀ (s : Finset (Fin 10)) (g : Fin 10 → MvPolynomial (Fin 5 × Fin 5) (ZMod 2)),
      (∑ e ∈ s, g e).coeff μ = ∑ e ∈ s, (g e).coeff μ := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.coeff_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [lin5, add_mul, hadd, MvPolynomial.coeff_C_mul, Finset.sum_mul, hsum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']

/-- Entry `(i, j)` of `A0_5_F2 + (A0_5_F2 * P) * U * Pinv` equals `lin5`. -/
lemma delta5_entry_eq_lin5 (p pinv : M5) (i j : Fin 5) :
    (((A0_5_F2.map MvPolynomial.C +
      (A0_5_F2 * toMat5 p).map MvPolynomial.C * strictUpperU (ZMod 2) 5 * (toMat5 pinv).map MvPolynomial.C :
        Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) (ZMod 2))))) i j =
      lin5 (toZ5 (a05B i j)) (fun e => toZ5 (getM5 (mul5 A0_5_B p) i (edge5Val e).1 && getM5 pinv (edge5Val e).2 j)) := by
  have h1 : A0_5_F2 = toMat5 A0_5_B := toMat5_A0_5_B.symm
  have h2 : A0_5_F2 * toMat5 p = toMat5 (mul5 A0_5_B p) := by rw [h1, mul5_toMat5]
  rw [h2, h1]
  generalize mul5 A0_5_B p = ap
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, strictUpperU, Matrix.of_apply,
    lin5, a05B, toMat5, toZ5_and, map_mul, Fin.sum_univ_succ, Fin.sum_univ_zero,
    edge5Val]
  norm_num; ring

/-- Validity predicate for `Mon5Shape` (pairwise distinct edge indices). -/
def Mon5Shape.valid : Mon5Shape → Bool
  | .d2_sq _ => true
  | .d2_11 e0 e1 => e0 != e1
  | .d3_12 e0 e1 => e0 != e1
  | .d3_111 e0 e1 e2 => e0 != e1 && e0 != e2 && e1 != e2

lemma witnesses20_valid :
    (List.finRange 20).all (fun wi => (witnesses20 wi).all Mon5Shape.valid) = true := by
  decide

/-! ### The 4 Fast Bool-DP Coefficient Evaluators and Their Soundness Proofs -/

def step_d2_sq (c m0 : Bool) (st : Bool × Bool × Bool) : Bool × Bool × Bool :=
  let (s0, s1, s2) := st
  (c && s0, xor (c && s1) (m0 && s0), xor (c && s2) (m0 && s1))

def step_d2_11 (c m0 m1 : Bool) (st : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  let (s00, s10, s01, s11) := st
  (c && s00, xor (c && s10) (m0 && s00), xor (c && s01) (m1 && s00),
   xor (c && s11) (xor (m0 && s01) (m1 && s10)))

def step_d3_12 (c m0 m1 : Bool) (st : Bool × Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  let (s00, s01, s02, s10, s11, s12) := st
  (c && s00, xor (c && s01) (m1 && s00), xor (c && s02) (m1 && s01),
   xor (c && s10) (m0 && s00), xor (c && s11) (xor (m0 && s01) (m1 && s10)),
   xor (c && s12) (xor (m0 && s02) (m1 && s11)))

def step_d3_111 (c m0 m1 m2 : Bool)
    (st : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool)) :
    (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool) :=
  let ((s000, s100, s010, s110), (s001, s101, s011, s111)) := st
  ((c && s000,
    xor (c && s100) (m0 && s000),
    xor (c && s010) (m1 && s000),
    xor (c && s110) (xor (m0 && s010) (m1 && s100))),
   (xor (c && s001) (m2 && s000),
    xor (c && s101) (xor (m0 && s001) (m2 && s100)),
    xor (c && s011) (xor (m1 && s001) (m2 && s010)),
    xor (c && s111) (xor (m0 && s011) (xor (m1 && s101) (m2 && s110)))))


def evalMon5PermB (ap pinv : M5) (m : Mon5Shape) (p0 p1 p2 p3 p4 : Fin 5) : Bool :=
  let em (e : Fin 10) (r c : Fin 5) : Bool :=
    getM5 ap r (edge5Val e).1 && getM5 pinv (edge5Val e).2 c
  match m with
  | .d2_sq e0 =>
    let st := (true, false, false)
    let st := step_d2_sq (a05B p0 0) (em e0 p0 0) st
    let st := step_d2_sq (a05B p1 1) (em e0 p1 1) st
    let st := step_d2_sq (a05B p2 2) (em e0 p2 2) st
    let st := step_d2_sq (a05B p3 3) (em e0 p3 3) st
    let st := step_d2_sq (a05B p4 4) (em e0 p4 4) st
    st.2.2
  | .d2_11 e0 e1 =>
    let st := (true, false, false, false)
    let st := step_d2_11 (a05B p0 0) (em e0 p0 0) (em e1 p0 0) st
    let st := step_d2_11 (a05B p1 1) (em e0 p1 1) (em e1 p1 1) st
    let st := step_d2_11 (a05B p2 2) (em e0 p2 2) (em e1 p2 2) st
    let st := step_d2_11 (a05B p3 3) (em e0 p3 3) (em e1 p3 3) st
    let st := step_d2_11 (a05B p4 4) (em e0 p4 4) (em e1 p4 4) st
    st.2.2.2
  | .d3_12 e0 e1 =>
    let st := (true, false, false, false, false, false)
    let st := step_d3_12 (a05B p0 0) (em e0 p0 0) (em e1 p0 0) st
    let st := step_d3_12 (a05B p1 1) (em e0 p1 1) (em e1 p1 1) st
    let st := step_d3_12 (a05B p2 2) (em e0 p2 2) (em e1 p2 2) st
    let st := step_d3_12 (a05B p3 3) (em e0 p3 3) (em e1 p3 3) st
    let st := step_d3_12 (a05B p4 4) (em e0 p4 4) (em e1 p4 4) st
    st.2.2.2.2.2
  | .d3_111 e0 e1 e2 =>
    let st := ((true, false, false, false), (false, false, false, false))
    let st := step_d3_111 (a05B p0 0) (em e0 p0 0) (em e1 p0 0) (em e2 p0 0) st
    let st := step_d3_111 (a05B p1 1) (em e0 p1 1) (em e1 p1 1) (em e2 p1 1) st
    let st := step_d3_111 (a05B p2 2) (em e0 p2 2) (em e1 p2 2) (em e2 p2 2) st
    let st := step_d3_111 (a05B p3 3) (em e0 p3 3) (em e1 p3 3) (em e2 p3 3) st
    let st := step_d3_111 (a05B p4 4) (em e0 p4 4) (em e1 p4 4) (em e2 p4 4) st
    st.2.2.2.2

def evalMon5B (ap pinv : M5) (m : Mon5Shape) : Bool :=
  xor64 (oddPerms5B.map fun (p0, p1, p2, p3, p4) => evalMon5PermB ap pinv m p0 p1 p2 p3 p4)

def evalWitnessB (w : List Mon5Shape) (ap pinv : M5) : Bool :=
  w.foldl (fun acc m => xor acc (evalMon5B ap pinv m)) false

-- Unified coefficient helper for `lin5 c m * f` on monomials supported on a given list of edges
lemma lin5_mul_coeff_zero (c : ZMod 2) (m : Fin 10 → ZMod 2) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) :
    (lin5 c m * f).coeff 0 = c * f.coeff 0 := by
  rw [lin5_mul_coeff]; simp

lemma lin5_mul_coeff_single (c : ZMod 2) (m : Fin 10 → ZMod 2) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))
    (e0 : Fin 10) (k : ℕ) :
    (lin5 c m * f).coeff (Finsupp.single (edge5Val e0) (k + 1)) =
      c * f.coeff (Finsupp.single (edge5Val e0) (k + 1)) +
      m e0 * f.coeff (Finsupp.single (edge5Val e0) k) := by
  rw [lin5_mul_coeff]
  congr 1
  rw [Finset.sum_eq_single e0]
  · have hmem : edge5Val e0 ∈ (Finsupp.single (edge5Val e0) (k + 1)).support := by
      rw [Finsupp.mem_support_iff]; simp
    have hsub : Finsupp.single (edge5Val e0) (k + 1) - Finsupp.single (edge5Val e0) 1 =
        Finsupp.single (edge5Val e0) k := by
      ext x; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
    simp only [hmem, ↓reduceIte, hsub]
  · intro e _ he
    have hnot : edge5Val e ∉ (Finsupp.single (edge5Val e0) (k + 1)).support := by
      rw [Finsupp.mem_support_iff]; simp [edge5Val_inj.ne he.symm]
    simp only [hnot, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ e0) h

lemma lin5_mul_coeff_pair (c : ZMod 2) (m : Fin 10 → ZMod 2) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))
    (e0 e1 : Fin 10) (hne : e0 ≠ e1) (k0 k1 : ℕ) :
    (lin5 c m * f).coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1)) =
      c * f.coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1)) +
      m e0 * f.coeff (Finsupp.single (edge5Val e0) k0 + Finsupp.single (edge5Val e1) (k1 + 1)) +
      m e1 * f.coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) k1) := by
  rw [lin5_mul_coeff, add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e1⟩)]
  have hmem0 : edge5Val e0 ∈ (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1)).support := by
    rw [Finsupp.mem_support_iff]; simp
  have hmem1 : edge5Val e1 ∈ (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1)).support := by
    rw [Finsupp.mem_support_iff]; simp
  have hsub0 : Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) - Finsupp.single (edge5Val e0) 1 =
      Finsupp.single (edge5Val e0) k0 + Finsupp.single (edge5Val e1) (k1 + 1) := by
    ext x; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub1 : Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) - Finsupp.single (edge5Val e1) 1 =
      Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) k1 := by
    ext x; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hrest : ∑ e ∈ (Finset.univ.erase e0).erase e1,
      m e * (if edge5Val e ∈ (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1)).support
        then f.coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) - Finsupp.single (edge5Val e) 1)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at he
    have hnot : edge5Val e ∉ (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1)).support := by
      rw [Finsupp.mem_support_iff]; simp [edge5Val_inj.ne he.2.1.symm, edge5Val_inj.ne he.1.symm]
    simp only [hnot, ↓reduceIte, mul_zero]
  simp only [hmem0, hmem1, ↓reduceIte, hsub0, hsub1, hrest, add_zero]

lemma lin5_mul_coeff_triple (c : ZMod 2) (m : Fin 10 → ZMod 2) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2))
    (e0 e1 e2 : Fin 10) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2) (k0 k1 k2 : ℕ) :
    (lin5 c m * f).coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) (k2 + 1)) =
      c * f.coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) (k2 + 1)) +
      m e0 * f.coeff (Finsupp.single (edge5Val e0) k0 + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) (k2 + 1)) +
      m e1 * f.coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) k1 + Finsupp.single (edge5Val e2) (k2 + 1)) +
      m e2 * f.coeff (Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) k2) := by
  set μ := Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) (k2 + 1)
  rw [lin5_mul_coeff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ e1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ e2⟩⟩)]
  have hmem0 : edge5Val e0 ∈ μ.support := by rw [Finsupp.mem_support_iff]; simp [μ]
  have hmem1 : edge5Val e1 ∈ μ.support := by rw [Finsupp.mem_support_iff]; simp [μ]
  have hmem2 : edge5Val e2 ∈ μ.support := by rw [Finsupp.mem_support_iff]; simp [μ]
  have hsub0 : μ - Finsupp.single (edge5Val e0) 1 =
      Finsupp.single (edge5Val e0) k0 + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) (k2 + 1) := by
    ext x; simp only [μ, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub1 : μ - Finsupp.single (edge5Val e1) 1 =
      Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) k1 + Finsupp.single (edge5Val e2) (k2 + 1) := by
    ext x; simp only [μ, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hsub2 : μ - Finsupp.single (edge5Val e2) 1 =
      Finsupp.single (edge5Val e0) (k0 + 1) + Finsupp.single (edge5Val e1) (k1 + 1) + Finsupp.single (edge5Val e2) k2 := by
    ext x; simp only [μ, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hrest : ∑ e ∈ ((Finset.univ.erase e0).erase e1).erase e2,
      m e * (if edge5Val e ∈ μ.support then f.coeff (μ - Finsupp.single (edge5Val e) 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at he
    have hnot : edge5Val e ∉ μ.support := by
      rw [Finsupp.mem_support_iff]
      simp [μ, edge5Val_inj.ne he.2.2.1.symm, edge5Val_inj.ne he.2.1.symm, edge5Val_inj.ne he.1.symm]
    simp [hnot]
  simp only [hmem0, hmem1, hmem2, ↓reduceIte, hsub0, hsub1, hsub2, hrest, add_zero]
  ring


/-- Soundness of the 6-shape Bool-DP evaluator on a single permutation `(p0,p1,p2,p3,p4)`. -/
lemma evalMon5PermB_sound (p pinv : M5) (m : Mon5Shape) (hm : m.valid = true)
    (p0 p1 p2 p3 p4 : Fin 5) :
    let M : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) :=
      A0_5_F2.map MvPolynomial.C +
      (A0_5_F2 * toMat5 p).map MvPolynomial.C * strictUpperU (ZMod 2) 5 * (toMat5 pinv).map MvPolynomial.C
    (M p0 0 * M p1 1 * M p2 2 * M p3 3 * M p4 4).coeff (toFinsupp5 m) =
      toZ5 (evalMon5PermB (mul5 A0_5_B p) pinv m p0 p1 p2 p3 p4) := by
  intro M
  set ap := mul5 A0_5_B p
  let c : Fin 5 → Fin 5 → Bool := a05B
  let em : Fin 5 → Fin 5 → Fin 10 → Bool := fun r j e =>
    getM5 ap r (edge5Val e).1 && getM5 pinv (edge5Val e).2 j
  have hM : ∀ r j : Fin 5, M r j = lin5 (toZ5 (c r j)) (fun e => toZ5 (em r j e)) :=
    fun r j => delta5_entry_eq_lin5 p pinv r j
  have hprod_eq : M p0 0 * M p1 1 * M p2 2 * M p3 3 * M p4 4 =
      M p4 4 * (M p3 3 * (M p2 2 * (M p1 1 * (M p0 0 * 1)))) := by ring
  rw [hprod_eq, hM p0 0, hM p1 1, hM p2 2, hM p3 3, hM p4 4]
  have h1_0 : (1 : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)).coeff 0 = 1 := by simp
  have h1_ne : ∀ μ : (Fin 5 × Fin 5) →₀ ℕ, μ ≠ 0 →
      (1 : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)).coeff μ = 0 := fun μ hμ => by
    simp [MvPolynomial.coeff_one, hμ.symm]
  cases m with
  | d2_sq e0 =>
    let Inv (st : Bool × Bool × Bool) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) : Prop :=
      toZ5 st.1 = f.coeff 0 ∧
      toZ5 st.2.1 = f.coeff (Finsupp.single (edge5Val e0) 1) ∧
      toZ5 st.2.2 = f.coeff (Finsupp.single (edge5Val e0) 2)
    have hstep : ∀ (cb : Bool) (mb : Fin 10 → Bool) (st : Bool × Bool × Bool)
        (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)),
        Inv st f → Inv (step_d2_sq cb (mb e0) st) (lin5 (toZ5 cb) (fun e => toZ5 (mb e)) * f) := by
      rintro cb mb ⟨s0, s1, s2⟩ f ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [step_d2_sq, toZ5_and, h0, lin5_mul_coeff_zero]
      · simp only [step_d2_sq, toZ5_xor, toZ5_and, h0, h1]
        have := lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e0 0
        simpa using this.symm
      · simp only [step_d2_sq, toZ5_xor, toZ5_and, h1, h2]
        exact (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e0 1).symm
    have hinit : Inv (true, false, false) 1 :=
      ⟨by simp [toZ5],
       by simpa [toZ5] using (h1_ne _ (by simp)).symm,
       by simpa [toZ5] using (h1_ne _ (by simp)).symm⟩
    have hfin := hstep (c p4 4) (em p4 4) _ _ (hstep (c p3 3) (em p3 3) _ _ (hstep (c p2 2) (em p2 2) _ _ (hstep (c p1 1) (em p1 1) _ _ (hstep (c p0 0) (em p0 0) _ _ hinit))))
    exact hfin.2.2.symm
  | d2_11 e0 e1 =>
    have hne : e0 ≠ e1 := by simpa [Mon5Shape.valid] using hm
    let Inv (st : Bool × Bool × Bool × Bool) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) : Prop :=
      toZ5 st.1 = f.coeff 0 ∧
      toZ5 st.2.1 = f.coeff (Finsupp.single (edge5Val e0) 1) ∧
      toZ5 st.2.2.1 = f.coeff (Finsupp.single (edge5Val e1) 1) ∧
      toZ5 st.2.2.2 = f.coeff (Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 1)
    have hstep : ∀ (cb : Bool) (mb : Fin 10 → Bool) (st : Bool × Bool × Bool × Bool)
        (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)),
        Inv st f → Inv (step_d2_11 cb (mb e0) (mb e1) st) (lin5 (toZ5 cb) (fun e => toZ5 (mb e)) * f) := by
      rintro cb mb ⟨s00, s10, s01, s11⟩ f ⟨h00, h10, h01, h11⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [step_d2_11, toZ5_and, h00, lin5_mul_coeff_zero]
      · simp only [step_d2_11, toZ5_xor, toZ5_and, h00, h10]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e0 0).symm
      · simp only [step_d2_11, toZ5_xor, toZ5_and, h00, h01]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e1 0).symm
      · simp only [step_d2_11, toZ5_xor, toZ5_and, h10, h01, h11]
        have := lin5_mul_coeff_pair (toZ5 cb) (fun e => toZ5 (mb e)) f e0 e1 hne 0 0
        simp only [Finsupp.single_zero, zero_add, add_zero] at this
        rw [this]; ring
    have hinit : Inv (true, false, false, false) 1 := by
      refine ⟨by simp [toZ5],
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp at this)).symm⟩
    have hfin := hstep (c p4 4) (em p4 4) _ _ (hstep (c p3 3) (em p3 3) _ _ (hstep (c p2 2) (em p2 2) _ _ (hstep (c p1 1) (em p1 1) _ _ (hstep (c p0 0) (em p0 0) _ _ hinit))))
    exact hfin.2.2.2.symm
  | d3_12 e0 e1 =>
    have hne : e0 ≠ e1 := by simpa [Mon5Shape.valid] using hm
    let Inv (st : Bool × Bool × Bool × Bool × Bool × Bool) (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) : Prop :=
      toZ5 st.1 = f.coeff 0 ∧
      toZ5 st.2.1 = f.coeff (Finsupp.single (edge5Val e1) 1) ∧
      toZ5 st.2.2.1 = f.coeff (Finsupp.single (edge5Val e1) 2) ∧
      toZ5 st.2.2.2.1 = f.coeff (Finsupp.single (edge5Val e0) 1) ∧
      toZ5 st.2.2.2.2.1 = f.coeff (Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 1) ∧
      toZ5 st.2.2.2.2.2 = f.coeff (Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 2)
    have hstep : ∀ (cb : Bool) (mb : Fin 10 → Bool) (st : Bool × Bool × Bool × Bool × Bool × Bool)
        (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)),
        Inv st f → Inv (step_d3_12 cb (mb e0) (mb e1) st) (lin5 (toZ5 cb) (fun e => toZ5 (mb e)) * f) := by
      rintro cb mb ⟨s00, s01, s02, s10, s11, s12⟩ f ⟨h00, h01, h02, h10, h11, h12⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [step_d3_12, toZ5_and, h00, lin5_mul_coeff_zero]
      · simp only [step_d3_12, toZ5_xor, toZ5_and, h00, h01]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e1 0).symm
      · simp only [step_d3_12, toZ5_xor, toZ5_and, h01, h02]
        exact (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e1 1).symm
      · simp only [step_d3_12, toZ5_xor, toZ5_and, h00, h10]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e0 0).symm
      · simp only [step_d3_12, toZ5_xor, toZ5_and, h01, h10, h11]
        have := lin5_mul_coeff_pair (toZ5 cb) (fun e => toZ5 (mb e)) f e0 e1 hne 0 0
        simp only [Finsupp.single_zero, zero_add, add_zero] at this
        rw [this]; ring
      · simp only [step_d3_12, toZ5_xor, toZ5_and, h02, h11, h12]
        have := lin5_mul_coeff_pair (toZ5 cb) (fun e => toZ5 (mb e)) f e0 e1 hne 0 1
        simp only [Finsupp.single_zero, zero_add] at this
        rw [this]; ring
    have hinit : Inv (true, false, false, false, false, false) 1 := by
      refine ⟨by simp [toZ5],
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp at this)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp at this)).symm⟩
    have hfin := hstep (c p4 4) (em p4 4) _ _ (hstep (c p3 3) (em p3 3) _ _ (hstep (c p2 2) (em p2 2) _ _ (hstep (c p1 1) (em p1 1) _ _ (hstep (c p0 0) (em p0 0) _ _ hinit))))
    exact hfin.2.2.2.2.2.symm
  | d3_111 e0 e1 e2 =>
    have hne : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
      simp only [Mon5Shape.valid, Bool.and_eq_true, bne_iff_ne] at hm; exact ⟨hm.1.1, hm.1.2, hm.2⟩
    let Inv (st : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool))
        (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)) : Prop :=
      (toZ5 st.1.1 = f.coeff 0 ∧
       toZ5 st.1.2.1 = f.coeff (Finsupp.single (edge5Val e0) 1) ∧
       toZ5 st.1.2.2.1 = f.coeff (Finsupp.single (edge5Val e1) 1) ∧
       toZ5 st.1.2.2.2 = f.coeff (Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 1)) ∧
      (toZ5 st.2.1 = f.coeff (Finsupp.single (edge5Val e2) 1) ∧
       toZ5 st.2.2.1 = f.coeff (Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e2) 1) ∧
       toZ5 st.2.2.2.1 = f.coeff (Finsupp.single (edge5Val e1) 1 + Finsupp.single (edge5Val e2) 1) ∧
       toZ5 st.2.2.2.2 = f.coeff (Finsupp.single (edge5Val e0) 1 + Finsupp.single (edge5Val e1) 1 + Finsupp.single (edge5Val e2) 1))
    have hstep : ∀ (cb : Bool) (mb : Fin 10 → Bool)
        (st : (Bool × Bool × Bool × Bool) × (Bool × Bool × Bool × Bool))
        (f : MvPolynomial (Fin 5 × Fin 5) (ZMod 2)),
        Inv st f → Inv (step_d3_111 cb (mb e0) (mb e1) (mb e2) st) (lin5 (toZ5 cb) (fun e => toZ5 (mb e)) * f) := by
      rintro cb mb ⟨⟨s000, s100, s010, s110⟩, ⟨s001, s101, s011, s111⟩⟩ f
        ⟨⟨h000, h100, h010, h110⟩, ⟨h001, h101, h011, h111⟩⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · simp only [step_d3_111, toZ5_and, h000, lin5_mul_coeff_zero]
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h000, h100]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e0 0).symm
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h000, h010]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e1 0).symm
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h100, h010, h110]
        have := lin5_mul_coeff_pair (toZ5 cb) (fun e => toZ5 (mb e)) f e0 e1 hne.1 0 0
        simp only [Finsupp.single_zero, zero_add, add_zero] at this; rw [this]; ring
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h000, h001]
        simpa using (lin5_mul_coeff_single (toZ5 cb) (fun e => toZ5 (mb e)) f e2 0).symm
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h100, h001, h101]
        have := lin5_mul_coeff_pair (toZ5 cb) (fun e => toZ5 (mb e)) f e0 e2 hne.2.1 0 0
        simp only [Finsupp.single_zero, zero_add, add_zero] at this; rw [this]; ring
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h010, h001, h011]
        have := lin5_mul_coeff_pair (toZ5 cb) (fun e => toZ5 (mb e)) f e1 e2 hne.2.2 0 0
        simp only [Finsupp.single_zero, zero_add, add_zero] at this; rw [this]; ring
      · simp only [step_d3_111, toZ5_xor, toZ5_and, h110, h101, h011, h111]
        have := lin5_mul_coeff_triple (toZ5 cb) (fun e => toZ5 (mb e)) f e0 e1 e2 hne.1 hne.2.1 hne.2.2 0 0 0
        simp only [Finsupp.single_zero, zero_add, add_zero] at this; rw [this]; ring
    have hinit : Inv ((true, false, false, false), (false, false, false, false)) 1 := by
      refine ⟨⟨by simp [toZ5],
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp at this)).symm⟩,
       ⟨by simpa [toZ5] using (h1_ne _ (by simp)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp at this)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e1)) h; simp at this)).symm,
        by simpa [toZ5] using (h1_ne _ (fun h => by
          have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp at this)).symm⟩⟩
    have hfin := hstep (c p4 4) (em p4 4) _ _ (hstep (c p3 3) (em p3 3) _ _ (hstep (c p2 2) (em p2 2) _ _ (hstep (c p1 1) (em p1 1) _ _ (hstep (c p0 0) (em p0 0) _ _ hinit))))
    exact hfin.2.2.2.2.symm

lemma evalMon5_deltaN_eq_bool (p pinv : M5) (m : Mon5Shape) (hm : m.valid = true) :
    (deltaN A0_5_F2 (toMat5 p) (toMat5 pinv)).coeff (toFinsupp5 m) =
      toZ5 (evalMon5B (mul5 A0_5_B p) pinv m) := by
  have hne0 : toFinsupp5 m ≠ 0 := by
    intro h
    cases m with
    | d2_sq e0 => have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp [toFinsupp5] at this
    | d2_11 e0 _ => have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp [toFinsupp5] at this
    | d3_12 e0 _ => have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp [toFinsupp5] at this
    | d3_111 e0 _ _ => have := congrArg (fun g : (Fin 5 × Fin 5) →₀ ℕ => g (edge5Val e0)) h; simp [toFinsupp5] at this
  have hC0 : (MvPolynomial.C (oddperm A0_5_F2)).coeff (toFinsupp5 m) = 0 := by
    rw [MvPolynomial.coeff_C]; simp [hne0.symm]
  have hadd_coeff : ∀ x y : MvPolynomial (Fin 5 × Fin 5) (ZMod 2),
      (x + y).coeff (toFinsupp5 m) = x.coeff (toFinsupp5 m) + y.coeff (toFinsupp5 m) := by
    intro x y; rw [AddMonoidAlgebra.coeff_add]; rfl
  have hsub : (deltaN A0_5_F2 (toMat5 p) (toMat5 pinv)).coeff (toFinsupp5 m) =
      (oddperm (A0_5_F2.map MvPolynomial.C +
        (A0_5_F2 * toMat5 p).map MvPolynomial.C * strictUpperU (ZMod 2) 5 * (toMat5 pinv).map MvPolynomial.C)).coeff (toFinsupp5 m) := by
    rw [deltaN, sub_eq_add_neg, hadd_coeff, MvPolynomial.coeff_neg, hC0, neg_zero, add_zero]
  have hlen : (oddPerms5B.map fun (p0, p1, p2, p3, p4) => evalMon5PermB (mul5 A0_5_B p) pinv m p0 p1 p2 p3 p4).length ≤ 64 := by
    simp [oddPerms5B]
  rw [hsub, oddperm_fin5, evalMon5B, toZ5_xor64 _ hlen]
  have hlist_coeff : ∀ (l : List (MvPolynomial (Fin 5 × Fin 5) (ZMod 2))),
      l.sum.coeff (toFinsupp5 m) = (l.map fun f => f.coeff (toFinsupp5 m)).sum := by
    intro l
    induction l with
    | nil => simp [AddMonoidAlgebra.coeff_zero]
    | cons x xs ih =>
      simp only [List.sum_cons, List.map_cons]
      rw [hadd_coeff, ih]
  rw [hlist_coeff, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨p0, p1, p2, p3, p4⟩ _
  exact evalMon5PermB_sound p pinv m hm p0 p1 p2 p3 p4

/-- Exact symbolic bridge for any valid witness list `w`:
`evalWitnessPoly w (deltaN A0_5_F2 (toMat5 p) (toMat5 pinv)) = toZ5 (evalWitnessB w (mul5 A0_5_B p) pinv)`. -/
theorem evalWitnessPoly_deltaN_eq_bool (p pinv : M5) (w : List Mon5Shape)
    (hw : w.all Mon5Shape.valid = true) :
    evalWitnessPoly w (deltaN A0_5_F2 (toMat5 p) (toMat5 pinv)) =
      toZ5 (evalWitnessB w (mul5 A0_5_B p) pinv) := by
  have hfold : ∀ (ws : List Mon5Shape) (init : Bool), ws.all Mon5Shape.valid = true →
      toZ5 (ws.foldl (fun acc m => xor acc (evalMon5B (mul5 A0_5_B p) pinv m)) init) =
        toZ5 init + evalWitnessPoly ws (deltaN A0_5_F2 (toMat5 p) (toMat5 pinv)) := by
    intro ws
    induction ws with
    | nil => intro init _; simp [evalWitnessPoly]
    | cons m ms ih =>
      intro init hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      rw [List.foldl_cons, ih _ hall.2, toZ5_xor, ← evalMon5_deltaN_eq_bool p pinv m hall.1]
      simp only [evalWitnessPoly, List.map_cons, List.sum_cons]; ring
  have h0 := hfold w false hw
  simp only [evalWitnessB]
  rw [h0, show toZ5 false = 0 from rfl, zero_add]

/-! ## Section 5: 693-Entry Certified `S_4`-Orbit Table & Complete Coverage of `GL_5(F_2)` -/

/-- Fast pattern-matching conversion `Fin 32 ↔ V5` (zero bit-shifts in kernel). -/
def v5OfFin32 (x : Fin 32) : V5 :=
  match x.val with
  |  0 => (false, false, false, false, false)
  |  1 => (true, false, false, false, false)
  |  2 => (false, true, false, false, false)
  |  3 => (true, true, false, false, false)
  |  4 => (false, false, true, false, false)
  |  5 => (true, false, true, false, false)
  |  6 => (false, true, true, false, false)
  |  7 => (true, true, true, false, false)
  |  8 => (false, false, false, true, false)
  |  9 => (true, false, false, true, false)
  | 10 => (false, true, false, true, false)
  | 11 => (true, true, false, true, false)
  | 12 => (false, false, true, true, false)
  | 13 => (true, false, true, true, false)
  | 14 => (false, true, true, true, false)
  | 15 => (true, true, true, true, false)
  | 16 => (false, false, false, false, true)
  | 17 => (true, false, false, false, true)
  | 18 => (false, true, false, false, true)
  | 19 => (true, true, false, false, true)
  | 20 => (false, false, true, false, true)
  | 21 => (true, false, true, false, true)
  | 22 => (false, true, true, false, true)
  | 23 => (true, true, true, false, true)
  | 24 => (false, false, false, true, true)
  | 25 => (true, false, false, true, true)
  | 26 => (false, true, false, true, true)
  | 27 => (true, true, false, true, true)
  | 28 => (false, false, true, true, true)
  | 29 => (true, false, true, true, true)
  | 30 => (false, true, true, true, true)
  | 31 => (true, true, true, true, true)
  | _  => (false, false, false, false, false)

def fin32OfV5 (v : V5) : Fin 32 :=
  ⟨(if v.1 then 1 else 0) + (if v.2.1 then 2 else 0) + (if v.2.2.1 then 4 else 0) +
   (if v.2.2.2.1 then 8 else 0) + (if v.2.2.2.2 then 16 else 0), by
    rcases v with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide⟩

lemma v5OfFin32_fin32OfV5 (v : V5) : v5OfFin32 (fin32OfV5 v) = v := by
  rcases v with ⟨a, b, c, d, e⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

lemma fin32OfV5_v5OfFin32 (x : Fin 32) : fin32OfV5 (v5OfFin32 x) = x := by
  fin_cases x <;> rfl

def xorV5 (u v : V5) : V5 :=
  (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2.1 v.2.2.1, xor u.2.2.2.1 v.2.2.2.1, xor u.2.2.2.2 v.2.2.2.2)

def xor32 (a b : Fin 32) : Fin 32 := fin32OfV5 (xorV5 (v5OfFin32 a) (v5OfFin32 b))
def dot32 (a b : Fin 32) : Bool := dot5 (v5OfFin32 a) (v5OfFin32 b)

abbrev Row5 := Fin 32 × Fin 32 × Fin 32 × Fin 32 × Fin 32

def matOfRows (r : Row5) : M5 :=
  (v5OfFin32 r.1, v5OfFin32 r.2.1, v5OfFin32 r.2.2.1, v5OfFin32 r.2.2.2.1, v5OfFin32 r.2.2.2.2)

/-- Explicit 24 permutations of `S_4` embedded in `Fin 5 → Fin 5` (fixing `4`). -/
def s4Tuples : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1), (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0), (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0), (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

def permV5Tup (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) (v : V5) : V5 :=
  (getV5 v t.1, getV5 v t.2.1, getV5 v t.2.2.1, getV5 v t.2.2.2, v.2.2.2.2)

def perm32Tup (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) (x : Fin 32) : Fin 32 :=
  fin32OfV5 (permV5Tup t (v5OfFin32 x))

/-- Convert a valid `S_4` tuple into an `Equiv.Perm (Fin 5)` fixing `4`. -/
noncomputable def s4PermOfTup (t : Fin 5 × Fin 5 × Fin 5 × Fin 5)
    (ht : t ∈ s4Tuples) : { σ : Equiv.Perm (Fin 5) // σ 4 = 4 ∧ σ 0 = t.1 ∧ σ 1 = t.2.1 ∧ σ 2 = t.2.2.1 ∧ σ 3 = t.2.2.2 } := by
  have hvalid : s4Tuples.all (fun (a, b, c, d) =>
      a != b && a != c && a != d && b != c && b != d && c != d &&
      a != 4 && b != 4 && c != 4 && d != 4) = true := by decide
  have hv := List.all_eq_true.mp hvalid t ht
  rcases t with ⟨a, b, c, d⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, ha4⟩, hb4⟩, hc4⟩, hd4⟩
  let f : Fin 5 → Fin 5 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => 4
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij had
    · exact absurd hij ha4
    · exact absurd hij.symm hab
    · exact absurd hij hbc
    · exact absurd hij hbd
    · exact absurd hij hb4
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · exact absurd hij hcd
    · exact absurd hij hc4
    · exact absurd hij.symm had
    · exact absurd hij.symm hbd
    · exact absurd hij.symm hcd
    · exact absurd hij hd4
    · exact absurd hij.symm ha4
    · exact absurd hij.symm hb4
    · exact absurd hij.symm hc4
    · exact absurd hij.symm hd4
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical flag predicates for `(u0, u1, u2, u3) : Fin 32`. -/
def isCanon1 (u0 u1 : Fin 32) : Bool := u1 != 0 && decide (u1.val < (xor32 u1 u0).val)
def isCanon2 (u0 u1 u2 : Fin 32) : Bool :=
  u2 != 0 && decide (u2.val < (xor32 u2 u0).val) &&
  decide (u2.val < (xor32 u2 u1).val) && decide (u2.val < (xor32 u2 (xor32 u0 u1)).val)
def isCanon3 (u0 u1 u2 u3 : Fin 32) : Bool :=
  u3 != 0 && decide (u3.val < (xor32 u3 u0).val) &&
  decide (u3.val < (xor32 u3 u1).val) && decide (u3.val < (xor32 u3 u2).val) &&
  decide (u3.val < (xor32 u3 (xor32 u0 u1)).val) &&
  decide (u3.val < (xor32 u3 (xor32 u0 u2)).val) &&
  decide (u3.val < (xor32 u3 (xor32 u1 u2)).val) &&
  decide (u3.val < (xor32 u3 (xor32 u0 (xor32 u1 u2))).val)

/-- Check if `pinv * (σ · [u0, u1, u2, u3])` is upper-triangular in its first 4 columns. -/
def pinvCoversFlag (pinv : Row5) (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) (u0 u1 u2 u3 : Fin 32) : Bool :=
  let v0 := perm32Tup t u0
  let v1 := perm32Tup t u1
  let v2 := perm32Tup t u2
  let v3 := perm32Tup t u3
  !dot32 pinv.2.1 v0 && !dot32 pinv.2.2.1 v0 && !dot32 pinv.2.2.2.1 v0 && !dot32 pinv.2.2.2.2 v0 &&
  !dot32 pinv.2.2.1 v1 && !dot32 pinv.2.2.2.1 v1 && !dot32 pinv.2.2.2.2 v1 &&
  !dot32 pinv.2.2.2.1 v2 && !dot32 pinv.2.2.2.2 v2 &&
  !dot32 pinv.2.2.2.2 v3

abbrev CertEntry := Row5 × Row5 × Fin 20

def checkCertEntry (e : CertEntry) : Bool :=
  let p := matOfRows e.1
  let pinv := matOfRows e.2.1
  (mul5 p pinv == id5) && evalWitnessB (witnesses20 e.2.2) (mul5 A0_5_B p) pinv

def canonTriples (u0 : Fin 32) : List (Fin 32 × Fin 32 × Fin 32) :=
  (List.finRange 32).flatMap fun u1 =>
    if isCanon1 u0 u1 then
      (List.finRange 32).flatMap fun u2 =>
        if isCanon2 u0 u1 u2 then
          (List.finRange 32).filterMap fun u3 =>
            if isCanon3 u0 u1 u2 u3 then some (u1, u2, u3) else none
        else []
    else []

def checkCoverWitLoop (u0 : Fin 32)
    (s4Arr : Array (Fin 5 × Fin 5 × Fin 5 × Fin 5))
    (certArr : Array CertEntry) :
    List (Fin 32 × Fin 32 × Fin 32) → List (Nat × Nat) → Bool
  | [], [] => true
  | (u1, u2, u3) :: ts, (ti, ci) :: ws =>
      match s4Arr[ti]?, certArr[ci]? with
      | some t, some e =>
          pinvCoversFlag e.2.1 t u0 u1 u2 u3 && checkCoverWitLoop u0 s4Arr certArr ts ws
      | _, _ => false
  | _, _ => false

def checkU0CoverWit (u0 : Fin 32) (certs : List CertEntry) (wits : List (Nat × Nat)) : Bool :=
  checkCoverWitLoop u0 s4Tuples.toArray certs.toArray (canonTriples u0) wits

lemma mem_canonTriples (u0 u1 u2 u3 : Fin 32)
    (h1 : isCanon1 u0 u1 = true) (h2 : isCanon2 u0 u1 u2 = true) (h3 : isCanon3 u0 u1 u2 u3 = true) :
    (u1, u2, u3) ∈ canonTriples u0 := by
  simp only [canonTriples, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨u1, ?_⟩
  simp only [h1, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨u2, ?_⟩
  simp only [h2, ↓reduceIte, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨u3, by simp [h3]⟩

lemma checkCoverWitLoop_sound (u0 : Fin 32)
    (s4Arr : Array (Fin 5 × Fin 5 × Fin 5 × Fin 5)) (certArr : Array CertEntry) :
    ∀ (ts : List (Fin 32 × Fin 32 × Fin 32)) (ws : List (Nat × Nat)),
      checkCoverWitLoop u0 s4Arr certArr ts ws = true →
      ∀ u1 u2 u3, (u1, u2, u3) ∈ ts →
        ∃ t ∈ s4Arr.toList, ∃ e ∈ certArr.toList, pinvCoversFlag e.2.1 t u0 u1 u2 u3 = true
  | [], [], _, _, _, _, hmem => by simp at hmem
  | [], _ :: _, h, _, _, _, _ => by simp [checkCoverWitLoop] at h
  | _ :: _, [], h, _, _, _, _ => by simp [checkCoverWitLoop] at h
  | (a1, a2, a3) :: ts, (ti, ci) :: ws, h, u1, u2, u3, hmem => by
      simp only [checkCoverWitLoop] at h
      cases hti : s4Arr[ti]? with
      | none => simp [hti] at h
      | some t =>
        cases hci : certArr[ci]? with
        | none => simp [hti, hci] at h
        | some e =>
          simp only [hti, hci, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hmem with heq | htail
          · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            have ht_mem : t ∈ s4Arr.toList := by
              rcases Array.getElem?_eq_some_iff.mp hti with ⟨hlt, rfl⟩
              exact Array.getElem_mem_toList hlt
            have he_mem : e ∈ certArr.toList := by
              rcases Array.getElem?_eq_some_iff.mp hci with ⟨hlt, rfl⟩
              exact Array.getElem_mem_toList hlt
            exact ⟨t, ht_mem, e, he_mem, h.1⟩
          · exact checkCoverWitLoop_sound u0 s4Arr certArr ts ws h.2 u1 u2 u3 htail

def cert_u0_1 : List CertEntry := [
  ((1,2,4,8,16), (1,2,4,8,16), 13),
  ((1,2,4,16,8), (1,2,4,16,8), 16),
  ((1,2,4,24,8), (1,2,4,16,24), 16),
  ((1,2,12,4,16), (1,2,8,12,16), 7),
  ((1,2,20,4,8), (1,2,8,16,12), 2),
  ((1,2,28,4,8), (1,2,8,16,28), 2),
  ((1,2,8,16,4), (1,2,16,4,8), 13),
  ((1,2,24,8,4), (1,2,16,8,12), 2),
  ((1,2,12,16,4), (1,2,16,20,8), 5),
  ((1,2,20,8,4), (1,2,16,8,20), 6),
  ((1,2,28,8,4), (1,2,16,8,28), 6),
  ((1,2,12,20,4), (1,2,16,20,24), 5),
  ((1,2,28,12,4), (1,2,16,24,12), 5),
  ((1,6,2,8,16), (1,4,6,8,16), 11),
  ((1,6,2,16,8), (1,4,6,16,8), 11),
  ((1,6,2,24,8), (1,4,6,16,24), 11),
  ((1,10,2,4,16), (1,4,8,6,16), 7),
  ((1,18,2,4,8), (1,4,8,16,6), 2),
  ((1,26,2,4,8), (1,4,8,16,22), 2),
  ((1,14,2,4,16), (1,4,8,14,16), 9),
  ((1,22,2,4,8), (1,4,8,16,14), 6),
  ((1,30,2,4,8), (1,4,8,16,30), 6),
  ((1,10,2,16,4), (1,4,16,6,8), 7),
  ((1,18,2,8,4), (1,4,16,8,6), 2),
  ((1,26,2,8,4), (1,4,16,8,14), 1),
  ((1,14,2,16,4), (1,4,16,22,8), 5),
  ((1,22,2,8,4), (1,4,16,8,22), 10),
  ((1,30,2,8,4), (1,4,16,8,30), 1),
  ((1,10,2,20,4), (1,4,16,6,24), 7),
  ((1,18,2,12,4), (1,4,16,24,6), 10),
  ((1,26,2,12,4), (1,4,16,24,30), 1),
  ((1,14,2,20,4), (1,4,16,22,24), 5),
  ((1,22,2,12,4), (1,4,16,24,22), 6),
  ((1,30,2,12,4), (1,4,16,24,14), 1),
  ((1,6,10,2,16), (1,8,10,12,16), 7),
  ((1,6,18,2,8), (1,8,10,16,12), 1),
  ((1,6,26,2,8), (1,8,10,16,28), 14),
  ((1,10,18,2,4), (1,8,16,10,12), 9),
  ((1,14,18,2,4), (1,8,16,26,12), 7),
  ((1,22,10,2,4), (1,8,16,12,26), 7),
  ((1,4,8,16,2), (1,16,2,4,8), 16),
  ((1,4,24,8,2), (1,16,2,8,12), 2),
  ((1,12,4,16,2), (1,16,4,6,8), 7),
  ((1,20,4,8,2), (1,16,4,8,6), 2),
  ((1,28,4,8,2), (1,16,4,8,14), 2),
  ((1,12,20,4,2), (1,16,8,10,12), 5),
  ((1,6,8,16,2), (1,16,18,4,8), 14),
  ((1,6,24,8,2), (1,16,18,8,12), 2),
  ((1,10,4,16,2), (1,16,4,18,8), 9),
  ((1,18,4,8,2), (1,16,4,8,18), 1),
  ((1,26,4,8,2), (1,16,4,8,26), 2),
  ((1,14,4,16,2), (1,16,4,22,8), 7),
  ((1,22,4,8,2), (1,16,4,8,22), 1),
  ((1,30,4,8,2), (1,16,4,8,30), 2),
  ((1,10,20,4,2), (1,16,8,18,12), 2),
  ((1,18,12,4,2), (1,16,8,12,18), 1),
  ((1,26,12,4,2), (1,16,8,12,30), 2),
  ((1,14,20,4,2), (1,16,8,26,12), 5),
  ((1,22,12,4,2), (1,16,8,12,26), 1),
  ((1,6,10,16,2), (1,16,18,20,8), 9),
  ((1,6,18,8,2), (1,16,18,8,20), 1),
  ((1,6,26,8,2), (1,16,18,8,28), 1),
  ((1,14,6,16,2), (1,16,20,6,8), 14),
  ((1,22,6,8,2), (1,16,20,8,6), 1),
  ((1,30,6,8,2), (1,16,20,8,14), 1),
  ((1,10,18,4,2), (1,16,8,18,20), 1),
  ((1,26,10,4,2), (1,16,8,20,6), 9),
  ((1,14,18,4,2), (1,16,8,26,20), 1),
  ((1,22,10,4,2), (1,16,8,20,26), 1),
  ((1,30,10,4,2), (1,16,8,20,14), 6),
  ((1,14,22,4,2), (1,16,8,26,28), 1),
  ((1,30,14,4,2), (1,16,8,28,6), 5),
  ((1,6,10,18,2), (1,16,18,20,24), 1),
  ((1,6,26,10,2), (1,16,18,24,12), 9),
  ((1,14,6,18,2), (1,16,20,6,24), 1),
  ((1,22,6,10,2), (1,16,20,24,6), 1),
  ((1,30,6,10,2), (1,16,20,24,30), 2),
  ((1,14,22,6,2), (1,16,24,10,12), 1)
]

lemma cert_u0_1_ok : cert_u0_1.all checkCertEntry = true := by decide
def wits_u0_1 : List (Nat × Nat) := [
  (0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (0,3), (0,4), (0,5), (0,6), (1,6), (0,7), (0,8), (0,9), (0,10),
  (1,9), (1,8), (1,10), (0,11), (1,11), (0,12), (2,0), (2,1), (2,2), (3,0), (3,1), (3,2), (2,3), (2,4), (2,5),
  (2,6), (3,6), (2,7), (2,8), (2,9), (2,10), (3,9), (3,8), (3,10), (2,11), (3,11), (2,12), (0,13), (0,14), (0,15),
  (0,16), (0,17), (0,18), (0,19), (0,20), (0,21), (0,22), (0,23), (0,24), (0,25), (0,26), (0,27), (0,28), (0,29), (0,30),
  (0,31), (0,32), (0,33), (4,0), (4,1), (4,2), (5,0), (5,1), (5,2), (4,3), (4,4), (4,5), (4,6), (5,6), (4,7),
  (4,8), (4,9), (4,10), (5,9), (5,8), (5,10), (4,11), (5,11), (4,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18),
  (1,19), (1,20), (1,21), (1,22), (1,23), (1,24), (1,25), (1,26), (1,27), (1,28), (1,29), (1,30), (1,31), (1,32), (1,33),
  (3,16), (3,17), (3,18), (3,13), (3,14), (3,15), (3,19), (3,20), (3,21), (3,23), (3,22), (3,24), (3,29), (3,28), (3,30),
  (3,26), (3,25), (3,27), (3,32), (3,31), (3,33), (0,34), (0,35), (0,36), (2,34), (2,35), (2,36), (4,34), (4,35), (4,36),
  (0,37), (2,37), (4,37), (0,38), (0,39), (1,39), (2,39), (2,38), (3,39), (4,39), (5,39), (4,38), (0,40), (1,40), (0,41),
  (2,40), (3,40), (2,41), (0,42), (0,43), (0,44), (4,40), (5,40), (4,41), (1,42), (1,43), (1,44), (3,43), (3,42), (3,44),
  (0,45), (2,45), (4,45), (0,46), (1,46), (0,47), (0,48), (0,49), (0,50), (0,51), (0,52), (0,53), (1,48), (1,49), (1,50),
  (1,51), (1,52), (1,53), (0,54), (0,55), (0,56), (0,57), (0,58), (1,58), (2,48), (2,49), (2,50), (2,46), (3,46), (2,47),
  (2,51), (2,52), (2,53), (3,49), (3,48), (3,50), (2,55), (2,54), (2,56), (3,52), (3,51), (3,53), (2,58), (2,57), (3,58),
  (0,59), (0,60), (0,61), (2,59), (2,60), (2,61), (0,62), (0,63), (0,64), (0,65), (2,65), (0,66), (0,67), (0,68), (0,69),
  (2,68), (2,67), (2,69), (0,70), (2,70), (0,71), (4,49), (4,48), (4,50), (5,49), (5,48), (5,50), (4,55), (4,54), (4,56),
  (4,46), (5,46), (4,47), (4,51), (4,52), (4,53), (5,52), (5,51), (5,53), (4,58), (5,58), (4,57), (1,60), (1,59), (1,61),
  (1,65), (4,65), (1,66), (1,67), (1,68), (1,69), (4,59), (4,60), (4,61), (1,62), (1,63), (1,64), (4,68), (4,67), (4,69),
  (1,70), (1,71), (4,70), (3,65), (5,65), (3,66), (3,60), (3,59), (3,61), (3,67), (3,68), (3,69), (5,60), (5,59), (5,61),
  (5,67), (5,68), (5,69), (3,63), (3,62), (3,64), (3,71), (3,70), (5,70), (0,72), (1,72), (0,73), (2,72), (3,72), (2,73),
  (0,74), (0,75), (0,76), (4,72), (5,72), (4,73), (1,74), (1,75), (1,76), (3,75), (3,74), (3,76), (0,77), (2,77), (4,77)
]
set_option maxRecDepth 4096 in
lemma cover_u0_1_ok : checkU0CoverWit 1 cert_u0_1 wits_u0_1 = true := by decide

def cert_u0_3 : List CertEntry := [
  ((3,1,4,8,16), (2,3,4,8,16), 18),
  ((3,1,4,16,8), (2,3,4,16,8), 13),
  ((3,1,4,24,8), (2,3,4,16,24), 13),
  ((3,1,12,4,16), (2,3,8,12,16), 12),
  ((3,1,20,4,8), (2,3,8,16,12), 2),
  ((3,1,28,4,8), (2,3,8,16,28), 2),
  ((3,1,8,16,4), (2,3,16,4,8), 17),
  ((3,1,24,8,4), (2,3,16,8,12), 2),
  ((3,1,12,16,4), (2,3,16,20,8), 13),
  ((3,1,20,8,4), (2,3,16,8,20), 6),
  ((3,1,28,8,4), (2,3,16,8,28), 6),
  ((3,1,12,20,4), (2,3,16,20,24), 6),
  ((3,1,28,12,4), (2,3,16,24,12), 6),
  ((5,1,2,8,16), (2,4,3,8,16), 11),
  ((5,1,2,16,8), (2,4,3,16,8), 11),
  ((5,1,2,24,8), (2,4,3,16,24), 11),
  ((9,1,2,4,16), (2,4,8,3,16), 7),
  ((17,1,2,4,8), (2,4,8,16,3), 2),
  ((25,1,2,4,8), (2,4,8,16,19), 2),
  ((13,1,2,4,16), (2,4,8,11,16), 5),
  ((21,1,2,4,8), (2,4,8,16,11), 2),
  ((29,1,2,4,8), (2,4,8,16,27), 2),
  ((9,1,2,16,4), (2,4,16,3,8), 7),
  ((17,1,2,8,4), (2,4,16,8,3), 2),
  ((25,1,2,8,4), (2,4,16,8,11), 2),
  ((13,1,2,16,4), (2,4,16,19,8), 7),
  ((21,1,2,8,4), (2,4,16,8,19), 6),
  ((29,1,2,8,4), (2,4,16,8,27), 6),
  ((9,1,2,20,4), (2,4,16,3,24), 7),
  ((17,1,2,12,4), (2,4,16,24,3), 10),
  ((25,1,2,12,4), (2,4,16,24,27), 10),
  ((13,1,2,20,4), (2,4,16,19,24), 5),
  ((21,1,2,12,4), (2,4,16,24,19), 6),
  ((29,1,2,12,4), (2,4,16,24,11), 6),
  ((7,1,2,8,16), (2,4,7,8,16), 8),
  ((7,1,2,16,8), (2,4,7,16,8), 11),
  ((7,1,2,24,8), (2,4,7,16,24), 8),
  ((11,1,2,4,16), (2,4,8,7,16), 7),
  ((19,1,2,4,8), (2,4,8,16,7), 2),
  ((27,1,2,4,8), (2,4,8,16,23), 2),
  ((15,1,2,4,16), (2,4,8,15,16), 5),
  ((23,1,2,4,8), (2,4,8,16,15), 6),
  ((31,1,2,4,8), (2,4,8,16,31), 6),
  ((11,1,2,16,4), (2,4,16,7,8), 3),
  ((19,1,2,8,4), (2,4,16,8,7), 2),
  ((27,1,2,8,4), (2,4,16,8,15), 1),
  ((15,1,2,16,4), (2,4,16,23,8), 3),
  ((23,1,2,8,4), (2,4,16,8,23), 10),
  ((31,1,2,8,4), (2,4,16,8,31), 1),
  ((11,1,2,20,4), (2,4,16,7,24), 3),
  ((19,1,2,12,4), (2,4,16,24,7), 10),
  ((27,1,2,12,4), (2,4,16,24,31), 1),
  ((15,1,2,20,4), (2,4,16,23,24), 3),
  ((23,1,2,12,4), (2,4,16,24,23), 6),
  ((31,1,2,12,4), (2,4,16,24,15), 1),
  ((5,1,10,2,16), (2,8,3,12,16), 11),
  ((5,1,18,2,8), (2,8,3,16,12), 2),
  ((5,1,26,2,8), (2,8,3,16,28), 2),
  ((9,1,6,2,16), (2,8,12,3,16), 7),
  ((17,1,6,2,8), (2,8,12,16,3), 2),
  ((25,1,6,2,8), (2,8,12,16,19), 2),
  ((13,1,6,2,16), (2,8,12,15,16), 5),
  ((21,1,6,2,8), (2,8,12,16,15), 6),
  ((29,1,6,2,8), (2,8,12,16,31), 6),
  ((9,1,18,2,4), (2,8,16,3,12), 2),
  ((17,1,10,2,4), (2,8,16,12,3), 2),
  ((25,1,10,2,4), (2,8,16,12,15), 1),
  ((13,1,18,2,4), (2,8,16,19,12), 7),
  ((21,1,10,2,4), (2,8,16,12,19), 10),
  ((29,1,10,2,4), (2,8,16,12,31), 1),
  ((9,1,22,2,4), (2,8,16,3,28), 7),
  ((17,1,14,2,4), (2,8,16,28,3), 10),
  ((25,1,14,2,4), (2,8,16,28,31), 1),
  ((13,1,22,2,4), (2,8,16,19,28), 5),
  ((21,1,14,2,4), (2,8,16,28,19), 9),
  ((29,1,14,2,4), (2,8,16,28,15), 1),
  ((7,1,10,2,16), (2,8,11,12,16), 8),
  ((7,1,18,2,8), (2,8,11,16,12), 1),
  ((7,1,26,2,8), (2,8,11,16,28), 8),
  ((11,1,6,2,16), (2,8,12,11,16), 7),
  ((19,1,6,2,8), (2,8,12,16,11), 1),
  ((27,1,6,2,8), (2,8,12,16,27), 2),
  ((11,1,18,2,4), (2,8,16,11,12), 3),
  ((19,1,10,2,4), (2,8,16,12,11), 9),
  ((15,1,18,2,4), (2,8,16,27,12), 3),
  ((23,1,10,2,4), (2,8,16,12,27), 10),
  ((11,1,22,2,4), (2,8,16,11,28), 3),
  ((19,1,14,2,4), (2,8,16,28,11), 10),
  ((27,1,14,2,4), (2,8,16,28,23), 6),
  ((5,1,8,16,2), (2,16,3,4,8), 11),
  ((5,1,24,8,2), (2,16,3,8,12), 2),
  ((9,1,4,16,2), (2,16,4,3,8), 7),
  ((17,1,4,8,2), (2,16,4,8,3), 2),
  ((25,1,4,8,2), (2,16,4,8,11), 0),
  ((13,1,4,16,2), (2,16,4,7,8), 4),
  ((21,1,4,8,2), (2,16,4,8,7), 2),
  ((29,1,4,8,2), (2,16,4,8,15), 0),
  ((9,1,20,4,2), (2,16,8,3,12), 2),
  ((17,1,12,4,2), (2,16,8,12,3), 10),
  ((25,1,12,4,2), (2,16,8,12,15), 0),
  ((13,1,20,4,2), (2,16,8,11,12), 4),
  ((21,1,12,4,2), (2,16,8,12,11), 6),
  ((7,1,8,16,2), (2,16,19,4,8), 11),
  ((7,1,24,8,2), (2,16,19,8,12), 2),
  ((11,1,4,16,2), (2,16,4,19,8), 9),
  ((19,1,4,8,2), (2,16,4,8,19), 1),
  ((27,1,4,8,2), (2,16,4,8,27), 0),
  ((15,1,4,16,2), (2,16,4,23,8), 4),
  ((23,1,4,8,2), (2,16,4,8,23), 1),
  ((31,1,4,8,2), (2,16,4,8,31), 0),
  ((11,1,20,4,2), (2,16,8,19,12), 2),
  ((19,1,12,4,2), (2,16,8,12,19), 1),
  ((27,1,12,4,2), (2,16,8,12,31), 0),
  ((15,1,20,4,2), (2,16,8,27,12), 4),
  ((23,1,12,4,2), (2,16,8,12,27), 1),
  ((5,1,10,16,2), (2,16,3,20,8), 9),
  ((5,1,18,8,2), (2,16,3,8,20), 11),
  ((5,1,26,8,2), (2,16,3,8,28), 2),
  ((9,1,6,16,2), (2,16,20,3,8), 7),
  ((17,1,6,8,2), (2,16,20,8,3), 2),
  ((25,1,6,8,2), (2,16,20,8,11), 0),
  ((13,1,6,16,2), (2,16,20,23,8), 4),
  ((21,1,6,8,2), (2,16,20,8,23), 2),
  ((29,1,6,8,2), (2,16,20,8,31), 0),
  ((9,1,18,4,2), (2,16,8,3,20), 1),
  ((17,1,10,4,2), (2,16,8,20,3), 2),
  ((25,1,10,4,2), (2,16,8,20,23), 0),
  ((13,1,18,4,2), (2,16,8,11,20), 1),
  ((21,1,10,4,2), (2,16,8,20,11), 2),
  ((29,1,10,4,2), (2,16,8,20,31), 0),
  ((9,1,22,4,2), (2,16,8,3,28), 1),
  ((17,1,14,4,2), (2,16,8,28,3), 10),
  ((25,1,14,4,2), (2,16,8,28,31), 0),
  ((13,1,22,4,2), (2,16,8,11,28), 1),
  ((21,1,14,4,2), (2,16,8,28,11), 9),
  ((29,1,14,4,2), (2,16,8,28,23), 0),
  ((7,1,10,16,2), (2,16,19,20,8), 9),
  ((7,1,18,8,2), (2,16,19,8,20), 8),
  ((7,1,26,8,2), (2,16,19,8,28), 1),
  ((11,1,6,16,2), (2,16,20,19,8), 3),
  ((19,1,6,8,2), (2,16,20,8,19), 1),
  ((27,1,6,8,2), (2,16,20,8,27), 0),
  ((15,1,6,16,2), (2,16,20,7,8), 3),
  ((23,1,6,8,2), (2,16,20,8,7), 1),
  ((31,1,6,8,2), (2,16,20,8,15), 0),
  ((11,1,18,4,2), (2,16,8,19,20), 1),
  ((19,1,10,4,2), (2,16,8,20,19), 1),
  ((27,1,10,4,2), (2,16,8,20,7), 0),
  ((15,1,18,4,2), (2,16,8,27,20), 1),
  ((23,1,10,4,2), (2,16,8,20,27), 1),
  ((31,1,10,4,2), (2,16,8,20,15), 0),
  ((11,1,22,4,2), (2,16,8,19,28), 1),
  ((19,1,14,4,2), (2,16,8,28,19), 1),
  ((27,1,14,4,2), (2,16,8,28,15), 0),
  ((15,1,22,4,2), (2,16,8,27,28), 1),
  ((23,1,14,4,2), (2,16,8,28,27), 1),
  ((31,1,14,4,2), (2,16,8,28,7), 0),
  ((5,1,10,18,2), (2,16,3,20,24), 9),
  ((5,1,26,10,2), (2,16,3,24,12), 9),
  ((9,1,6,18,2), (2,16,20,3,24), 1),
  ((17,1,6,10,2), (2,16,20,24,3), 2),
  ((25,1,6,10,2), (2,16,20,24,27), 0),
  ((13,1,6,18,2), (2,16,20,23,24), 1),
  ((21,1,6,10,2), (2,16,20,24,23), 6),
  ((29,1,6,10,2), (2,16,20,24,15), 0),
  ((9,1,22,6,2), (2,16,24,3,12), 1),
  ((17,1,14,6,2), (2,16,24,12,3), 10),
  ((25,1,14,6,2), (2,16,24,12,15), 0),
  ((13,1,22,6,2), (2,16,24,27,12), 1),
  ((21,1,14,6,2), (2,16,24,12,27), 10),
  ((7,1,10,18,2), (2,16,19,20,24), 8),
  ((7,1,26,10,2), (2,16,19,24,12), 9),
  ((11,1,6,18,2), (2,16,20,19,24), 1),
  ((19,1,6,10,2), (2,16,20,24,19), 1),
  ((27,1,6,10,2), (2,16,20,24,11), 0),
  ((15,1,6,18,2), (2,16,20,7,24), 1),
  ((23,1,6,10,2), (2,16,20,24,7), 1),
  ((31,1,6,10,2), (2,16,20,24,31), 0),
  ((11,1,22,6,2), (2,16,24,19,12), 1),
  ((19,1,14,6,2), (2,16,24,12,19), 1),
  ((27,1,14,6,2), (2,16,24,12,31), 0),
  ((15,1,22,6,2), (2,16,24,11,12), 1),
  ((23,1,14,6,2), (2,16,24,12,11), 1)
]

lemma cert_u0_3_ok_a : (cert_u0_3.take 91).all checkCertEntry = true := by decide
lemma cert_u0_3_ok_b : (cert_u0_3.drop 91).all checkCertEntry = true := by decide
lemma cert_u0_3_ok : cert_u0_3.all checkCertEntry = true := by
  rw [← List.take_append_drop 91 cert_u0_3, List.all_append, cert_u0_3_ok_a, cert_u0_3_ok_b]; rfl
def wits_u0_3 : List (Nat × Nat) := [
  (0,0), (0,1), (0,2), (1,0), (1,1), (1,2), (0,3), (0,4), (0,5), (0,6), (1,6), (0,7), (0,8), (0,9), (0,10),
  (1,9), (1,8), (1,10), (0,11), (1,11), (0,12), (0,13), (0,14), (0,15), (0,16), (0,17), (0,18), (0,19), (0,20), (0,21),
  (0,22), (0,23), (0,24), (0,25), (0,26), (0,27), (0,28), (0,29), (0,30), (0,31), (0,32), (0,33), (0,34), (0,35), (0,36),
  (0,37), (0,38), (0,39), (0,40), (0,41), (0,42), (0,43), (0,44), (0,45), (0,46), (0,47), (0,48), (0,49), (0,50), (0,51),
  (0,52), (0,53), (0,54), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19), (1,20), (1,21), (1,22), (1,23), (1,24),
  (1,25), (1,26), (1,27), (1,28), (1,29), (1,30), (1,31), (1,32), (1,33), (1,34), (1,35), (1,36), (1,37), (1,38), (1,39),
  (1,40), (1,41), (1,42), (1,43), (1,44), (1,45), (1,46), (1,47), (1,48), (1,49), (1,50), (1,51), (1,52), (1,53), (1,54),
  (0,55), (0,56), (0,57), (0,58), (0,59), (0,60), (0,61), (0,62), (0,63), (0,64), (0,65), (0,66), (0,67), (0,68), (0,69),
  (0,70), (0,71), (0,72), (0,73), (0,74), (0,75), (0,76), (0,77), (0,78), (0,79), (0,80), (0,81), (1,79), (1,80), (1,81),
  (0,82), (0,83), (1,83), (0,84), (0,85), (1,85), (0,86), (0,87), (0,88), (1,86), (1,88), (1,87), (0,89), (1,89), (0,90),
  (0,91), (0,92), (0,93), (0,94), (0,95), (0,96), (1,91), (1,92), (1,93), (1,94), (1,95), (1,96), (0,97), (0,98), (0,99),
  (0,100), (0,101), (1,101), (0,102), (1,102), (0,103), (0,104), (0,105), (0,106), (0,107), (0,108), (0,109), (1,104), (1,105), (1,106),
  (1,107), (1,108), (1,109), (0,110), (0,111), (0,112), (0,113), (0,114), (1,114), (0,115), (0,116), (0,117), (0,118), (0,119), (0,120),
  (0,121), (0,122), (0,123), (0,124), (0,125), (0,126), (0,127), (0,128), (0,129), (0,130), (0,131), (0,132), (0,133), (0,134), (0,135),
  (0,136), (0,137), (0,138), (0,139), (0,140), (0,141), (0,142), (0,143), (0,144), (0,145), (0,146), (0,147), (0,148), (0,149), (0,150),
  (0,151), (0,152), (0,153), (0,154), (0,155), (0,156), (1,116), (1,115), (1,117), (1,124), (1,125), (1,126), (1,127), (1,128), (1,129),
  (1,118), (1,119), (1,120), (1,121), (1,122), (1,123), (1,130), (1,131), (1,132), (1,133), (1,135), (1,134), (1,137), (1,136), (1,138),
  (1,145), (1,146), (1,147), (1,148), (1,149), (1,150), (1,139), (1,140), (1,141), (1,142), (1,143), (1,144), (1,151), (1,152), (1,153),
  (1,154), (1,156), (1,155), (0,157), (1,157), (0,158), (0,159), (0,160), (0,161), (0,162), (0,163), (0,164), (1,159), (1,160), (1,161),
  (1,162), (1,163), (1,164), (0,165), (0,166), (0,167), (0,168), (0,169), (1,169), (0,170), (1,170), (0,171), (0,172), (0,173), (0,174),
  (0,175), (0,176), (0,177), (1,172), (1,173), (1,174), (1,175), (1,176), (1,177), (0,178), (0,179), (0,180), (0,181), (0,182), (1,182)
]
set_option maxRecDepth 4096 in
lemma cover_u0_3_ok : checkU0CoverWit 3 cert_u0_3 wits_u0_3 = true := by decide

def cert_u0_7 : List CertEntry := [
  ((3,5,1,8,16), (4,5,6,8,16), 13),
  ((3,5,1,16,8), (4,5,6,16,8), 13),
  ((3,5,1,24,8), (4,5,6,16,24), 13),
  ((3,9,1,4,16), (4,5,8,6,16), 4),
  ((3,17,1,4,8), (4,5,8,16,6), 0),
  ((3,25,1,4,8), (4,5,8,16,22), 2),
  ((3,13,1,4,16), (4,5,8,14,16), 5),
  ((3,21,1,4,8), (4,5,8,16,14), 0),
  ((3,29,1,4,8), (4,5,8,16,30), 2),
  ((3,9,1,16,4), (4,5,16,6,8), 4),
  ((3,17,1,8,4), (4,5,16,8,6), 0),
  ((3,25,1,8,4), (4,5,16,8,14), 2),
  ((3,13,1,16,4), (4,5,16,22,8), 5),
  ((3,21,1,8,4), (4,5,16,8,22), 0),
  ((3,29,1,8,4), (4,5,16,8,30), 6),
  ((3,9,1,20,4), (4,5,16,6,24), 12),
  ((3,17,1,12,4), (4,5,16,24,6), 0),
  ((3,25,1,12,4), (4,5,16,24,30), 15),
  ((3,13,1,20,4), (4,5,16,22,24), 4),
  ((3,21,1,12,4), (4,5,16,24,22), 0),
  ((3,29,1,12,4), (4,5,16,24,14), 6),
  ((5,9,1,2,16), (4,8,5,6,16), 3),
  ((5,17,1,2,8), (4,8,5,16,6), 8),
  ((5,25,1,2,8), (4,8,5,16,22), 8),
  ((9,17,1,2,4), (4,8,16,5,6), 2),
  ((13,17,1,2,4), (4,8,16,21,6), 12),
  ((21,9,1,2,4), (4,8,16,6,21), 12),
  ((7,9,1,2,16), (4,8,13,6,16), 8),
  ((7,17,1,2,8), (4,8,13,16,6), 2),
  ((7,25,1,2,8), (4,8,13,16,22), 8),
  ((11,5,1,2,16), (4,8,6,13,16), 12),
  ((19,5,1,2,8), (4,8,6,16,13), 2),
  ((27,5,1,2,8), (4,8,6,16,29), 2),
  ((11,17,1,2,4), (4,8,16,13,6), 3),
  ((19,9,1,2,4), (4,8,16,6,13), 2),
  ((15,17,1,2,4), (4,8,16,29,6), 3),
  ((23,9,1,2,4), (4,8,16,6,29), 15),
  ((11,21,1,2,4), (4,8,16,13,22), 3),
  ((19,13,1,2,4), (4,8,16,22,13), 5),
  ((27,13,1,2,4), (4,8,16,22,27), 1),
  ((5,9,1,16,2), (4,16,5,6,8), 3),
  ((5,17,1,8,2), (4,16,5,8,6), 8),
  ((5,25,1,8,2), (4,16,5,8,14), 0),
  ((9,17,1,4,2), (4,16,8,5,6), 2),
  ((13,17,1,4,2), (4,16,8,13,6), 4),
  ((21,9,1,4,2), (4,16,8,6,13), 2),
  ((7,9,1,16,2), (4,16,21,6,8), 14),
  ((7,17,1,8,2), (4,16,21,8,6), 2),
  ((7,25,1,8,2), (4,16,21,8,14), 0),
  ((11,5,1,16,2), (4,16,6,21,8), 9),
  ((19,5,1,8,2), (4,16,6,8,21), 2),
  ((27,5,1,8,2), (4,16,6,8,29), 0),
  ((11,17,1,4,2), (4,16,8,21,6), 2),
  ((19,9,1,4,2), (4,16,8,6,21), 1),
  ((15,17,1,4,2), (4,16,8,29,6), 4),
  ((23,9,1,4,2), (4,16,8,6,29), 1),
  ((11,21,1,4,2), (4,16,8,21,14), 2),
  ((19,13,1,4,2), (4,16,8,14,21), 1),
  ((27,13,1,4,2), (4,16,8,14,27), 4),
  ((5,9,1,18,2), (4,16,5,6,24), 19),
  ((5,17,1,10,2), (4,16,5,24,6), 2),
  ((5,25,1,10,2), (4,16,5,24,30), 0),
  ((9,17,1,6,2), (4,16,24,5,6), 2),
  ((13,17,1,6,2), (4,16,24,29,6), 4),
  ((21,9,1,6,2), (4,16,24,6,29), 2),
  ((7,9,1,18,2), (4,16,21,6,24), 3),
  ((7,17,1,10,2), (4,16,21,24,6), 8),
  ((7,25,1,10,2), (4,16,21,24,30), 0),
  ((11,5,1,18,2), (4,16,6,21,24), 3),
  ((19,5,1,10,2), (4,16,6,24,21), 8),
  ((27,5,1,10,2), (4,16,6,24,13), 0),
  ((11,17,1,6,2), (4,16,24,21,6), 3),
  ((19,9,1,6,2), (4,16,24,6,21), 1),
  ((15,17,1,6,2), (4,16,24,13,6), 3),
  ((23,9,1,6,2), (4,16,24,6,13), 1),
  ((11,21,1,6,2), (4,16,24,21,30), 3),
  ((19,13,1,6,2), (4,16,24,30,21), 1),
  ((27,13,1,6,2), (4,16,24,30,11), 1)
]

lemma cert_u0_7_ok : cert_u0_7.all checkCertEntry = true := by decide
def wits_u0_7 : List (Nat × Nat) := [
  (0,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (0,14),
  (0,15), (0,16), (0,17), (0,18), (0,19), (0,20), (6,0), (6,1), (6,2), (6,3), (6,4), (6,5), (6,6), (6,7), (6,8),
  (6,9), (6,10), (6,11), (6,12), (6,13), (6,14), (6,15), (6,16), (6,17), (6,18), (6,19), (6,20), (12,0), (12,1), (12,2),
  (12,3), (12,4), (12,5), (12,6), (12,7), (12,8), (12,9), (12,10), (12,11), (12,12), (12,13), (12,14), (12,15), (12,16), (12,17),
  (12,18), (12,19), (12,20), (0,21), (0,22), (0,23), (6,21), (6,22), (6,23), (12,21), (12,22), (12,23), (0,24), (6,24), (12,24),
  (0,25), (0,26), (2,26), (6,26), (6,25), (8,26), (12,26), (14,26), (12,25), (0,27), (0,28), (0,29), (0,30), (0,31), (0,32),
  (2,30), (2,31), (2,32), (0,33), (0,34), (2,34), (0,35), (0,36), (2,36), (0,37), (0,38), (0,39), (2,37), (2,39), (2,38),
  (6,30), (6,31), (6,32), (6,27), (6,28), (6,29), (8,30), (8,31), (8,32), (6,34), (6,33), (8,34), (6,38), (6,37), (6,39),
  (6,36), (6,35), (8,36), (8,39), (8,37), (8,38), (12,30), (12,31), (12,32), (14,30), (14,31), (14,32), (12,27), (12,28), (12,29),
  (12,34), (14,34), (12,33), (12,38), (12,39), (12,37), (14,39), (14,38), (14,37), (12,36), (14,36), (12,35), (0,40), (0,41), (0,42),
  (6,40), (6,41), (6,42), (12,40), (12,41), (12,42), (0,43), (6,43), (12,43), (0,44), (0,45), (2,45), (6,45), (6,44), (8,45),
  (12,45), (14,45), (12,44), (0,46), (0,47), (0,48), (0,49), (0,50), (0,51), (2,49), (2,50), (2,51), (0,52), (0,53), (2,53),
  (0,54), (0,55), (2,55), (0,56), (0,57), (0,58), (2,56), (2,58), (2,57), (6,49), (6,50), (6,51), (6,46), (6,47), (6,48),
  (8,49), (8,50), (8,51), (6,53), (6,52), (8,53), (6,57), (6,56), (6,58), (6,55), (6,54), (8,55), (8,58), (8,56), (8,57),
  (12,49), (12,50), (12,51), (14,49), (14,50), (14,51), (12,46), (12,47), (12,48), (12,53), (14,53), (12,52), (12,57), (12,58), (12,56),
  (14,58), (14,57), (14,56), (12,55), (14,55), (12,54), (0,59), (0,60), (0,61), (6,59), (6,60), (6,61), (12,59), (12,60), (12,61),
  (0,62), (6,62), (12,62), (0,63), (0,64), (2,64), (6,64), (6,63), (8,64), (12,64), (14,64), (12,63), (0,65), (0,66), (0,67),
  (0,68), (0,69), (0,70), (2,68), (2,69), (2,70), (0,71), (0,72), (2,72), (0,73), (0,74), (2,74), (0,75), (0,76), (0,77),
  (2,75), (2,77), (2,76), (6,68), (6,69), (6,70), (6,65), (6,66), (6,67), (8,68), (8,69), (8,70), (6,72), (6,71), (8,72),
  (6,76), (6,75), (6,77), (6,74), (6,73), (8,74), (8,77), (8,75), (8,76), (12,68), (12,69), (12,70), (14,68), (14,69), (14,70),
  (12,65), (12,66), (12,67), (12,72), (14,72), (12,71), (12,76), (12,77), (12,75), (14,77), (14,76), (14,75), (12,74), (14,74), (12,73)
]
set_option maxRecDepth 4096 in
lemma cover_u0_7_ok : checkU0CoverWit 7 cert_u0_7 wits_u0_7 = true := by decide

def cert_u0_15 : List CertEntry := [
  ((3,5,9,1,16), (8,9,10,12,16), 3),
  ((3,5,17,1,8), (8,9,10,16,12), 0),
  ((3,5,25,1,8), (8,9,10,16,28), 8),
  ((3,9,17,1,4), (8,9,16,10,12), 0),
  ((3,13,17,1,4), (8,9,16,26,12), 0),
  ((3,21,9,1,4), (8,9,16,12,26), 0),
  ((7,3,9,1,16), (8,10,3,12,16), 4),
  ((7,3,17,1,8), (8,10,3,16,12), 0),
  ((7,3,25,1,8), (8,10,3,16,28), 2),
  ((15,3,5,1,16), (8,10,12,15,16), 9),
  ((23,3,5,1,8), (8,10,12,16,15), 6),
  ((31,3,5,1,8), (8,10,12,16,31), 6),
  ((11,3,17,1,4), (8,10,16,3,12), 0),
  ((27,3,9,1,4), (8,10,16,12,15), 1),
  ((15,3,17,1,4), (8,10,16,19,12), 0),
  ((23,3,9,1,4), (8,10,16,12,19), 0),
  ((31,3,9,1,4), (8,10,16,12,31), 1),
  ((15,3,21,1,4), (8,10,16,19,28), 0),
  ((31,3,13,1,4), (8,10,16,28,15), 1),
  ((5,9,17,1,2), (8,16,9,10,12), 3),
  ((13,5,17,1,2), (8,16,10,3,12), 3),
  ((29,5,9,1,2), (8,16,10,12,15), 3),
  ((7,9,17,1,2), (8,16,25,10,12), 2),
  ((11,5,17,1,2), (8,16,10,25,12), 2),
  ((19,5,9,1,2), (8,16,10,12,25), 2),
  ((15,5,17,1,2), (8,16,10,19,12), 7),
  ((23,5,9,1,2), (8,16,10,12,19), 2),
  ((31,5,9,1,2), (8,16,10,12,31), 2),
  ((7,11,17,1,2), (8,16,25,26,12), 8),
  ((7,19,9,1,2), (8,16,25,12,26), 3),
  ((15,7,17,1,2), (8,16,26,3,12), 8),
  ((31,7,9,1,2), (8,16,26,12,15), 1),
  ((15,19,5,1,2), (8,16,12,21,26), 3),
  ((31,11,5,1,2), (8,16,12,26,15), 3)
]

lemma cert_u0_15_ok : cert_u0_15.all checkCertEntry = true := by decide
def wits_u0_15 : List (Nat × Nat) := [
  (0,0), (0,1), (0,2), (2,0), (2,1), (2,2), (4,0), (4,1), (4,2), (0,3), (2,3), (4,3), (0,4), (0,5), (1,5),
  (2,5), (2,4), (3,5), (4,5), (5,5), (4,4), (6,0), (6,1), (6,2), (8,0), (8,1), (8,2), (10,0), (10,1), (10,2),
  (6,3), (8,3), (10,3), (6,4), (6,5), (7,5), (8,5), (8,4), (9,5), (10,5), (11,5), (10,4), (0,6), (0,7), (0,8),
  (16,6), (16,7), (16,8), (0,9), (0,10), (0,11), (0,12), (16,12), (0,13), (0,14), (0,15), (0,16), (16,15), (16,14), (16,16),
  (0,17), (16,17), (0,18), (12,0), (12,1), (12,2), (14,0), (14,1), (14,2), (16,0), (16,1), (16,2), (12,3), (14,3), (16,3),
  (12,4), (12,5), (13,5), (14,5), (14,4), (15,5), (16,5), (17,5), (16,4), (2,6), (2,7), (2,8), (10,6), (10,7), (10,8),
  (2,9), (2,10), (2,11), (2,12), (10,12), (2,13), (2,14), (2,15), (2,16), (10,15), (10,14), (10,16), (2,17), (10,17), (2,18),
  (4,6), (4,7), (4,8), (8,6), (8,7), (8,8), (4,9), (4,10), (4,11), (4,12), (8,12), (4,13), (4,14), (4,15), (4,16),
  (8,15), (8,14), (8,16), (4,17), (8,17), (4,18), (18,0), (18,1), (18,2), (20,0), (20,1), (20,2), (22,0), (22,1), (22,2),
  (18,3), (20,3), (22,3), (18,4), (18,5), (19,5), (20,5), (20,4), (21,5), (22,5), (23,5), (22,4), (0,19), (2,19), (4,19),
  (6,19), (8,19), (10,19), (0,20), (16,20), (0,21), (12,19), (14,19), (16,19), (2,20), (10,20), (2,21), (4,20), (8,20), (4,21),
  (18,19), (20,19), (22,19), (0,22), (2,22), (4,22), (0,23), (0,24), (1,24), (0,25), (0,26), (0,27), (2,23), (2,24), (3,24),
  (2,25), (2,26), (2,27), (4,25), (4,26), (4,27), (4,23), (4,24), (5,24), (6,23), (6,24), (7,24), (6,22), (8,22), (10,22),
  (6,25), (6,26), (6,27), (8,24), (8,23), (9,24), (10,26), (10,25), (10,27), (8,26), (8,25), (8,27), (10,24), (10,23), (11,24),
  (0,28), (0,29), (1,29), (6,28), (6,29), (7,29), (0,30), (16,30), (0,31), (16,29), (17,29), (16,28), (0,32), (7,32), (0,33),
  (1,32), (6,32), (1,33), (22,29), (23,29), (22,28), (12,24), (12,23), (13,24), (14,24), (14,23), (15,24), (16,26), (16,25), (16,27),
  (12,22), (14,22), (16,22), (12,25), (12,26), (12,27), (14,26), (14,25), (14,27), (16,24), (17,24), (16,23), (2,29), (2,28), (3,29),
  (10,29), (11,29), (10,28), (2,32), (13,32), (2,33), (12,28), (12,29), (13,29), (2,30), (10,30), (2,31), (3,32), (11,32), (3,33),
  (20,29), (20,28), (21,29), (4,29), (5,29), (4,28), (8,29), (8,28), (9,29), (4,32), (15,32), (4,33), (14,29), (14,28), (15,29),
  (5,32), (9,32), (5,33), (4,30), (8,30), (4,31), (18,28), (18,29), (19,29), (18,24), (19,24), (18,23), (20,24), (21,24), (20,23),
  (22,26), (22,25), (22,27), (22,24), (23,24), (22,23), (20,26), (20,25), (20,27), (18,25), (18,26), (18,27), (18,22), (20,22), (22,22)
]
set_option maxRecDepth 4096 in
lemma cover_u0_15_ok : checkU0CoverWit 15 cert_u0_15 wits_u0_15 = true := by decide

def cert_u0_16 : List CertEntry := [
  ((2,4,8,16,1), (16,1,2,4,8), 13),
  ((2,4,24,8,1), (16,1,2,8,12), 2),
  ((2,12,4,16,1), (16,1,4,6,8), 7),
  ((2,20,4,8,1), (16,1,4,8,6), 2),
  ((2,28,4,8,1), (16,1,4,8,14), 2),
  ((2,12,20,4,1), (16,1,8,10,12), 5),
  ((6,2,8,16,1), (16,2,3,4,8), 11),
  ((6,2,24,8,1), (16,2,3,8,12), 2),
  ((10,2,4,16,1), (16,2,4,3,8), 7),
  ((18,2,4,8,1), (16,2,4,8,3), 2),
  ((26,2,4,8,1), (16,2,4,8,11), 2),
  ((14,2,4,16,1), (16,2,4,7,8), 7),
  ((22,2,4,8,1), (16,2,4,8,7), 2),
  ((30,2,4,8,1), (16,2,4,8,15), 2),
  ((10,2,20,4,1), (16,2,8,3,12), 2),
  ((18,2,12,4,1), (16,2,8,12,3), 7),
  ((26,2,12,4,1), (16,2,8,12,15), 2),
  ((14,2,20,4,1), (16,2,8,11,12), 5),
  ((22,2,12,4,1), (16,2,8,12,11), 5),
  ((6,10,2,16,1), (16,4,5,6,8), 7),
  ((6,18,2,8,1), (16,4,5,8,6), 1),
  ((6,26,2,8,1), (16,4,5,8,14), 14),
  ((10,18,2,4,1), (16,4,8,5,6), 9),
  ((14,18,2,4,1), (16,4,8,13,6), 7),
  ((22,10,2,4,1), (16,4,8,6,13), 2),
  ((6,10,18,2,1), (16,8,9,10,12), 1),
  ((14,6,18,2,1), (16,8,10,3,12), 1),
  ((30,6,10,2,1), (16,8,10,12,15), 2)
]

lemma cert_u0_16_ok : cert_u0_16.all checkCertEntry = true := by decide
def wits_u0_16 : List (Nat × Nat) := [
  (0,0), (1,0), (0,1), (2,0), (3,0), (2,1), (0,2), (0,3), (0,4), (4,0), (5,0), (4,1), (1,2), (1,3), (1,4),
  (3,3), (3,2), (3,4), (0,5), (2,5), (4,5), (6,0), (7,0), (6,1), (8,0), (9,0), (8,1), (6,2), (6,3), (6,4),
  (10,0), (11,0), (10,1), (7,2), (7,3), (7,4), (9,3), (9,2), (9,4), (6,5), (8,5), (10,5), (0,6), (1,6), (0,7),
  (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (0,14), (0,15), (0,16),
  (0,17), (0,18), (1,18), (12,0), (13,0), (12,1), (14,0), (15,0), (14,1), (12,2), (12,3), (12,4), (16,0), (17,0), (16,1),
  (13,2), (13,3), (13,4), (15,3), (15,2), (15,4), (12,5), (14,5), (16,5), (2,6), (3,6), (2,7), (2,8), (2,9), (2,10),
  (2,11), (2,12), (2,13), (3,8), (3,9), (3,10), (3,11), (3,12), (3,13), (2,14), (2,15), (2,16), (2,17), (2,18), (3,18),
  (8,8), (8,9), (8,10), (8,6), (9,6), (8,7), (8,11), (8,12), (8,13), (9,9), (9,8), (9,10), (8,15), (8,14), (8,16),
  (9,12), (9,11), (9,13), (8,18), (8,17), (9,18), (0,19), (0,20), (0,21), (6,19), (6,20), (6,21), (12,19), (12,20), (12,21),
  (0,22), (6,22), (12,22), (0,23), (0,24), (2,24), (6,24), (6,23), (8,24), (12,24), (14,24), (12,23), (18,0), (19,0), (18,1),
  (20,0), (21,0), (20,1), (18,2), (18,3), (18,4), (22,0), (23,0), (22,1), (19,2), (19,3), (19,4), (21,3), (21,2), (21,4),
  (18,5), (20,5), (22,5), (4,6), (5,6), (4,7), (4,8), (4,9), (4,10), (4,11), (4,12), (4,13), (5,8), (5,9), (5,10),
  (5,11), (5,12), (5,13), (4,14), (4,15), (4,16), (4,17), (4,18), (5,18), (10,8), (10,9), (10,10), (10,6), (11,6), (10,7),
  (10,11), (10,12), (10,13), (11,9), (11,8), (11,10), (10,15), (10,14), (10,16), (11,12), (11,11), (11,13), (10,18), (10,17), (11,18),
  (1,19), (1,20), (1,21), (7,19), (7,20), (7,21), (18,19), (18,20), (18,21), (1,22), (7,22), (18,22), (1,23), (1,24), (4,24),
  (7,24), (7,23), (10,24), (18,24), (20,24), (18,23), (16,9), (16,8), (16,10), (17,9), (17,8), (17,10), (16,15), (16,14), (16,16),
  (16,6), (17,6), (16,7), (16,11), (16,12), (16,13), (17,12), (17,11), (17,13), (16,18), (17,18), (16,17), (3,20), (3,19), (3,21),
  (3,22), (13,22), (19,22), (3,23), (3,24), (5,24), (13,19), (13,20), (13,21), (19,19), (19,20), (19,21), (13,24), (13,23), (16,24),
  (19,24), (19,23), (22,24), (9,22), (15,22), (21,22), (9,20), (9,19), (9,21), (9,23), (9,24), (11,24), (15,20), (15,19), (15,21),
  (15,23), (15,24), (17,24), (21,20), (21,19), (21,21), (21,23), (21,24), (23,24), (0,25), (2,25), (4,25), (6,25), (8,25), (10,25),
  (0,26), (16,26), (0,27), (12,25), (14,25), (16,25), (2,26), (10,26), (2,27), (4,26), (8,26), (4,27), (18,25), (20,25), (22,25)
]
set_option maxRecDepth 4096 in
lemma cover_u0_16_ok : checkU0CoverWit 16 cert_u0_16 wits_u0_16 = true := by decide

def cert_u0_17 : List CertEntry := [
  ((3,4,8,16,1), (16,17,2,4,8), 16),
  ((3,4,24,8,1), (16,17,2,8,12), 2),
  ((3,12,4,16,1), (16,17,4,6,8), 12),
  ((3,20,4,8,1), (16,17,4,8,6), 2),
  ((3,28,4,8,1), (16,17,4,8,14), 2),
  ((3,12,20,4,1), (16,17,8,10,12), 6),
  ((5,2,8,16,1), (16,2,17,4,8), 8),
  ((5,2,24,8,1), (16,2,17,8,12), 2),
  ((9,2,4,16,1), (16,2,4,17,8), 3),
  ((17,2,4,8,1), (16,2,4,8,17), 0),
  ((25,2,4,8,1), (16,2,4,8,25), 2),
  ((13,2,4,16,1), (16,2,4,21,8), 3),
  ((21,2,4,8,1), (16,2,4,8,21), 0),
  ((29,2,4,8,1), (16,2,4,8,29), 2),
  ((9,2,20,4,1), (16,2,8,17,12), 3),
  ((17,2,12,4,1), (16,2,8,12,17), 0),
  ((25,2,12,4,1), (16,2,8,12,29), 2),
  ((13,2,20,4,1), (16,2,8,25,12), 3),
  ((21,2,12,4,1), (16,2,8,12,25), 0),
  ((7,2,8,16,1), (16,2,19,4,8), 17),
  ((7,2,24,8,1), (16,2,19,8,12), 2),
  ((11,2,4,16,1), (16,2,4,19,8), 4),
  ((19,2,4,8,1), (16,2,4,8,19), 0),
  ((27,2,4,8,1), (16,2,4,8,27), 2),
  ((15,2,4,16,1), (16,2,4,23,8), 12),
  ((23,2,4,8,1), (16,2,4,8,23), 0),
  ((31,2,4,8,1), (16,2,4,8,31), 2),
  ((11,2,20,4,1), (16,2,8,19,12), 2),
  ((19,2,12,4,1), (16,2,8,12,19), 0),
  ((27,2,12,4,1), (16,2,8,12,31), 2),
  ((15,2,20,4,1), (16,2,8,27,12), 4),
  ((23,2,12,4,1), (16,2,8,12,27), 0),
  ((5,10,2,16,1), (16,4,17,6,8), 12),
  ((5,18,2,8,1), (16,4,17,8,6), 2),
  ((5,26,2,8,1), (16,4,17,8,14), 1),
  ((9,6,2,16,1), (16,4,6,17,8), 4),
  ((17,6,2,8,1), (16,4,6,8,17), 0),
  ((25,6,2,8,1), (16,4,6,8,25), 2),
  ((13,6,2,16,1), (16,4,6,23,8), 12),
  ((21,6,2,8,1), (16,4,6,8,23), 0),
  ((29,6,2,8,1), (16,4,6,8,31), 2),
  ((9,18,2,4,1), (16,4,8,17,6), 4),
  ((17,10,2,4,1), (16,4,8,6,17), 0),
  ((25,10,2,4,1), (16,4,8,6,23), 2),
  ((13,18,2,4,1), (16,4,8,25,6), 15),
  ((21,10,2,4,1), (16,4,8,6,25), 0),
  ((29,10,2,4,1), (16,4,8,6,31), 2),
  ((9,22,2,4,1), (16,4,8,17,14), 6),
  ((17,14,2,4,1), (16,4,8,14,17), 0),
  ((25,14,2,4,1), (16,4,8,14,31), 6),
  ((13,22,2,4,1), (16,4,8,25,14), 4),
  ((21,14,2,4,1), (16,4,8,14,25), 0),
  ((29,14,2,4,1), (16,4,8,14,23), 6),
  ((7,10,2,16,1), (16,4,21,6,8), 8),
  ((7,18,2,8,1), (16,4,21,8,6), 1),
  ((7,26,2,8,1), (16,4,21,8,14), 1),
  ((11,6,2,16,1), (16,4,6,21,8), 4),
  ((19,6,2,8,1), (16,4,6,8,21), 0),
  ((27,6,2,8,1), (16,4,6,8,29), 2),
  ((11,18,2,4,1), (16,4,8,21,6), 3),
  ((19,10,2,4,1), (16,4,8,6,21), 0),
  ((15,18,2,4,1), (16,4,8,29,6), 3),
  ((23,10,2,4,1), (16,4,8,6,29), 0),
  ((11,22,2,4,1), (16,4,8,21,14), 3),
  ((19,14,2,4,1), (16,4,8,14,21), 0),
  ((27,14,2,4,1), (16,4,8,14,27), 6),
  ((5,10,18,2,1), (16,8,17,10,12), 9),
  ((9,6,18,2,1), (16,8,10,17,12), 1),
  ((17,6,10,2,1), (16,8,10,12,17), 0),
  ((25,6,10,2,1), (16,8,10,12,29), 2),
  ((13,6,18,2,1), (16,8,10,27,12), 1),
  ((21,6,10,2,1), (16,8,10,12,27), 0),
  ((7,10,18,2,1), (16,8,25,10,12), 1),
  ((11,6,18,2,1), (16,8,10,25,12), 1),
  ((19,6,10,2,1), (16,8,10,12,25), 0),
  ((15,6,18,2,1), (16,8,10,19,12), 1),
  ((23,6,10,2,1), (16,8,10,12,19), 0),
  ((31,6,10,2,1), (16,8,10,12,31), 2)
]

lemma cert_u0_17_ok : cert_u0_17.all checkCertEntry = true := by decide
def wits_u0_17 : List (Nat × Nat) := [
  (0,0), (1,0), (0,1), (2,0), (3,0), (2,1), (0,2), (0,3), (0,4), (4,0), (5,0), (4,1), (1,2), (1,3), (1,4),
  (3,3), (3,2), (3,4), (0,5), (2,5), (4,5), (0,6), (1,6), (0,7), (0,8), (0,9), (0,10), (0,11), (0,12), (0,13),
  (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (0,14), (0,15), (0,16), (0,17), (0,18), (1,18), (0,19), (1,19), (0,20),
  (0,21), (0,22), (0,23), (0,24), (0,25), (0,26), (1,21), (1,22), (1,23), (1,24), (1,25), (1,26), (0,27), (0,28), (0,29),
  (0,30), (0,31), (1,31), (2,6), (3,6), (2,7), (2,8), (2,9), (2,10), (2,11), (2,12), (2,13), (3,8), (3,9), (3,10),
  (3,11), (3,12), (3,13), (2,14), (2,15), (2,16), (2,17), (2,18), (3,18), (2,19), (3,19), (2,20), (2,21), (2,22), (2,23),
  (2,24), (2,25), (2,26), (3,21), (3,22), (3,23), (3,24), (3,25), (3,26), (2,27), (2,28), (2,29), (2,30), (2,31), (3,31),
  (0,32), (0,33), (0,34), (0,35), (0,36), (0,37), (0,38), (0,39), (0,40), (0,41), (0,42), (0,43), (0,44), (0,45), (0,46),
  (0,47), (0,48), (0,49), (0,50), (0,51), (0,52), (0,53), (0,54), (0,55), (0,56), (0,57), (0,58), (2,56), (2,57), (2,58),
  (0,59), (0,60), (2,60), (0,61), (0,62), (2,62), (0,63), (0,64), (0,65), (2,63), (2,65), (2,64), (4,6), (5,6), (4,7),
  (4,8), (4,9), (4,10), (4,11), (4,12), (4,13), (5,8), (5,9), (5,10), (5,11), (5,12), (5,13), (4,14), (4,15), (4,16),
  (4,17), (4,18), (5,18), (4,19), (5,19), (4,20), (4,21), (4,22), (4,23), (4,24), (4,25), (4,26), (5,21), (5,22), (5,23),
  (5,24), (5,25), (5,26), (4,27), (4,28), (4,29), (4,30), (4,31), (5,31), (1,32), (1,33), (1,34), (1,35), (1,36), (1,37),
  (1,38), (1,39), (1,40), (1,41), (1,42), (1,43), (1,44), (1,45), (1,46), (1,47), (1,48), (1,49), (1,50), (1,51), (1,52),
  (1,53), (1,54), (1,55), (1,56), (1,57), (1,58), (4,56), (4,57), (4,58), (1,59), (1,60), (4,60), (1,61), (1,62), (4,62),
  (1,63), (1,64), (1,65), (4,63), (4,65), (4,64), (3,33), (3,32), (3,34), (3,41), (3,42), (3,43), (3,44), (3,45), (3,46),
  (3,35), (3,36), (3,37), (3,38), (3,39), (3,40), (3,47), (3,48), (3,49), (3,50), (3,52), (3,51), (3,54), (3,53), (3,55),
  (3,59), (3,60), (5,60), (3,61), (3,62), (5,62), (3,56), (3,57), (3,58), (5,56), (5,57), (5,58), (3,63), (3,64), (3,65),
  (5,63), (5,64), (5,65), (0,66), (2,66), (4,66), (0,67), (0,68), (0,69), (0,70), (0,71), (1,71), (2,67), (2,68), (2,69),
  (2,70), (2,71), (3,71), (4,67), (4,68), (4,69), (4,70), (4,71), (5,71), (0,72), (2,72), (4,72), (0,73), (0,74), (1,74),
  (0,75), (0,76), (0,77), (2,73), (2,74), (3,74), (2,75), (2,76), (2,77), (4,75), (4,76), (4,77), (4,73), (4,74), (5,74)
]
set_option maxRecDepth 4096 in
lemma cover_u0_17_ok : checkU0CoverWit 17 cert_u0_17 wits_u0_17 = true := by decide

def cert_u0_19 : List CertEntry := [
  ((3,5,8,16,1), (16,17,18,4,8), 8),
  ((3,5,24,8,1), (16,17,18,8,12), 2),
  ((3,9,4,16,1), (16,17,4,18,8), 3),
  ((3,17,4,8,1), (16,17,4,8,18), 0),
  ((3,25,4,8,1), (16,17,4,8,26), 0),
  ((3,13,4,16,1), (16,17,4,22,8), 3),
  ((3,21,4,8,1), (16,17,4,8,22), 0),
  ((3,29,4,8,1), (16,17,4,8,30), 0),
  ((3,9,20,4,1), (16,17,8,18,12), 3),
  ((3,17,12,4,1), (16,17,8,12,18), 0),
  ((3,25,12,4,1), (16,17,8,12,30), 0),
  ((3,13,20,4,1), (16,17,8,26,12), 3),
  ((3,21,12,4,1), (16,17,8,12,26), 0),
  ((7,3,8,16,1), (16,18,3,4,8), 13),
  ((7,3,24,8,1), (16,18,3,8,12), 2),
  ((11,3,4,16,1), (16,18,4,3,8), 4),
  ((19,3,4,8,1), (16,18,4,8,3), 0),
  ((27,3,4,8,1), (16,18,4,8,11), 0),
  ((15,3,4,16,1), (16,18,4,7,8), 4),
  ((23,3,4,8,1), (16,18,4,8,7), 0),
  ((31,3,4,8,1), (16,18,4,8,15), 0),
  ((11,3,20,4,1), (16,18,8,3,12), 2),
  ((19,3,12,4,1), (16,18,8,12,3), 0),
  ((27,3,12,4,1), (16,18,8,12,15), 0),
  ((15,3,20,4,1), (16,18,8,11,12), 5),
  ((23,3,12,4,1), (16,18,8,12,11), 0),
  ((5,9,2,16,1), (16,4,17,18,8), 3),
  ((5,17,2,8,1), (16,4,17,8,18), 0),
  ((5,25,2,8,1), (16,4,17,8,26), 2),
  ((13,5,2,16,1), (16,4,18,3,8), 3),
  ((21,5,2,8,1), (16,4,18,8,3), 8),
  ((29,5,2,8,1), (16,4,18,8,11), 2),
  ((9,17,2,4,1), (16,4,8,17,18), 0),
  ((25,9,2,4,1), (16,4,8,18,3), 3),
  ((13,17,2,4,1), (16,4,8,25,18), 0),
  ((21,9,2,4,1), (16,4,8,18,25), 0),
  ((29,9,2,4,1), (16,4,8,18,11), 3),
  ((13,21,2,4,1), (16,4,8,25,26), 0),
  ((29,13,2,4,1), (16,4,8,26,3), 3),
  ((7,9,2,16,1), (16,4,21,18,8), 4),
  ((7,17,2,8,1), (16,4,21,8,18), 0),
  ((7,25,2,8,1), (16,4,21,8,26), 8),
  ((11,5,2,16,1), (16,4,18,21,8), 3),
  ((19,5,2,8,1), (16,4,18,8,21), 0),
  ((27,5,2,8,1), (16,4,18,8,29), 1),
  ((15,5,2,16,1), (16,4,18,7,8), 3),
  ((23,5,2,8,1), (16,4,18,8,7), 2),
  ((31,5,2,8,1), (16,4,18,8,15), 1),
  ((11,17,2,4,1), (16,4,8,21,18), 0),
  ((19,9,2,4,1), (16,4,8,18,21), 0),
  ((27,9,2,4,1), (16,4,8,18,7), 4),
  ((15,17,2,4,1), (16,4,8,29,18), 0),
  ((23,9,2,4,1), (16,4,8,18,29), 0),
  ((31,9,2,4,1), (16,4,8,18,15), 6),
  ((11,21,2,4,1), (16,4,8,21,26), 0),
  ((19,13,2,4,1), (16,4,8,26,21), 0),
  ((27,13,2,4,1), (16,4,8,26,15), 5),
  ((15,21,2,4,1), (16,4,8,29,26), 0),
  ((23,13,2,4,1), (16,4,8,26,29), 0),
  ((31,13,2,4,1), (16,4,8,26,7), 4),
  ((7,11,2,16,1), (16,4,21,22,8), 3),
  ((7,19,2,8,1), (16,4,21,8,22), 0),
  ((7,27,2,8,1), (16,4,21,8,30), 1),
  ((15,7,2,16,1), (16,4,22,3,8), 8),
  ((23,7,2,8,1), (16,4,22,8,3), 1),
  ((31,7,2,8,1), (16,4,22,8,11), 1),
  ((11,19,2,4,1), (16,4,8,21,22), 0),
  ((27,11,2,4,1), (16,4,8,22,3), 3),
  ((15,19,2,4,1), (16,4,8,29,22), 0),
  ((23,11,2,4,1), (16,4,8,22,29), 0),
  ((31,11,2,4,1), (16,4,8,22,11), 3),
  ((15,23,2,4,1), (16,4,8,29,30), 0),
  ((31,15,2,4,1), (16,4,8,30,3), 3),
  ((5,9,18,2,1), (16,8,17,18,12), 4),
  ((5,17,10,2,1), (16,8,17,12,18), 0),
  ((5,25,10,2,1), (16,8,17,12,30), 1),
  ((13,5,18,2,1), (16,8,18,3,12), 10),
  ((21,5,10,2,1), (16,8,18,12,3), 2),
  ((29,5,10,2,1), (16,8,18,12,15), 1),
  ((9,17,6,2,1), (16,8,12,17,18), 0),
  ((25,9,6,2,1), (16,8,12,18,3), 4),
  ((13,17,6,2,1), (16,8,12,29,18), 0),
  ((21,9,6,2,1), (16,8,12,18,29), 0),
  ((29,9,6,2,1), (16,8,12,18,15), 6),
  ((13,21,6,2,1), (16,8,12,29,30), 0),
  ((29,13,6,2,1), (16,8,12,30,3), 4),
  ((7,9,18,2,1), (16,8,25,18,12), 1),
  ((7,17,10,2,1), (16,8,25,12,18), 0),
  ((7,25,10,2,1), (16,8,25,12,30), 1),
  ((11,5,18,2,1), (16,8,18,25,12), 4),
  ((19,5,10,2,1), (16,8,18,12,25), 0),
  ((15,5,18,2,1), (16,8,18,11,12), 10),
  ((23,5,10,2,1), (16,8,18,12,11), 2),
  ((11,17,6,2,1), (16,8,12,25,18), 0),
  ((19,9,6,2,1), (16,8,12,18,25), 0),
  ((27,9,6,2,1), (16,8,12,18,11), 4),
  ((11,21,6,2,1), (16,8,12,25,30), 0),
  ((19,13,6,2,1), (16,8,12,30,25), 0),
  ((27,13,6,2,1), (16,8,12,30,7), 5),
  ((7,11,18,2,1), (16,8,25,26,12), 1),
  ((7,19,10,2,1), (16,8,25,12,26), 0),
  ((15,7,18,2,1), (16,8,26,3,12), 1),
  ((23,7,10,2,1), (16,8,26,12,3), 1),
  ((31,7,10,2,1), (16,8,26,12,15), 8),
  ((11,19,6,2,1), (16,8,12,25,26), 0),
  ((27,11,6,2,1), (16,8,12,26,3), 4),
  ((15,19,6,2,1), (16,8,12,21,26), 0),
  ((31,11,6,2,1), (16,8,12,26,15), 2)
]

lemma cert_u0_19_ok : cert_u0_19.all checkCertEntry = true := by decide
def wits_u0_19 : List (Nat × Nat) := [
  (0,0), (1,0), (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7),
  (0,8), (0,9), (0,10), (0,11), (0,12), (1,12), (6,0), (7,0), (6,1), (6,2), (6,3), (6,4), (6,5), (6,6), (6,7),
  (7,2), (7,3), (7,4), (7,5), (7,6), (7,7), (6,8), (6,9), (6,10), (6,11), (6,12), (7,12), (0,13), (1,13), (0,14),
  (0,15), (0,16), (0,17), (0,18), (0,19), (0,20), (1,15), (1,16), (1,17), (1,18), (1,19), (1,20), (0,21), (0,22), (0,23),
  (0,24), (0,25), (1,25), (0,26), (0,27), (0,28), (6,26), (6,27), (6,28), (0,29), (0,30), (0,31), (0,32), (6,32), (0,33),
  (0,34), (0,35), (0,36), (6,35), (6,34), (6,36), (0,37), (6,37), (0,38), (0,39), (0,40), (0,41), (0,42), (0,43), (0,44),
  (0,45), (0,46), (0,47), (0,48), (0,49), (0,50), (0,51), (0,52), (0,53), (0,54), (0,55), (0,56), (0,57), (0,58), (0,59),
  (6,42), (6,43), (6,44), (6,39), (6,40), (6,41), (6,45), (6,46), (6,47), (6,49), (6,48), (6,50), (6,55), (6,54), (6,56),
  (6,52), (6,51), (6,53), (6,58), (6,57), (6,59), (0,60), (0,61), (0,62), (6,60), (6,61), (6,62), (0,63), (0,64), (0,65),
  (0,66), (6,66), (0,67), (0,68), (0,69), (0,70), (6,69), (6,68), (6,70), (0,71), (6,71), (0,72), (1,26), (1,27), (1,28),
  (7,26), (7,27), (7,28), (1,29), (1,30), (1,31), (1,32), (7,32), (1,33), (1,34), (1,35), (1,36), (7,35), (7,34), (7,36),
  (1,37), (7,37), (1,38), (1,39), (1,40), (1,41), (1,42), (1,43), (1,44), (1,45), (1,46), (1,47), (1,48), (1,49), (1,50),
  (1,51), (1,52), (1,53), (1,54), (1,55), (1,56), (1,57), (1,58), (1,59), (7,42), (7,43), (7,44), (7,39), (7,40), (7,41),
  (7,45), (7,46), (7,47), (7,49), (7,48), (7,50), (7,55), (7,54), (7,56), (7,52), (7,51), (7,53), (7,58), (7,57), (7,59),
  (1,60), (1,61), (1,62), (7,60), (7,61), (7,62), (1,63), (1,64), (1,65), (1,66), (7,66), (1,67), (1,68), (1,69), (1,70),
  (7,69), (7,68), (7,70), (1,71), (7,71), (1,72), (0,73), (0,74), (0,75), (6,73), (6,74), (6,75), (0,76), (0,77), (0,78),
  (0,79), (6,79), (0,80), (0,81), (0,82), (0,83), (6,82), (6,81), (6,83), (0,84), (6,84), (0,85), (0,86), (0,87), (0,88),
  (0,89), (0,90), (1,90), (0,91), (0,92), (1,92), (0,93), (0,94), (0,95), (1,93), (1,94), (1,95), (0,96), (0,97), (0,98),
  (1,96), (1,97), (1,98), (6,89), (6,90), (7,90), (6,86), (6,87), (6,88), (6,91), (6,92), (7,92), (6,94), (6,93), (6,95),
  (6,97), (6,96), (6,98), (7,94), (7,93), (7,95), (7,97), (7,96), (7,98), (0,99), (0,100), (1,100), (6,99), (6,100), (7,100),
  (0,101), (0,102), (0,103), (0,104), (6,104), (0,105), (0,106), (7,106), (0,107), (1,106), (6,106), (1,107), (1,104), (7,104), (1,105)
]
set_option maxRecDepth 4096 in
lemma cover_u0_19_ok : checkU0CoverWit 19 cert_u0_19 wits_u0_19 = true := by decide

def cert_u0_23 : List CertEntry := [
  ((3,5,9,16,1), (16,17,18,20,8), 3),
  ((3,5,17,8,1), (16,17,18,8,20), 0),
  ((3,5,25,8,1), (16,17,18,8,28), 0),
  ((3,13,5,16,1), (16,17,20,6,8), 3),
  ((3,21,5,8,1), (16,17,20,8,6), 8),
  ((3,29,5,8,1), (16,17,20,8,14), 0),
  ((3,9,17,4,1), (16,17,8,18,20), 0),
  ((3,25,9,4,1), (16,17,8,20,6), 3),
  ((3,13,17,4,1), (16,17,8,26,20), 0),
  ((3,21,9,4,1), (16,17,8,20,26), 0),
  ((3,29,9,4,1), (16,17,8,20,14), 3),
  ((3,13,21,4,1), (16,17,8,26,28), 0),
  ((3,29,13,4,1), (16,17,8,28,6), 3),
  ((7,3,9,16,1), (16,18,3,20,8), 4),
  ((7,3,17,8,1), (16,18,3,8,20), 0),
  ((7,3,25,8,1), (16,18,3,8,28), 0),
  ((11,3,5,16,1), (16,18,20,3,8), 4),
  ((19,3,5,8,1), (16,18,20,8,3), 0),
  ((27,3,5,8,1), (16,18,20,8,11), 0),
  ((15,3,5,16,1), (16,18,20,23,8), 7),
  ((23,3,5,8,1), (16,18,20,8,23), 2),
  ((31,3,5,8,1), (16,18,20,8,31), 0),
  ((11,3,17,4,1), (16,18,8,3,20), 0),
  ((19,3,9,4,1), (16,18,8,20,3), 0),
  ((27,3,9,4,1), (16,18,8,20,23), 4),
  ((15,3,17,4,1), (16,18,8,11,20), 0),
  ((23,3,9,4,1), (16,18,8,20,11), 0),
  ((31,3,9,4,1), (16,18,8,20,31), 6),
  ((11,3,21,4,1), (16,18,8,3,28), 0),
  ((19,3,13,4,1), (16,18,8,28,3), 0),
  ((27,3,13,4,1), (16,18,8,28,31), 4),
  ((15,3,21,4,1), (16,18,8,11,28), 0),
  ((23,3,13,4,1), (16,18,8,28,11), 0),
  ((31,3,13,4,1), (16,18,8,28,23), 6),
  ((7,11,3,16,1), (16,20,5,6,8), 4),
  ((7,19,3,8,1), (16,20,5,8,6), 0),
  ((7,27,3,8,1), (16,20,5,8,14), 0),
  ((11,19,3,4,1), (16,20,8,5,6), 0),
  ((15,19,3,4,1), (16,20,8,13,6), 0),
  ((23,11,3,4,1), (16,20,8,6,13), 0),
  ((5,9,17,2,1), (16,8,17,18,20), 0),
  ((5,25,9,2,1), (16,8,17,20,6), 3),
  ((13,5,17,2,1), (16,8,18,3,20), 0),
  ((21,5,9,2,1), (16,8,18,20,3), 3),
  ((29,5,9,2,1), (16,8,18,20,23), 3),
  ((13,21,5,2,1), (16,8,20,5,6), 3),
  ((7,9,17,2,1), (16,8,25,18,20), 0),
  ((7,25,9,2,1), (16,8,25,20,6), 4),
  ((11,5,17,2,1), (16,8,18,25,20), 0),
  ((19,5,9,2,1), (16,8,18,20,25), 0),
  ((27,5,9,2,1), (16,8,18,20,13), 1),
  ((15,5,17,2,1), (16,8,18,11,20), 0),
  ((23,5,9,2,1), (16,8,18,20,11), 6),
  ((31,5,9,2,1), (16,8,18,20,31), 1),
  ((11,21,5,2,1), (16,8,20,25,6), 3),
  ((19,13,5,2,1), (16,8,20,6,25), 0),
  ((27,13,5,2,1), (16,8,20,6,31), 1),
  ((15,21,5,2,1), (16,8,20,13,6), 3),
  ((23,13,5,2,1), (16,8,20,6,13), 5),
  ((7,11,17,2,1), (16,8,25,26,20), 0),
  ((7,19,9,2,1), (16,8,25,20,26), 0),
  ((7,27,9,2,1), (16,8,25,20,14), 1),
  ((15,7,17,2,1), (16,8,26,3,20), 0),
  ((23,7,9,2,1), (16,8,26,20,3), 1),
  ((31,7,9,2,1), (16,8,26,20,23), 1),
  ((11,19,5,2,1), (16,8,20,25,26), 0),
  ((27,11,5,2,1), (16,8,20,26,3), 4),
  ((15,19,5,2,1), (16,8,20,13,26), 0),
  ((23,11,5,2,1), (16,8,20,26,13), 6),
  ((31,11,5,2,1), (16,8,20,26,23), 6),
  ((15,23,5,2,1), (16,8,20,13,14), 5),
  ((31,15,5,2,1), (16,8,20,14,3), 5),
  ((7,11,19,2,1), (16,8,25,26,28), 0),
  ((7,27,11,2,1), (16,8,25,28,6), 3),
  ((15,7,19,2,1), (16,8,26,3,28), 0),
  ((23,7,11,2,1), (16,8,26,28,3), 1),
  ((31,7,11,2,1), (16,8,26,28,31), 3),
  ((15,23,7,2,1), (16,8,28,5,6), 1)
]

lemma cert_u0_23_ok : cert_u0_23.all checkCertEntry = true := by decide
def wits_u0_23 : List (Nat × Nat) := [
  (0,0), (0,1), (0,2), (2,0), (2,1), (2,2), (0,3), (0,4), (0,5), (0,6), (2,6), (0,7), (0,8), (0,9), (0,10),
  (2,9), (2,8), (2,10), (0,11), (2,11), (0,12), (6,0), (6,1), (6,2), (8,0), (8,1), (8,2), (6,3), (6,4), (6,5),
  (6,6), (8,6), (6,7), (6,8), (6,9), (6,10), (8,9), (8,8), (8,10), (6,11), (8,11), (6,12), (0,13), (0,14), (0,15),
  (0,16), (0,17), (0,18), (0,19), (0,20), (0,21), (0,22), (0,23), (0,24), (0,25), (0,26), (0,27), (0,28), (0,29), (0,30),
  (0,31), (0,32), (0,33), (12,0), (12,1), (12,2), (14,0), (14,1), (14,2), (12,3), (12,4), (12,5), (12,6), (14,6), (12,7),
  (12,8), (12,9), (12,10), (14,9), (14,8), (14,10), (12,11), (14,11), (12,12), (2,13), (2,14), (2,15), (2,16), (2,17), (2,18),
  (2,19), (2,20), (2,21), (2,22), (2,23), (2,24), (2,25), (2,26), (2,27), (2,28), (2,29), (2,30), (2,31), (2,32), (2,33),
  (8,16), (8,17), (8,18), (8,13), (8,14), (8,15), (8,19), (8,20), (8,21), (8,23), (8,22), (8,24), (8,29), (8,28), (8,30),
  (8,26), (8,25), (8,27), (8,32), (8,31), (8,33), (0,34), (0,35), (0,36), (6,34), (6,35), (6,36), (12,34), (12,35), (12,36),
  (0,37), (6,37), (12,37), (0,38), (0,39), (2,39), (6,39), (6,38), (8,39), (12,39), (14,39), (12,38), (0,40), (2,40), (0,41),
  (6,40), (8,40), (6,41), (0,42), (0,43), (0,44), (12,40), (14,40), (12,41), (2,42), (2,43), (2,44), (8,43), (8,42), (8,44),
  (0,45), (6,45), (12,45), (0,46), (2,46), (0,47), (0,48), (0,49), (0,50), (0,51), (0,52), (0,53), (2,48), (2,49), (2,50),
  (2,51), (2,52), (2,53), (0,54), (0,55), (0,56), (0,57), (0,58), (2,58), (6,48), (6,49), (6,50), (6,46), (8,46), (6,47),
  (6,51), (6,52), (6,53), (8,49), (8,48), (8,50), (6,55), (6,54), (6,56), (8,52), (8,51), (8,53), (6,58), (6,57), (8,58),
  (0,59), (0,60), (0,61), (6,59), (6,60), (6,61), (0,62), (0,63), (0,64), (0,65), (6,65), (0,66), (0,67), (0,68), (0,69),
  (6,68), (6,67), (6,69), (0,70), (6,70), (0,71), (12,49), (12,48), (12,50), (14,49), (14,48), (14,50), (12,55), (12,54), (12,56),
  (12,46), (14,46), (12,47), (12,51), (12,52), (12,53), (14,52), (14,51), (14,53), (12,58), (14,58), (12,57), (2,60), (2,59), (2,61),
  (2,65), (12,65), (2,66), (2,67), (2,68), (2,69), (12,59), (12,60), (12,61), (2,62), (2,63), (2,64), (12,68), (12,67), (12,69),
  (2,70), (2,71), (12,70), (8,65), (14,65), (8,66), (8,60), (8,59), (8,61), (8,67), (8,68), (8,69), (14,60), (14,59), (14,61),
  (14,67), (14,68), (14,69), (8,63), (8,62), (8,64), (8,71), (8,70), (14,70), (0,72), (2,72), (0,73), (6,72), (8,72), (6,73),
  (0,74), (0,75), (0,76), (12,72), (14,72), (12,73), (2,74), (2,75), (2,76), (8,75), (8,74), (8,76), (0,77), (6,77), (12,77)
]
set_option maxRecDepth 4096 in
lemma cover_u0_23_ok : checkU0CoverWit 23 cert_u0_23 wits_u0_23 = true := by decide

def cert_u0_31 : List CertEntry := [
  ((3,5,9,17,1), (16,17,18,20,24), 0),
  ((3,5,25,9,1), (16,17,18,24,12), 3),
  ((3,13,5,17,1), (16,17,20,6,24), 0),
  ((3,21,5,9,1), (16,17,20,24,6), 3),
  ((3,29,5,9,1), (16,17,20,24,30), 3),
  ((3,13,21,5,1), (16,17,24,10,12), 3),
  ((7,3,9,17,1), (16,18,3,20,24), 0),
  ((7,3,25,9,1), (16,18,3,24,12), 4),
  ((11,3,5,17,1), (16,18,20,3,24), 0),
  ((19,3,5,9,1), (16,18,20,24,3), 0),
  ((27,3,5,9,1), (16,18,20,24,27), 1),
  ((15,3,5,17,1), (16,18,20,23,24), 0),
  ((23,3,5,9,1), (16,18,20,24,23), 6),
  ((31,3,5,9,1), (16,18,20,24,15), 1),
  ((11,3,21,5,1), (16,18,24,3,12), 2),
  ((19,3,13,5,1), (16,18,24,12,3), 0),
  ((27,3,13,5,1), (16,18,24,12,15), 1),
  ((15,3,21,5,1), (16,18,24,27,12), 12),
  ((23,3,13,5,1), (16,18,24,12,27), 15),
  ((7,11,3,17,1), (16,20,5,6,24), 0),
  ((7,19,3,9,1), (16,20,5,24,6), 0),
  ((7,27,3,9,1), (16,20,5,24,30), 4),
  ((11,19,3,5,1), (16,20,24,5,6), 0),
  ((15,19,3,5,1), (16,20,24,29,6), 0),
  ((23,11,3,5,1), (16,20,24,6,29), 2),
  ((7,11,19,3,1), (16,24,9,10,12), 0),
  ((15,7,19,3,1), (16,24,10,3,12), 0),
  ((31,7,11,3,1), (16,24,10,12,15), 3)
]

lemma cert_u0_31_ok : cert_u0_31.all checkCertEntry = true := by decide
def wits_u0_31 : List (Nat × Nat) := [
  (0,0), (1,0), (0,1), (2,0), (3,0), (2,1), (0,2), (0,3), (0,4), (4,0), (5,0), (4,1), (1,2), (1,3), (1,4),
  (3,3), (3,2), (3,4), (0,5), (2,5), (4,5), (6,0), (7,0), (6,1), (8,0), (9,0), (8,1), (6,2), (6,3), (6,4),
  (10,0), (11,0), (10,1), (7,2), (7,3), (7,4), (9,3), (9,2), (9,4), (6,5), (8,5), (10,5), (0,6), (1,6), (0,7),
  (0,8), (0,9), (0,10), (0,11), (0,12), (0,13), (1,8), (1,9), (1,10), (1,11), (1,12), (1,13), (0,14), (0,15), (0,16),
  (0,17), (0,18), (1,18), (12,0), (13,0), (12,1), (14,0), (15,0), (14,1), (12,2), (12,3), (12,4), (16,0), (17,0), (16,1),
  (13,2), (13,3), (13,4), (15,3), (15,2), (15,4), (12,5), (14,5), (16,5), (2,6), (3,6), (2,7), (2,8), (2,9), (2,10),
  (2,11), (2,12), (2,13), (3,8), (3,9), (3,10), (3,11), (3,12), (3,13), (2,14), (2,15), (2,16), (2,17), (2,18), (3,18),
  (8,8), (8,9), (8,10), (8,6), (9,6), (8,7), (8,11), (8,12), (8,13), (9,9), (9,8), (9,10), (8,15), (8,14), (8,16),
  (9,12), (9,11), (9,13), (8,18), (8,17), (9,18), (0,19), (0,20), (0,21), (6,19), (6,20), (6,21), (12,19), (12,20), (12,21),
  (0,22), (6,22), (12,22), (0,23), (0,24), (2,24), (6,24), (6,23), (8,24), (12,24), (14,24), (12,23), (18,0), (19,0), (18,1),
  (20,0), (21,0), (20,1), (18,2), (18,3), (18,4), (22,0), (23,0), (22,1), (19,2), (19,3), (19,4), (21,3), (21,2), (21,4),
  (18,5), (20,5), (22,5), (4,6), (5,6), (4,7), (4,8), (4,9), (4,10), (4,11), (4,12), (4,13), (5,8), (5,9), (5,10),
  (5,11), (5,12), (5,13), (4,14), (4,15), (4,16), (4,17), (4,18), (5,18), (10,8), (10,9), (10,10), (10,6), (11,6), (10,7),
  (10,11), (10,12), (10,13), (11,9), (11,8), (11,10), (10,15), (10,14), (10,16), (11,12), (11,11), (11,13), (10,18), (10,17), (11,18),
  (1,19), (1,20), (1,21), (7,19), (7,20), (7,21), (18,19), (18,20), (18,21), (1,22), (7,22), (18,22), (1,23), (1,24), (4,24),
  (7,24), (7,23), (10,24), (18,24), (20,24), (18,23), (16,9), (16,8), (16,10), (17,9), (17,8), (17,10), (16,15), (16,14), (16,16),
  (16,6), (17,6), (16,7), (16,11), (16,12), (16,13), (17,12), (17,11), (17,13), (16,18), (17,18), (16,17), (3,20), (3,19), (3,21),
  (3,22), (13,22), (19,22), (3,23), (3,24), (5,24), (13,19), (13,20), (13,21), (19,19), (19,20), (19,21), (13,24), (13,23), (16,24),
  (19,24), (19,23), (22,24), (9,22), (15,22), (21,22), (9,20), (9,19), (9,21), (9,23), (9,24), (11,24), (15,20), (15,19), (15,21),
  (15,23), (15,24), (17,24), (21,20), (21,19), (21,21), (21,23), (21,24), (23,24), (0,25), (2,25), (4,25), (6,25), (8,25), (10,25),
  (0,26), (16,26), (0,27), (12,25), (14,25), (16,25), (2,26), (10,26), (2,27), (4,26), (8,26), (4,27), (18,25), (20,25), (22,25)
]
set_option maxRecDepth 4096 in
lemma cover_u0_31_ok : checkU0CoverWit 31 cert_u0_31 wits_u0_31 = true := by decide

def allCerts : List CertEntry :=
  cert_u0_1 ++ cert_u0_3 ++ cert_u0_7 ++ cert_u0_15 ++ cert_u0_16 ++
  cert_u0_17 ++ cert_u0_19 ++ cert_u0_23 ++ cert_u0_31

lemma allCerts_ok : allCerts.all checkCertEntry = true := by
  simp only [allCerts, List.all_append, cert_u0_1_ok, cert_u0_3_ok, cert_u0_7_ok,
    cert_u0_15_ok, cert_u0_16_ok, cert_u0_17_ok, cert_u0_19_ok, cert_u0_23_ok, cert_u0_31_ok,
    Bool.and_self]

def u0Reps : List (Fin 32) := [1, 3, 7, 15, 16, 17, 19, 23, 31]

lemma align_v0_check :
    (List.finRange 32).all (fun v => v == 0 || s4Tuples.any fun t => u0Reps.contains (perm32Tup t v)) = true := by
  decide

lemma cover_all_u0 (u0 u1 u2 u3 : Fin 32) (hu0 : u0 ∈ u0Reps)
    (h1 : isCanon1 u0 u1 = true) (h2 : isCanon2 u0 u1 u2 = true) (h3 : isCanon3 u0 u1 u2 u3 = true) :
    ∃ t ∈ s4Tuples, ∃ e ∈ allCerts, pinvCoversFlag e.2.1 t u0 u1 u2 u3 = true := by
  have hcov : ∃ certs : List CertEntry, ∃ wits : List (Nat × Nat),
      (∀ e ∈ certs, e ∈ allCerts) ∧ checkU0CoverWit u0 certs wits = true := by
    simp only [u0Reps, List.mem_cons, List.not_mem_nil, or_false] at hu0
    rcases hu0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨cert_u0_1, wits_u0_1, fun e he => by simp [allCerts, he], cover_u0_1_ok⟩
    · exact ⟨cert_u0_3, wits_u0_3, fun e he => by simp [allCerts, he], cover_u0_3_ok⟩
    · exact ⟨cert_u0_7, wits_u0_7, fun e he => by simp [allCerts, he], cover_u0_7_ok⟩
    · exact ⟨cert_u0_15, wits_u0_15, fun e he => by simp [allCerts, he], cover_u0_15_ok⟩
    · exact ⟨cert_u0_16, wits_u0_16, fun e he => by simp [allCerts, he], cover_u0_16_ok⟩
    · exact ⟨cert_u0_17, wits_u0_17, fun e he => by simp [allCerts, he], cover_u0_17_ok⟩
    · exact ⟨cert_u0_19, wits_u0_19, fun e he => by simp [allCerts, he], cover_u0_19_ok⟩
    · exact ⟨cert_u0_23, wits_u0_23, fun e he => by simp [allCerts, he], cover_u0_23_ok⟩
    · exact ⟨cert_u0_31, wits_u0_31, fun e he => by simp [allCerts, he], cover_u0_31_ok⟩
  rcases hcov with ⟨certs, wits, hsub, hchk⟩
  rcases checkCoverWitLoop_sound u0 s4Tuples.toArray certs.toArray (canonTriples u0) wits hchk
      u1 u2 u3 (mem_canonTriples u0 u1 u2 u3 h1 h2 h3) with ⟨t, ht, e, he, hpinv⟩
  change t ∈ s4Tuples at ht
  change e ∈ certs at he
  exact ⟨t, ht, e, hsub e he, hpinv⟩

/-! ### Helper: Upper-Triangular Inverse & Flag Canonicalization Over `ZMod 2` -/

/-- Any invertible upper-triangular matrix over a field has an upper-triangular inverse. -/
lemma upperTriangular_inv {k : Type*} [Field k] {n : ℕ}
    (B Binv : Matrix (Fin n) (Fin n) k) (hBB : B * Binv = 1) (_hBB' : Binv * B = 1)
    (hB_up : ∀ i j : Fin n, j < i → B i j = 0) :
    ∀ i j : Fin n, j < i → Binv i j = 0 := by
  have hdiag : ∀ i : Fin n, B i i ≠ 0 := by
    intro i h0
    have hdet : B.det = 0 := by
      rw [Matrix.det_of_isUpperTriangular (fun a b hab => hB_up a b hab)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    have h1 : B.det * Binv.det = 1 := by rw [← Matrix.det_mul, hBB, Matrix.det_one]
    rw [hdet, zero_mul] at h1; exact zero_ne_one h1
  -- Descending induction on `i` (i.e. induction on `n - 1 - i.val`)
  suffices ∀ d : ℕ, ∀ i j : Fin n, n - 1 - i.val = d → j < i → Binv i j = 0 by
    intro i j hij; exact this (n - 1 - i.val) i j rfl hij
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd hij
    have hmul := congrFun (congrFun hBB i) j
    simp only [Matrix.mul_apply, Matrix.one_apply, ne_of_gt hij, ↓reduceIte] at hmul
    rw [Finset.sum_eq_single i] at hmul
    · exact (mul_eq_zero.mp hmul).resolve_left (hdiag i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB_up i k hlt, zero_mul]
      · have hjk : j < k := lt_trans hij hgt
        have hdk : n - 1 - k.val < d := by have : i.val < k.val := hgt; omega
        rw [ih (n - 1 - k.val) hdk k j rfl hjk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Unit upper-triangular `5 × 5` matrix over `ZMod 2` is invertible with upper-triangular inverse. -/
lemma unitUpperTriangular_exists_inv (B : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hdiag : ∀ i : Fin 5, B i i = 1) (hup : ∀ i j : Fin 5, j < i → B i j = 0) :
    ∃ Binv : Matrix (Fin 5) (Fin 5) (ZMod 2),
      B * Binv = 1 ∧ Binv * B = 1 ∧ (∀ i j : Fin 5, j < i → Binv i j = 0) := by
  have hdet : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun a b hab => hup a b hab)]
    exact Finset.prod_eq_one fun i _ => hdiag i
  have hu : IsUnit B.det := by rw [hdet]; exact isUnit_one
  refine ⟨B⁻¹, Matrix.mul_nonsing_inv B hu, Matrix.nonsing_inv_mul B hu,
    upperTriangular_inv B B⁻¹ (Matrix.mul_nonsing_inv B hu) (Matrix.nonsing_inv_mul B hu) hup⟩

/-- Bitwise linear combination `a0*v0 ⊕ a1*v1 ⊕ a2*v2 ⊕ a3*v3` in `Fin 32`. -/
def linComb32 (v0 v1 v2 v3 : Fin 32) (a0 a1 a2 a3 : Bool) : Fin 32 :=
  xor32 (xor32 (xor32 (if a0 then v0 else 0) (if a1 then v1 else 0)) (if a2 then v2 else 0))
    (if a3 then v3 else 0)

lemma getV5_v5OfFin32_xor32 (x y : Fin 32) (i : Fin 5) :
    getV5 (v5OfFin32 (xor32 x y)) i = xor (getV5 (v5OfFin32 x) i) (getV5 (v5OfFin32 y) i) := by
  rw [xor32, v5OfFin32_fin32OfV5]; fin_cases i <;> rfl

lemma getV5_v5OfFin32_ite_zero (b : Bool) (x : Fin 32) (i : Fin 5) :
    getV5 (v5OfFin32 (if b then x else 0)) i = (b && getV5 (v5OfFin32 x) i) := by
  cases b <;> fin_cases i <;> rfl

lemma fin32_ext_getV5 (x y : Fin 32)
    (h : ∀ i : Fin 5, getV5 (v5OfFin32 x) i = getV5 (v5OfFin32 y) i) : x = y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have hv : v5OfFin32 x = v5OfFin32 y := by
    rcases hx : v5OfFin32 x with ⟨x0, x1, x2, x3, x4⟩
    rcases hy : v5OfFin32 y with ⟨y0, y1, y2, y3, y4⟩
    simp only [hx, hy, getV5] at h0 h1 h2 h3 h4
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  rw [← fin32OfV5_v5OfFin32 x, hv, fin32OfV5_v5OfFin32]

lemma getV5_col5_ofMat5 (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) (i j : Fin 5) :
    getV5 (col5 (ofMat5 M) j) i = ofZ5 (M i j) := by
  fin_cases i <;> fin_cases j <;> rfl

lemma linComb32_xor (v0 v1 v2 v3 : Fin 32) (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    xor32 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3) (linComb32 v0 v1 v2 v3 b0 b1 b2 b3) =
      linComb32 v0 v1 v2 v3 (xor a0 b0) (xor a1 b1) (xor a2 b2) (xor a3 b3) := by
  have hadd : ∀ u v w : Bool, xor (u && w) (v && w) = (xor u v && w) := by
    intro u v w; cases u <;> cases v <;> cases w <;> rfl
  apply fin32_ext_getV5; intro i
  simp only [linComb32, getV5_v5OfFin32_xor32, getV5_v5OfFin32_ite_zero, ← hadd, Bool.xor_assoc]
  congr 1
  rw [Bool.xor_left_comm (a3 && getV5 (v5OfFin32 v3) i) (b0 && getV5 (v5OfFin32 v0) i),
      Bool.xor_left_comm (a2 && getV5 (v5OfFin32 v2) i) (b0 && getV5 (v5OfFin32 v0) i),
      Bool.xor_left_comm (a1 && getV5 (v5OfFin32 v1) i) (b0 && getV5 (v5OfFin32 v0) i)]
  congr 1; congr 1
  rw [Bool.xor_left_comm (a3 && getV5 (v5OfFin32 v3) i) (b1 && getV5 (v5OfFin32 v1) i),
      Bool.xor_left_comm (a2 && getV5 (v5OfFin32 v2) i) (b1 && getV5 (v5OfFin32 v1) i)]
  congr 1; congr 1
  rw [Bool.xor_left_comm (a3 && getV5 (v5OfFin32 v3) i) (b2 && getV5 (v5OfFin32 v2) i)]

/-- Pure `Fin 32` flag canonicalization: given 4 linearly independent vectors `(v0, v1, v2, v3)` in `F_2^5`,
there exist 6 upper-triangular coefficients `(c10, c20, c21, c30, c31, c32)` making `(v0, u1, u2, u3)` canonical. -/
lemma fin32_canon_choice (v0 v1 v2 v3 : Fin 32)
    (hlind : ∀ a0 a1 a2 a3 : Bool, (a0 = true ∨ a1 = true ∨ a2 = true ∨ a3 = true) →
      linComb32 v0 v1 v2 v3 a0 a1 a2 a3 ≠ 0) :
    ∃ c10 c20 c21 c30 c31 c32 : Bool,
      let u1 := linComb32 v0 v1 v2 v3 c10 true false false
      let u2 := linComb32 v0 v1 v2 v3 c20 c21 true false
      let u3 := linComb32 v0 v1 v2 v3 c30 c31 c32 true
      isCanon1 v0 u1 = true ∧ isCanon2 v0 u1 u2 = true ∧ isCanon3 v0 u1 u2 u3 = true := by
  have hlin_inj : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
      linComb32 v0 v1 v2 v3 a0 a1 a2 a3 = linComb32 v0 v1 v2 v3 b0 b1 b2 b3 →
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 heq
    have h0 : linComb32 v0 v1 v2 v3 (xor a0 b0) (xor a1 b1) (xor a2 b2) (xor a3 b3) = 0 := by
      rw [← linComb32_xor, heq]
      apply fin32_ext_getV5; intro i
      simp only [getV5_v5OfFin32_xor32, bne_self_eq_false]; fin_cases i <;> rfl
    have hne : ¬ (xor a0 b0 = true ∨ xor a1 b1 = true ∨ xor a2 b2 = true ∨ xor a3 b3 = true) :=
      fun h => hlind _ _ _ _ h h0
    have hbx : ∀ x y : Bool, xor x y ≠ true → x = y := by intro x y; cases x <;> cases y <;> decide
    exact ⟨hbx _ _ (fun h => hne (Or.inl h)),
           hbx _ _ (fun h => hne (Or.inr (Or.inl h))),
           hbx _ _ (fun h => hne (Or.inr (Or.inr (Or.inl h)))),
           hbx _ _ (fun h => hne (Or.inr (Or.inr (Or.inr h))))⟩
  have hv0_eq : v0 = linComb32 v0 v1 v2 v3 true false false false := by
    have h0i : ∀ i : Fin 5, getV5 (v5OfFin32 0) i = false := fun i => by fin_cases i <;> rfl
    apply fin32_ext_getV5; intro i
    simp [linComb32, getV5_v5OfFin32_xor32, h0i]
  have hxor_v0 : ∀ a0 a1 a2 a3 : Bool,
      xor32 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3) v0 =
        linComb32 v0 v1 v2 v3 (xor a0 true) a1 a2 a3 := by
    intro a0 a1 a2 a3
    calc xor32 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3) v0
        = xor32 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3) (linComb32 v0 v1 v2 v3 true false false false) :=
            congrArg (xor32 _) hv0_eq
      _ = linComb32 v0 v1 v2 v3 (xor a0 true) a1 a2 a3 := by rw [linComb32_xor]; simp
  have hxor_v0_left : ∀ a0 a1 a2 a3 : Bool,
      xor32 v0 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3) =
        linComb32 v0 v1 v2 v3 (xor true a0) a1 a2 a3 := by
    intro a0 a1 a2 a3
    calc xor32 v0 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3)
        = xor32 (linComb32 v0 v1 v2 v3 true false false false) (linComb32 v0 v1 v2 v3 a0 a1 a2 a3) :=
            congrArg (fun x => xor32 x _) hv0_eq
      _ = linComb32 v0 v1 v2 v3 (xor true a0) a1 a2 a3 := by rw [linComb32_xor]; simp
  rcases Finite.exists_min (fun a : Bool => (linComb32 v0 v1 v2 v3 a true false false).val) with ⟨c10, hc1⟩
  rcases Finite.exists_min (fun p : Bool × Bool => (linComb32 v0 v1 v2 v3 p.1 p.2 true false).val) with ⟨⟨c20, c21⟩, hc2⟩
  rcases Finite.exists_min (fun p : Bool × Bool × Bool => (linComb32 v0 v1 v2 v3 p.1 p.2.1 p.2.2 true).val) with ⟨⟨c30, c31, c32⟩, hc3⟩
  refine ⟨c10, c20, c21, c30, c31, c32, ?_, ?_, ?_⟩
  · -- isCanon1
    simp only [isCanon1, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨hlind c10 true false false (Or.inr (Or.inl rfl)), ?_⟩
    rw [hxor_v0]
    have hle := hc1 (xor c10 true)
    have hne : linComb32 v0 v1 v2 v3 c10 true false false ≠ linComb32 v0 v1 v2 v3 (xor c10 true) true false false := by
      intro h; have := (hlin_inj _ _ _ _ _ _ _ _ h).1; cases c10 <;> simp at this
    have hnv : (linComb32 v0 v1 v2 v3 c10 true false false).val ≠
        (linComb32 v0 v1 v2 v3 (xor c10 true) true false false).val := fun hv => hne (Fin.ext hv)
    omega
  · -- isCanon2
    have hlt2 : ∀ a0 a1 : Bool, (a0 = true ∨ a1 = true) →
        (linComb32 v0 v1 v2 v3 c20 c21 true false).val <
        (linComb32 v0 v1 v2 v3 (xor c20 a0) (xor c21 a1) true false).val := by
      intro a0 a1 ha
      have hle := hc2 (xor c20 a0, xor c21 a1)
      dsimp only at hle
      have hne : linComb32 v0 v1 v2 v3 c20 c21 true false ≠
          linComb32 v0 v1 v2 v3 (xor c20 a0) (xor c21 a1) true false := by
        intro h; have h' := hlin_inj _ _ _ _ _ _ _ _ h
        rcases ha with rfl | rfl
        · cases c20 <;> simp at h'
        · cases c21 <;> simp at h'
      have hnv : (linComb32 v0 v1 v2 v3 c20 c21 true false).val ≠
          (linComb32 v0 v1 v2 v3 (xor c20 a0) (xor c21 a1) true false).val := fun hv => hne (Fin.ext hv)
      omega
    simp only [isCanon2, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨hlind c20 c21 true false (Or.inr (Or.inr (Or.inl rfl))), ?_⟩, ?_⟩, ?_⟩
    · rw [hxor_v0]; simpa only [Bool.xor_false] using hlt2 true false (Or.inl rfl)
    · rw [linComb32_xor]; simpa only [Bool.xor_false] using hlt2 c10 true (Or.inr rfl)
    · rw [hxor_v0_left, linComb32_xor]; simpa only [Bool.xor_false] using hlt2 (xor true c10) true (Or.inr rfl)
  · -- isCanon3
    have hlt3 : ∀ a0 a1 a2 : Bool, (a0 = true ∨ a1 = true ∨ a2 = true) →
        (linComb32 v0 v1 v2 v3 c30 c31 c32 true).val <
        (linComb32 v0 v1 v2 v3 (xor c30 a0) (xor c31 a1) (xor c32 a2) true).val := by
      intro a0 a1 a2 ha
      have hle := hc3 (xor c30 a0, xor c31 a1, xor c32 a2)
      dsimp only at hle
      have hne : linComb32 v0 v1 v2 v3 c30 c31 c32 true ≠
          linComb32 v0 v1 v2 v3 (xor c30 a0) (xor c31 a1) (xor c32 a2) true := by
        intro h; have h' := hlin_inj _ _ _ _ _ _ _ _ h
        rcases ha with rfl | rfl | rfl
        · cases c30 <;> simp at h'
        · cases c31 <;> simp at h'
        · cases c32 <;> simp at h'
      have hnv : (linComb32 v0 v1 v2 v3 c30 c31 c32 true).val ≠
          (linComb32 v0 v1 v2 v3 (xor c30 a0) (xor c31 a1) (xor c32 a2) true).val := fun hv => hne (Fin.ext hv)
      omega
    simp only [isCanon3, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨hlind c30 c31 c32 true (Or.inr (Or.inr (Or.inr rfl))), ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hxor_v0]; simpa only [Bool.xor_false] using hlt3 true false false (Or.inl rfl)
    · rw [linComb32_xor]; simpa only [Bool.xor_false] using hlt3 c10 true false (Or.inr (Or.inl rfl))
    · rw [linComb32_xor]; simpa only [Bool.xor_false] using hlt3 c20 c21 true (Or.inr (Or.inr rfl))
    · rw [hxor_v0_left, linComb32_xor]; simpa only [Bool.xor_false] using hlt3 (xor true c10) true false (Or.inr (Or.inl rfl))
    · rw [hxor_v0_left, linComb32_xor]; simpa only [Bool.xor_false] using hlt3 (xor true c20) c21 true (Or.inr (Or.inr rfl))
    · rw [linComb32_xor, linComb32_xor]; simpa only [Bool.xor_false, Bool.false_xor] using hlt3 (xor c10 c20) (xor true c21) true (Or.inr (Or.inr rfl))
    · rw [linComb32_xor, hxor_v0_left, linComb32_xor]
      simpa only [Bool.xor_false, Bool.false_xor] using hlt3 (xor true (xor c10 c20)) (xor true c21) true (Or.inr (Or.inr rfl))

def canonB (c10 c20 c21 c30 c31 c32 : Bool) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
    | 0, 1 => toZ5 c10
    | 0, 2 => toZ5 c20 | 1, 2 => toZ5 c21
    | 0, 3 => toZ5 c30 | 1, 3 => toZ5 c31 | 2, 3 => toZ5 c32
    | _, _ => 0

lemma canonB_diag (c10 c20 c21 c30 c31 c32 : Bool) (i : Fin 5) :
    canonB c10 c20 c21 c30 c31 c32 i i = 1 := by
  fin_cases i <;> rfl

lemma canonB_up (c10 c20 c21 c30 c31 c32 : Bool) (i j : Fin 5) (hij : j < i) :
    canonB c10 c20 c21 c30 c31 c32 i j = 0 := by
  have hij' : j.val < i.val := hij
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp at hij'; omega)

/-- Exact column-canonicalization lemma: for any invertible `P` over `ZMod 2` (with `P * Pinv = 1`),
there exists a unit upper-triangular `B` such that `P' = P * B` has the same column 0 and its
first 4 columns `(u0, u1, u2, u3)` satisfy `isCanon1 u0 u1`, `isCanon2 u0 u1 u2`, `isCanon3 u0 u1 u2 u3`. -/
lemma exists_canon_borel (P Pinv : Matrix (Fin 5) (Fin 5) (ZMod 2)) (hPP : P * Pinv = 1) :
    ∃ B Binv : Matrix (Fin 5) (Fin 5) (ZMod 2),
      B * Binv = 1 ∧ Binv * B = 1 ∧
      (∀ i j : Fin 5, j < i → B i j = 0) ∧
      (∀ i j : Fin 5, j < i → Binv i j = 0) ∧
      let P' := ofMat5 (P * B)
      let u0 := fin32OfV5 (col5 P' 0)
      let u1 := fin32OfV5 (col5 P' 1)
      let u2 := fin32OfV5 (col5 P' 2)
      let u3 := fin32OfV5 (col5 P' 3)
      u0 = fin32OfV5 (col5 (ofMat5 P) 0) ∧
      isCanon1 u0 u1 = true ∧ isCanon2 u0 u1 u2 = true ∧ isCanon3 u0 u1 u2 u3 = true := by
  have hcol_lin_indep : ∀ (a0 a1 a2 a3 : ZMod 2),
      (∀ i : Fin 5, a0 * P i 0 + a1 * P i 1 + a2 * P i 2 + a3 * P i 3 = 0) →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    intro a0 a1 a2 a3 h
    have hPinvP : Pinv * P = 1 := by
      have hdet : IsUnit P.det := isUnit_iff_exists_inv.mpr ⟨Pinv.det, by rw [← Matrix.det_mul, hPP, Matrix.det_one]⟩
      have hEq : Pinv = P⁻¹ := by
        calc Pinv = 1 * Pinv := (Matrix.one_mul _).symm
          _ = (P⁻¹ * P) * Pinv := by rw [Matrix.nonsing_inv_mul P hdet]
          _ = P⁻¹ * (P * Pinv) := by rw [Matrix.mul_assoc]
          _ = P⁻¹ := by rw [hPP, Matrix.mul_one]
      rw [hEq, Matrix.nonsing_inv_mul P hdet]
    have hvec : ∀ k : Fin 5, a0 * (Pinv * P) k 0 + a1 * (Pinv * P) k 1 +
        a2 * (Pinv * P) k 2 + a3 * (Pinv * P) k 3 = 0 := by
      intro k
      simp only [Matrix.mul_apply]
      calc a0 * ∑ i : Fin 5, Pinv k i * P i 0 + a1 * ∑ i : Fin 5, Pinv k i * P i 1 +
            a2 * ∑ i : Fin 5, Pinv k i * P i 2 + a3 * ∑ i : Fin 5, Pinv k i * P i 3
          = ∑ i : Fin 5, Pinv k i * (a0 * P i 0 + a1 * P i 1 + a2 * P i 2 + a3 * P i 3) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
    have h0 := hvec 0; have h1 := hvec 1; have h2 := hvec 2; have h3 := hvec 3
    rw [hPinvP] at h0 h1 h2 h3
    simp only [Matrix.one_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  let v0 : Fin 32 := fin32OfV5 (col5 (ofMat5 P) 0)
  let v1 : Fin 32 := fin32OfV5 (col5 (ofMat5 P) 1)
  let v2 : Fin 32 := fin32OfV5 (col5 (ofMat5 P) 2)
  let v3 : Fin 32 := fin32OfV5 (col5 (ofMat5 P) 3)
  have hcol_P : ∀ (j i : Fin 5), toZ5 (getV5 (v5OfFin32 (fin32OfV5 (col5 (ofMat5 P) j))) i) = P i j := by
    intro j i; rw [v5OfFin32_fin32OfV5, getV5_col5_ofMat5, toZ5_ofZ5]
  have htoZ5_lin : ∀ (a0 a1 a2 a3 : Bool) (i : Fin 5),
      toZ5 (getV5 (v5OfFin32 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3)) i) =
        toZ5 a0 * P i 0 + toZ5 a1 * P i 1 + toZ5 a2 * P i 2 + toZ5 a3 * P i 3 := by
    intro a0 a1 a2 a3 i
    simp only [linComb32, getV5_v5OfFin32_xor32, getV5_v5OfFin32_ite_zero, toZ5_xor, toZ5_and,
      v0, v1, v2, v3, hcol_P]
  have hlind : ∀ a0 a1 a2 a3 : Bool, (a0 = true ∨ a1 = true ∨ a2 = true ∨ a3 = true) →
      linComb32 v0 v1 v2 v3 a0 a1 a2 a3 ≠ 0 := by
    intro a0 a1 a2 a3 ha h0
    have hind := hcol_lin_indep (toZ5 a0) (toZ5 a1) (toZ5 a2) (toZ5 a3) fun i => by
      rw [← htoZ5_lin a0 a1 a2 a3 i, h0]; fin_cases i <;> rfl
    rcases ha with rfl | rfl | rfl | rfl
    · exact one_ne_zero hind.1
    · exact one_ne_zero hind.2.1
    · exact one_ne_zero hind.2.2.1
    · exact one_ne_zero hind.2.2.2
  rcases fin32_canon_choice v0 v1 v2 v3 hlind with ⟨c10, c20, c21, c30, c31, c32, hcan1, hcan2, hcan3⟩
  let B := canonB c10 c20 c21 c30 c31 c32
  have hBdiag : ∀ i : Fin 5, B i i = 1 := canonB_diag c10 c20 c21 c30 c31 c32
  have hBup : ∀ i j : Fin 5, j < i → B i j = 0 := canonB_up c10 c20 c21 c30 c31 c32
  rcases unitUpperTriangular_exists_inv B hBdiag hBup with ⟨Binv, hBB, hBB', hBi_up⟩
  refine ⟨B, Binv, hBB, hBB', hBup, hBi_up, ?_⟩
  have hcol_eq_lin : ∀ (j : Fin 5) (a0 a1 a2 a3 : Bool),
      (∀ i : Fin 5, (P * B) i j = toZ5 a0 * P i 0 + toZ5 a1 * P i 1 + toZ5 a2 * P i 2 + toZ5 a3 * P i 3) →
      fin32OfV5 (col5 (ofMat5 (P * B)) j) = linComb32 v0 v1 v2 v3 a0 a1 a2 a3 := by
    intro j a0 a1 a2 a3 hmul
    apply fin32_ext_getV5; intro i
    have htoZ : toZ5 (getV5 (v5OfFin32 (fin32OfV5 (col5 (ofMat5 (P * B)) j))) i) =
        toZ5 (getV5 (v5OfFin32 (linComb32 v0 v1 v2 v3 a0 a1 a2 a3)) i) := by
      rw [v5OfFin32_fin32OfV5, htoZ5_lin]
      rw [getV5_col5_ofMat5, toZ5_ofZ5, hmul i]
    have hinj : ∀ x y : Bool, toZ5 x = toZ5 y → x = y := by intro x y; cases x <;> cases y <;> decide
    exact hinj _ _ htoZ
  have hPB0 : fin32OfV5 (col5 (ofMat5 (P * B)) 0) = v0 := by
    apply congrArg fin32OfV5
    have h : ∀ i : Fin 5, (P * B) i 0 = P i 0 := fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_five, B, canonB]
    simp only [col5, getM5, getV5, ofMat5, h]
  have hPB1 : fin32OfV5 (col5 (ofMat5 (P * B)) 1) = linComb32 v0 v1 v2 v3 c10 true false false :=
    hcol_eq_lin 1 c10 true false false fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_five, B, canonB, toZ5]
  have hPB2 : fin32OfV5 (col5 (ofMat5 (P * B)) 2) = linComb32 v0 v1 v2 v3 c20 c21 true false :=
    hcol_eq_lin 2 c20 c21 true false fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_five, B, canonB, toZ5]
  have hPB3 : fin32OfV5 (col5 (ofMat5 (P * B)) 3) = linComb32 v0 v1 v2 v3 c30 c31 c32 true :=
    hcol_eq_lin 3 c30 c31 c32 true fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_five, B, canonB, toZ5]
  dsimp only; rw [hPB0, hPB1, hPB2, hPB3]
  exact ⟨rfl, hcan1, hcan2, hcan3⟩

/-! ## Section 6: Main Certified Theorems (Proposition 2A at `n = 5`) -/

/-- **Proposition 2A (Mod-2 Obstruction Non-Membership at `n = 5`)**:
For the explicit invertible matrix `A0_5_F2 ∈ GL_5(ZMod 2)` and EVERY invertible
`P, Pinv : Matrix (Fin 5) (Fin 5) (ZMod 2)` with `P * Pinv = 1` (all `9,999,360` matrices),
`deltaN A0_5_F2 P Pinv ∉ LinearMap.range (linMapEff (ZMod 2) 5)`. -/
theorem prop_2A_delta5_not_mem_range (P Pinv : Matrix (Fin 5) (Fin 5) (ZMod 2))
    (hPP : P * Pinv = 1) :
    deltaN A0_5_F2 P Pinv ∉ LinearMap.range (linMapEff (ZMod 2) 5) := by
  intro hmem
  -- Step 1: Align `col0(P)` into one of the 9 canonical `u0Reps` via `σ0 ∈ S_4` (fixing `4`)
  let v0 : Fin 32 := fin32OfV5 (col5 (ofMat5 P) 0)
  have hv0_ne0 : v0 ≠ 0 := by
    intro h0
    have hP0 : ∀ i : Fin 5, P i 0 = 0 := by
      intro i
      have hv : col5 (ofMat5 P) 0 = (false, false, false, false, false) := by
        have h1 : v5OfFin32 v0 = (false, false, false, false, false) := by rw [h0]; rfl
        rwa [v5OfFin32_fin32OfV5] at h1
      have hi := congrArg (fun v => getV5 v i) hv
      have hgi : getV5 (col5 (ofMat5 P) 0) i = ofZ5 (P i 0) := by fin_cases i <;> rfl
      have hfi : getV5 (false, false, false, false, false) i = false := by fin_cases i <;> rfl
      rw [hgi, hfi] at hi
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz (P i 0) with h | h
      · exact h
      · rw [h] at hi; exact absurd hi (by decide)
    have hdet0 : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hP0
    have h1 : P.det * Pinv.det = 1 := by rw [← Matrix.det_mul, hPP, Matrix.det_one]
    rw [hdet0, zero_mul] at h1; exact zero_ne_one h1
  have halign := List.all_eq_true.mp align_v0_check v0 (List.mem_finRange _)
  have hv0B : (v0 == 0) = false := beq_false_of_ne hv0_ne0
  simp only [hv0B, Bool.false_or, List.any_eq_true, List.contains_iff_mem] at halign
  rcases halign with ⟨t0, ht0_mem, hu0_mem⟩
  rcases s4PermOfTup t0 ht0_mem with ⟨σ0, hσ0_4, hσ0_0, hσ0_1, hσ0_2, hσ0_3⟩
  let P1 := permMat (ZMod 2) σ0 * P
  let P1inv := Pinv * permMat (ZMod 2) σ0⁻¹
  have hP1P1i : P1 * P1inv = 1 := by
    calc P1 * P1inv = permMat (ZMod 2) σ0 * (P * Pinv) * permMat (ZMod 2) σ0⁻¹ := by simp only [P1, P1inv, Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, permMat_mul_inv]
  have hmem1 : deltaN A0_5_F2 P1 P1inv ∈ LinearMap.range (linMapEff (ZMod 2) 5) := by
    rw [deltaN_conj_perm σ0 A0_5_F2 P Pinv (A0_5_F2_s4_inv σ0 hσ0_4)]; exact hmem
  -- Step 2: Canonicalize columns of `P1` via unit upper-triangular `B1`
  rcases exists_canon_borel P1 P1inv hP1P1i with ⟨B1, B1inv, hB1, hB1', hB1_up, hB1i_up, hu0_eq, hcan1, hcan2, hcan3⟩
  let P2 := P1 * B1
  let P2inv := B1inv * P1inv
  have hP2P2i : P2 * P2inv = 1 := by
    calc P2 * P2inv = P1 * (B1 * B1inv) * P1inv := by simp only [P2, P2inv, Matrix.mul_assoc]
      _ = 1 := by rw [hB1, Matrix.mul_one, hP1P1i]
  have hmem2 : deltaN A0_5_F2 P2 P2inv ∈ LinearMap.range (linMapEff (ZMod 2) 5) :=
    (mem_range_linMapEff_borel_inv A0_5_F2 P1 P1inv B1 B1inv hB1 hB1' hB1_up hB1i_up).mpr hmem1
  -- Show `col0(P1)` equals `perm32Tup t0 v0`
  have hu0_eq_perm : fin32OfV5 (col5 (ofMat5 P2) 0) = perm32Tup t0 v0 := by
    rw [hu0_eq]
    have hcol_perm : col5 (ofMat5 P1) 0 = permV5Tup t0 (col5 (ofMat5 P) 0) := by
      have hentry : ∀ i : Fin 5, P1 i 0 = P (σ0 i) 0 := by
        intro i; simp only [P1, Matrix.mul_apply, permMat, Matrix.of_apply]
        rw [Finset.sum_eq_single (σ0 i)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hget : ∀ k : Fin 5, getV5 (col5 (ofMat5 P) 0) k = ofZ5 (P k 0) := fun k => by fin_cases k <;> rfl
      have hlast : (col5 (ofMat5 P) 0).2.2.2.2 = ofZ5 (P 4 0) := rfl
      simp only [permV5Tup, hget, hlast]
      simp only [col5, getM5, ofMat5, hentry, hσ0_0, hσ0_1, hσ0_2, hσ0_3, hσ0_4]; rfl
    rw [hcol_perm, perm32Tup, v5OfFin32_fin32OfV5]
  -- Step 3: Look up covering certificate `(t1, (p_rows, pinv_rows, wi))`
  set u0 := fin32OfV5 (col5 (ofMat5 P2) 0)
  set u1 := fin32OfV5 (col5 (ofMat5 P2) 1)
  set u2 := fin32OfV5 (col5 (ofMat5 P2) 2)
  set u3 := fin32OfV5 (col5 (ofMat5 P2) 3)
  have hu0_rep : u0 ∈ u0Reps := hu0_eq_perm ▸ hu0_mem
  rcases cover_all_u0 u0 u1 u2 u3 hu0_rep hcan1 hcan2 hcan3 with ⟨t1, ht1_mem, ⟨p_rows, pinv_rows, wi⟩, he_mem, hcov⟩
  rcases s4PermOfTup t1 ht1_mem with ⟨σ1, hσ1_4, hσ1_0, hσ1_1, hσ1_2, hσ1_3⟩
  have he_ok := List.all_eq_true.mp allCerts_ok (p_rows, pinv_rows, wi) he_mem
  simp only [checkCertEntry, Bool.and_eq_true] at he_ok
  rcases he_ok with ⟨hpinv_id, hwit_true⟩
  let Prep := toMat5 (matOfRows p_rows)
  let Prepinv := toMat5 (matOfRows pinv_rows)
  have hPrep_inv : Prep * Prepinv = 1 := by
    rw [← mul5_toMat5, m5_eq_of_beq hpinv_id, toMat5_id5]
  have hPrep_inv' : Prepinv * Prep = 1 := by
    have hu : IsUnit Prep.det := isUnit_iff_exists_inv.mpr ⟨Prepinv.det, by rw [← Matrix.det_mul, hPrep_inv, Matrix.det_one]⟩
    have hEq : Prepinv = Prep⁻¹ := by
      calc Prepinv = 1 * Prepinv := (Matrix.one_mul _).symm
        _ = (Prep⁻¹ * Prep) * Prepinv := by rw [Matrix.nonsing_inv_mul Prep hu]
        _ = Prep⁻¹ * (Prep * Prepinv) := by rw [Matrix.mul_assoc]
        _ = Prep⁻¹ := by rw [hPrep_inv, Matrix.mul_one]
    rw [hEq, Matrix.nonsing_inv_mul Prep hu]
  -- Step 4: `B2 := Prepinv * (Π(σ1) * P2)` is invertible and upper-triangular!
  let P3 := permMat (ZMod 2) σ1 * P2
  let P3inv := P2inv * permMat (ZMod 2) σ1⁻¹
  have hP3P3i : P3 * P3inv = 1 := by
    calc P3 * P3inv = permMat (ZMod 2) σ1 * (P2 * P2inv) * permMat (ZMod 2) σ1⁻¹ := by simp only [P3, P3inv, Matrix.mul_assoc]
      _ = 1 := by rw [hP2P2i, Matrix.mul_one, permMat_mul_inv]
  have hP3iP3 : P3inv * P3 = 1 := by
    have hu : IsUnit P3.det := isUnit_iff_exists_inv.mpr ⟨P3inv.det, by rw [← Matrix.det_mul, hP3P3i, Matrix.det_one]⟩
    have hEq : P3inv = P3⁻¹ := by
      calc P3inv = 1 * P3inv := (Matrix.one_mul _).symm
        _ = (P3⁻¹ * P3) * P3inv := by rw [Matrix.nonsing_inv_mul P3 hu]
        _ = P3⁻¹ * (P3 * P3inv) := by rw [Matrix.mul_assoc]
        _ = P3⁻¹ := by rw [hP3P3i, Matrix.mul_one]
    rw [hEq, Matrix.nonsing_inv_mul P3 hu]
  let B2 := Prepinv * P3
  let B2inv := P3inv * Prep
  have hB2 : B2 * B2inv = 1 := by
    calc B2 * B2inv = Prepinv * (P3 * P3inv) * Prep := by simp only [B2, B2inv, Matrix.mul_assoc]
      _ = 1 := by rw [hP3P3i, Matrix.mul_one, hPrep_inv']
  have hB2' : B2inv * B2 = 1 := by
    calc B2inv * B2 = P3inv * (Prep * Prepinv) * P3 := by simp only [B2, B2inv, Matrix.mul_assoc]
      _ = 1 := by rw [hPrep_inv, Matrix.mul_one, hP3iP3]
  have hB2_up : ∀ i j : Fin 5, j < i → B2 i j = 0 := by
    intro i j hij
    have hdot_eq : ∀ (r c : Fin 5), B2 r c =
        toZ5 (dot32 (match r.val with | 0 => pinv_rows.1 | 1 => pinv_rows.2.1 | 2 => pinv_rows.2.2.1 | 3 => pinv_rows.2.2.2.1 | _ => pinv_rows.2.2.2.2)
          (perm32Tup t1 (fin32OfV5 (col5 (ofMat5 P2) c)))) := by
      intro r c
      have hP3c : ∀ k : Fin 5, P3 k c = P2 (σ1 k) c := by
        intro k; simp only [P3, Matrix.mul_apply, permMat, Matrix.of_apply]
        rw [Finset.sum_eq_single (σ1 k)]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hget2 : ∀ k : Fin 5, getV5 (col5 (ofMat5 P2) c) k = ofZ5 (P2 k c) := fun k => by fin_cases k <;> fin_cases c <;> rfl
      have hlast2 : (col5 (ofMat5 P2) c).2.2.2.2 = ofZ5 (P2 4 c) := by fin_cases c <;> rfl
      simp only [B2, Prepinv, Matrix.mul_apply, Fin.sum_univ_five, hP3c, dot32, dot5, perm32Tup,
        v5OfFin32_fin32OfV5, permV5Tup, hget2, hlast2, toZ5_xor, toZ5_and, toZ5_ofZ5,
        toMat5, Matrix.of_apply, matOfRows, getM5, hσ1_0, hσ1_1, hσ1_2, hσ1_3, hσ1_4]
      fin_cases r <;> simp only [getV5] <;> ring
    rw [hdot_eq i j]
    simp only [pinvCoversFlag, Bool.and_eq_true, Bool.not_eq_true'] at hcov
    rcases hcov with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h10, h20⟩, h30⟩, h40⟩, h21⟩, h31⟩, h41⟩, h32⟩, h42⟩, h43⟩
    fin_cases i <;> fin_cases j <;> simp_all [u0, u1, u2, u3, toZ5]
  have hB2i_up : ∀ i j : Fin 5, j < i → B2inv i j = 0 :=
    upperTriangular_inv B2 B2inv hB2 hB2' hB2_up
  have hmem3 : deltaN A0_5_F2 P3 P3inv ∈ LinearMap.range (linMapEff (ZMod 2) 5) := by
    rw [deltaN_conj_perm σ1 A0_5_F2 P2 P2inv (A0_5_F2_s4_inv σ1 hσ1_4)]; exact hmem2
  have hP3_eq : P3 = Prep * B2 := by simp only [B2, ← Matrix.mul_assoc, hPrep_inv, Matrix.one_mul]
  have hP3i_eq : P3inv = B2inv * Prepinv := by simp only [B2inv, Matrix.mul_assoc, hPrep_inv, Matrix.mul_one]
  have hmem_rep : deltaN A0_5_F2 Prep Prepinv ∈ LinearMap.range (linMapEff (ZMod 2) 5) := by
    rw [hP3_eq, hP3i_eq] at hmem3
    exact (mem_range_linMapEff_borel_inv A0_5_F2 Prep Prepinv B2 B2inv hB2 hB2' hB2_up hB2i_up).mp hmem3
  -- Step 5: Contradiction via witness `wi`!
  have hzero : evalWitnessPoly (witnesses20 wi) (deltaN A0_5_F2 Prep Prepinv) = 0 :=
    witnesses20_annihilate_range wi _ hmem_rep
  have hvalid_wi : (witnesses20 wi).all Mon5Shape.valid = true :=
    List.all_eq_true.mp witnesses20_valid wi (List.mem_finRange _)
  have hone : evalWitnessPoly (witnesses20 wi) (deltaN A0_5_F2 Prep Prepinv) = 1 := by
    rw [evalWitnessPoly_deltaN_eq_bool (matOfRows p_rows) (matOfRows pinv_rows) (witnesses20 wi) hvalid_wi,
        hwit_true]; rfl
  rw [hone] at hzero
  exact one_ne_zero hzero

/-- **Proposition 2A (Mod-4 Global Non-Existence at `n = 5`)**:
For the unimodular base point `A0_5_Z4 ∈ SL_5(ZMod 4)` and EVERY invertible `P, Pinv ∈ GL_5(ZMod 4)`
with `P * Pinv = 1`, there does NOT exist a linear matrix function `Y(t) = ∑_{i<j} t_{ij} D_{ij}`
over `ZMod 4` such that `perm_5(A0_5_Z4 + A0_5_Z4 P (U(t) + 2 Y(t)) P⁻¹) = perm_5(A0_5_Z4)`
as a polynomial identity in `(ZMod 4)[t_{ij}]`. -/
theorem prop_2A_no_mod4_slice (P Pinv : Matrix (Fin 5) (Fin 5) (ZMod 4))
    (hPP : P * Pinv = 1) :
    ¬ ∃ D : Edge 5 → Matrix (Fin 5) (Fin 5) (ZMod 4),
      let Y : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) (ZMod 4)) :=
        ∑ e : Edge 5, (MvPolynomial.X e.1 : MvPolynomial (Fin 5 × Fin 5) (ZMod 4)) • (D e).map MvPolynomial.C
      let X : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 5 × Fin 5) (ZMod 4)) :=
        A0_5_Z4.map (MvPolynomial.C (σ := Fin 5 × Fin 5)) * P.map (MvPolynomial.C (σ := Fin 5 × Fin 5)) *
          (strictUpperU (ZMod 4) 5 + (2 : MvPolynomial (Fin 5 × Fin 5) (ZMod 4)) • Y) *
          Pinv.map (MvPolynomial.C (σ := Fin 5 × Fin 5))
      (A0_5_Z4.map (MvPolynomial.C (σ := Fin 5 × Fin 5)) + X).permanent =
        (A0_5_Z4.map (MvPolynomial.C (σ := Fin 5 × Fin 5))).permanent := by
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hπ_surj : Function.Surjective π := by
    intro y; fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have h2_iff : ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 ↔ π x = 0 := by
    intro x; fin_cases x <;> decide
  rw [prop_1_lift_iff_mem_range_linMapEff π hπ_surj h2_iff A0_5_Z4 P Pinv A0_5_Z4_det_isUnit hPP,
      A0_5_Z4_map_eq]
  have hPP2 : P.map π * Pinv.map π = 1 := by
    rw [← Matrix.map_mul (f := π), hPP, Matrix.map_one π (map_zero _) (map_one _)]
  exact prop_2A_delta5_not_mem_range (P.map π) (Pinv.map π) hPP2

end PermSlices.N5Obstruction
