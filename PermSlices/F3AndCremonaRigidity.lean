import Mathlib
import PermSlices.FieldBlockDescent

/-!
# `PermSlices.F3AndCremonaRigidity`: Row/Column Non-Surjectivity, Cremona Hypersurface,
# Universal `𝔽₃` Survival (`n = 3`), and Eigenbasis Dichotomy

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Certified Theorems
1. **Row/Column Non-Surjectivity for Flat Permanent Slices (`row_non_surjective_of_flat_slice`,
   `col_non_surjective_of_flat_slice`, `row_kernel_finrank_ge_of_flat_slice`)**:
   Over any field `K` and any `n ≥ 1`, if `A₀ ∈ M_n(K)` has `A₀.permanent ≠ 0` and
   `W ≤ M_n(K)` is a flat permanent slice through `A₀` (`∀ X ∈ W, (A₀ + X).permanent = A₀.permanent`),
   then for every row `i` (resp. column `j`), the projection `X ↦ X i` (resp. `X ↦ Xᵀ j`)
   cannot hit `A₀ i` (resp. `A₀ᵀ j`) and hence is never surjective. Consequently,
   `dim_K (W ∩ {row i = 0}) ≥ dim_K W - (n - 1)` for every row `i`.
   In particular, at `n = 3`, all six full-row / full-column Schubert cells
   (including the 15-variable big cell `(0, 1, 2)`) are algebraically empty with zero computation.
2. **8-Dimensional Cremona Exceptional Hypersurface (`cremona_hypersurface_flat_slice`,
   `hasFlatSlice3_of_cremona`)** (Remark 6.2):
   Over any field `K`, if `B ∈ M_3(K)` and `c₀, c₁, c₂ ∈ Kˣ` satisfy
   `B 0 0 * c₁ * c₂ = B 0 1 * c₀ * c₂ + B 0 2 * c₀ * c₁` and its two cyclic analogues
   (i.e. `(2 diag(B) - B) (c₀⁻¹, c₁⁻¹, c₂⁻¹)ᵀ = 0`), then the explicit 3-parameter Cremona family
   `X(x, y, z)` spans a 3-dimensional flat permanent slice through `B`.
3. **Universal `𝔽₃` Survival at `n = 3` (`f3_universal_survival_n3`)** (Proposition 6.4):
   Every `3 × 3` matrix `A₀ ∈ M_3(ZMod 3)` (all `3^9 = 19,683` matrices, with zero exceptions)
   admits a 3-dimensional flat permanent slice `W ≤ M_3(ZMod 3)`.
4. **Eigenbasis Dichotomy Lemma (`eigenbasis_dichotomy_3x3`)** (Lemma 7.6):
   Over any field `K`, for three pairwise distinct eigenvalues `λ₀, λ₁, λ₂ ∈ K` and any
   3-dimensional subspace `V ≤ (Fin 3 → K) × (Fin 3 → K)` on which `∑ k, u_k v_k = 0` and
   `∑ k, λ_k u_k v_k = 0`, every coordinate `k : Fin 3` satisfies either `u_k ≡ 0` on `V`
   or `v_k ≡ 0` on `V`.
-/

namespace PermSlices.F3AndCremonaRigidity

open Matrix Finset

/-! ### Part 1: Row & Column Non-Surjectivity for Arbitrary `n` and Arbitrary Fields -/

/-- If a matrix `M` has an all-zero row `i`, then `M.permanent = 0`. -/
lemma permanent_eq_zero_of_row_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (hrow : ∀ j, M i j = 0) :
    M.permanent = 0 := by
  unfold Matrix.permanent
  apply Finset.sum_eq_zero
  intro σ _
  exact Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ i)) (by simpa using hrow (σ⁻¹ i))

/-- If a matrix `M` has an all-zero column `j`, then `M.permanent = 0`. -/
lemma permanent_eq_zero_of_col_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) (hcol : ∀ i, M i j = 0) :
    M.permanent = 0 := by
  rw [← Matrix.permanent_transpose]
  exact permanent_eq_zero_of_row_zero Mᵀ j hcol

/-- **Row Non-Surjectivity Theorem**:
    If `A₀.permanent ≠ 0` and `W ≤ M_n(K)` is a flat permanent slice through `A₀`,
    then no `X ∈ W` can agree with `A₀` on row `i`; in particular, the row-`i` projection
    `W → (Fin n → K)` is NOT surjective. -/
theorem row_non_surjective_of_flat_slice {K : Type*} [Field K] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) K) (hper : A₀.permanent ≠ 0)
    (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hflat : ∀ X ∈ W, (A₀ + X).permanent = A₀.permanent) (i : Fin n) :
    ¬ Function.Surjective (fun X : W => (X.1 i : Fin n → K)) := by
  intro hsurj
  obtain ⟨⟨X, hXW⟩, hXrow⟩ := hsurj (A₀ i)
  have hneg : -X ∈ W := W.neg_mem hXW
  have h1 := hflat (-X) hneg
  have h0 : (A₀ + (-X)).permanent = 0 := by
    refine permanent_eq_zero_of_row_zero (A₀ + (-X)) i fun j => ?_
    have hj : X i j = A₀ i j := congrFun hXrow j
    simp [hj]
  rw [h0] at h1
  exact hper h1.symm

/-- **Column Non-Surjectivity Theorem**:
    If `A₀.permanent ≠ 0` and `W ≤ M_n(K)` is a flat permanent slice through `A₀`,
    then the column-`j` projection `W → (Fin n → K)` is NOT surjective. -/
theorem col_non_surjective_of_flat_slice {K : Type*} [Field K] {n : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) K) (hper : A₀.permanent ≠ 0)
    (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hflat : ∀ X ∈ W, (A₀ + X).permanent = A₀.permanent) (j : Fin n) :
    ¬ Function.Surjective (fun X : W => (fun i => X.1 i j : Fin n → K)) := by
  intro hsurj
  obtain ⟨⟨X, hXW⟩, hXcol⟩ := hsurj (fun i => A₀ i j)
  have hneg : -X ∈ W := W.neg_mem hXW
  have h1 := hflat (-X) hneg
  have h0 : (A₀ + (-X)).permanent = 0 := by
    refine permanent_eq_zero_of_col_zero (A₀ + (-X)) j fun i => ?_
    have hi : X i j = A₀ i j := congrFun hXcol i
    simp [hi]
  rw [h0] at h1
  exact hper h1.symm

/-- **Row-Zero Kernel Dimension Lower Bound**:
    If `A₀.permanent ≠ 0` and `W ≤ M_n(K)` is a flat permanent slice through `A₀`,
    then for every row `i`, `dim_K (W ∩ {X | X i = 0}) ≥ dim_K W - (n - 1)`. -/
theorem row_kernel_finrank_ge_of_flat_slice {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (A₀ : Matrix (Fin n) (Fin n) K) (hper : A₀.permanent ≠ 0)
    (W : Submodule K (Matrix (Fin n) (Fin n) K))
    (hflat : ∀ X ∈ W, (A₀ + X).permanent = A₀.permanent) (i : Fin n) :
    Module.finrank K W - (n - 1) ≤
      Module.finrank K (LinearMap.ker
        ({ toFun := fun X : W => (X.1 i : Fin n → K)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : W →ₗ[K] (Fin n → K))) := by
  let proj : W →ₗ[K] (Fin n → K) :=
    { toFun := fun X => X.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnsurj : ¬ Function.Surjective proj :=
    row_non_surjective_of_flat_slice A₀ hper W hflat i
  have hrange_lt : Module.finrank K (LinearMap.range proj) < n := by
    have hne : LinearMap.range proj ≠ ⊤ := fun htop =>
      hnsurj (LinearMap.range_eq_top.mp htop)
    have hlt := Submodule.finrank_lt hne
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlt
  have hrk := LinearMap.finrank_range_add_finrank_ker proj
  change Module.finrank K W - (n - 1) ≤ Module.finrank K (LinearMap.ker proj)
  omega

/-! ### Part 2: 8-Dimensional Cremona Exceptional Hypersurface (`n = 3`, Remark 6.2) -/

/-- Explicit 3-parameter Cremona slice matrix `X(x, y, z)` for `n = 3`. -/
def cremonaSliceMat {R : Type*} [CommRing R] (c₀ c₁ c₂ x y z : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => c₁ * x
    | 0, 2 => -(c₂ * x)
    | 1, 0 => c₀ * y
    | 1, 2 => -(c₂ * y)
    | 2, 0 => c₀ * z
    | 2, 1 => -(c₁ * z)
    | _, _ => 0

/-- Explicit expansion of `M.permanent` for a `3 × 3` matrix over any `CommRing`. -/
lemma permanent_fin3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 +
      M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
      M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  change ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M (σ i) i = _
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1,
       Equiv.swap 1 2,
       Equiv.swap 0 1,
       Equiv.swap 0 1 * Equiv.swap 1 2,
       Equiv.swap 1 2 * Equiv.swap 0 1,
       Equiv.swap 0 2} := by decide
  rw [hcard]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.swap_apply_def, Fin.isValue]
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  ring

/-- **Remark 6.2 (8-Dimensional Cremona Exceptional Hypersurface)**:
    Over any field `K`, if `B ∈ M_3(K)` and `c₀, c₁, c₂ ∈ Kˣ` satisfy the three
    Cremona kernel equations `(2 diag(B) - B) (c₀⁻¹, c₁⁻¹, c₂⁻¹)ᵀ = 0` cleared of denominators,
    then for all `x, y, z ∈ K`, `(B + cremonaSliceMat c₀ c₁ c₂ x y z).permanent = B.permanent`. -/
theorem cremona_hypersurface_flat_slice {K : Type*} [Field K]
    (B : Matrix (Fin 3) (Fin 3) K) (c₀ c₁ c₂ : K)
    (hc0 : c₀ ≠ 0) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (h0 : B 0 0 * c₁ * c₂ = B 0 1 * c₀ * c₂ + B 0 2 * c₀ * c₁)
    (h1 : B 1 1 * c₀ * c₂ = B 1 0 * c₁ * c₂ + B 1 2 * c₀ * c₁)
    (h2 : B 2 2 * c₀ * c₁ = B 2 0 * c₁ * c₂ + B 2 1 * c₀ * c₂)
    (x y z : K) :
    (B + cremonaSliceMat c₀ c₁ c₂ x y z).permanent = B.permanent := by
  have hlin_x : c₁ * (B 1 0 * B 2 2 + B 1 2 * B 2 0) - c₂ * (B 1 0 * B 2 1 + B 1 1 * B 2 0) = 0 := by
    apply mul_left_cancel₀ hc0
    rw [mul_zero]
    linear_combination B 1 0 * h2 - B 2 0 * h1
  have hlin_y : c₀ * (B 0 1 * B 2 2 + B 0 2 * B 2 1) - c₂ * (B 0 0 * B 2 1 + B 0 1 * B 2 0) = 0 := by
    apply mul_left_cancel₀ hc1
    rw [mul_zero]
    linear_combination B 0 1 * h2 - B 2 1 * h0
  have hlin_z : c₀ * (B 0 1 * B 1 2 + B 0 2 * B 1 1) - c₁ * (B 0 0 * B 1 2 + B 0 2 * B 1 0) = 0 := by
    apply mul_left_cancel₀ hc2
    rw [mul_zero]
    linear_combination B 0 2 * h1 - B 1 2 * h0
  rw [permanent_fin3, permanent_fin3]
  simp only [Matrix.add_apply, cremonaSliceMat, Matrix.of_apply]
  linear_combination x * hlin_x + y * hlin_y + z * hlin_z +
    (x * y) * h2 - (x * z) * h1 + (y * z) * h0

/-- A 3-dimensional flat permanent slice exists through `A₀ ∈ M_3(K)`. -/
def HasFlatSlice3 {K : Type*} [Field K] (A₀ : Matrix (Fin 3) (Fin 3) K) : Prop :=
  ∃ W : Submodule K (Matrix (Fin 3) (Fin 3) K),
    Module.finrank K W = 3 ∧ ∀ X ∈ W, (A₀ + X).permanent = A₀.permanent

/-- Any 3 linearly independent matrices `E₀, E₁, E₂` whose span is flat at `A₀` witness `HasFlatSlice3 A₀`. -/
lemma hasFlatSlice3_of_three_basis {K : Type*} [Field K]
    (A₀ E₀ E₁ E₂ : Matrix (Fin 3) (Fin 3) K)
    (hli : ∀ x y z : K, x • E₀ + y • E₁ + z • E₂ = 0 → x = 0 ∧ y = 0 ∧ z = 0)
    (hflat : ∀ x y z : K, (A₀ + (x • E₀ + y • E₁ + z • E₂)).permanent = A₀.permanent) :
    HasFlatSlice3 A₀ := by
  let φ : (Fin 3 → K) →ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun v => v 0 • E₀ + v 1 • E₁ + v 2 • E₂
      map_add' := fun u v => by simp [add_smul]; abel
      map_smul' := fun r v => by simp [smul_add, smul_smul] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h0, h1, h2⟩ := hli (v 0) (v 1) (v 2) hv
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · rintro _ ⟨v, rfl⟩
    exact hflat (v 0) (v 1) (v 2)

/-- Under the Cremona hypersurface conditions with `c₀, c₁, c₂ ≠ 0`, `B` admits a 3-dim flat slice. -/
theorem hasFlatSlice3_of_cremona {K : Type*} [Field K]
    (B : Matrix (Fin 3) (Fin 3) K) (c₀ c₁ c₂ : K)
    (hc0 : c₀ ≠ 0) (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0)
    (h0 : B 0 0 * c₁ * c₂ = B 0 1 * c₀ * c₂ + B 0 2 * c₀ * c₁)
    (h1 : B 1 1 * c₀ * c₂ = B 1 0 * c₁ * c₂ + B 1 2 * c₀ * c₁)
    (h2 : B 2 2 * c₀ * c₁ = B 2 0 * c₁ * c₂ + B 2 1 * c₀ * c₂) :
    HasFlatSlice3 B := by
  refine hasFlatSlice3_of_three_basis B
    (cremonaSliceMat c₀ c₁ c₂ 1 0 0)
    (cremonaSliceMat c₀ c₁ c₂ 0 1 0)
    (cremonaSliceMat c₀ c₁ c₂ 0 0 1) ?_ ?_
  · intro x y z hlin
    have h01 := congrFun (congrFun hlin 0) 1
    have h10 := congrFun (congrFun hlin 1) 0
    have h20 := congrFun (congrFun hlin 2) 0
    simp only [cremonaSliceMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.of_apply, mul_zero, mul_one, neg_zero, add_zero, zero_add] at h01 h10 h20
    exact ⟨(mul_eq_zero.mp h01).resolve_right hc1,
           (mul_eq_zero.mp h10).resolve_right hc0,
           (mul_eq_zero.mp h20).resolve_right hc0⟩
  · intro x y z
    have heq : x • cremonaSliceMat c₀ c₁ c₂ 1 0 0 +
               y • cremonaSliceMat c₀ c₁ c₂ 0 1 0 +
               z • cremonaSliceMat c₀ c₁ c₂ 0 0 1 = cremonaSliceMat c₀ c₁ c₂ x y z := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [cremonaSliceMat] <;> ring
    rw [heq]
    exact cremona_hypersurface_flat_slice B c₀ c₁ c₂ hc0 hc1 hc2 h0 h1 h2 x y z

/-! ### Part 3: Universal `𝔽₃` Survival at `n = 3` (Proposition 6.4) -/

/-- **Zero-Entry Case (Valid over ANY field `K`)**:
    If `A₀ ∈ M_3(K)` has ANY zero entry `A₀ i₀ j₀ = 0`, then `A₀` admits a 3-dimensional
    flat permanent slice (supported on the complementary `2 × 2` block where `Q₂ = Q₃ ≡ 0`). -/
private lemma zero_entry_perm_add {K : Type*} [Field K]
    (A₀ X Y : Matrix (Fin 3) (Fin 3) K) (i₀ j₀ : Fin 3) (hzero : A₀ i₀ j₀ = 0)
    (hXr : ∀ j, X i₀ j = 0) (hXc : ∀ i, X i j₀ = 0)
    (hYr : ∀ j, Y i₀ j = 0) (hYc : ∀ i, Y i j₀ = 0) :
    (A₀ + (X + Y)).permanent - A₀.permanent =
      ((A₀ + X).permanent - A₀.permanent) + ((A₀ + Y).permanent - A₀.permanent) := by
  rw [permanent_fin3, permanent_fin3, permanent_fin3, permanent_fin3]
  simp only [Matrix.add_apply]
  fin_cases i₀ <;> fin_cases j₀ <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hzero hXr hXc hYr hYc
    simp only [hzero, hXr, hXc, hYr, hYc]
    ring

private lemma zero_entry_perm_smul {K : Type*} [Field K]
    (A₀ X : Matrix (Fin 3) (Fin 3) K) (i₀ j₀ : Fin 3) (hzero : A₀ i₀ j₀ = 0)
    (hXr : ∀ j, X i₀ j = 0) (hXc : ∀ i, X i j₀ = 0) (r : K) :
    (A₀ + r • X).permanent - A₀.permanent = r * ((A₀ + X).permanent - A₀.permanent) := by
  rw [permanent_fin3, permanent_fin3, permanent_fin3]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i₀ <;> fin_cases j₀ <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hzero hXr hXc
    simp only [hzero, hXr, hXc]
    ring

theorem hasFlatSlice3_of_zero_entry {K : Type*} [Field K]
    (A₀ : Matrix (Fin 3) (Fin 3) K) (i₀ j₀ : Fin 3) (hzero : A₀ i₀ j₀ = 0) :
    HasFlatSlice3 A₀ := by
  let U : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
    { carrier := {X | (∀ j, X i₀ j = 0) ∧ (∀ i, X i j₀ = 0)}
      add_mem' := fun ⟨hr1, hc1⟩ ⟨hr2, hc2⟩ =>
        ⟨fun j => by simp [hr1 j, hr2 j], fun i => by simp [hc1 i, hc2 i]⟩
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      smul_mem' := fun c _ ⟨hr, hc⟩ =>
        ⟨fun j => by simp [hr j], fun i => by simp [hc i]⟩ }
  let L : U →ₗ[K] K :=
    { toFun := fun X => (A₀ + X.1).permanent - A₀.permanent
      map_add' := fun ⟨X, hXr, hXc⟩ ⟨Y, hYr, hYc⟩ =>
        zero_entry_perm_add A₀ X Y i₀ j₀ hzero hXr hXc hYr hYc
      map_smul' := fun r ⟨X, hXr, hXc⟩ =>
        zero_entry_perm_smul A₀ X i₀ j₀ hzero hXr hXc r }
  have hU_dim : Module.finrank K U = 4 := by
    let S : Finset (Fin 3 × Fin 3) :=
      Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ i₀ ∧ p.2 ≠ j₀)
    have hS_card : S.card = 4 := by fin_cases i₀ <;> fin_cases j₀ <;> decide
    let e : (S → K) ≃ₗ[K] U :=
      { toFun := fun f =>
          ⟨Matrix.of fun i j => if h : (i, j) ∈ S then f ⟨(i, j), h⟩ else 0,
           ⟨fun j => by
              have hnot : (i₀, j) ∉ S := by simp [S]
              simp [hnot],
            fun i => by
              have hnot : (i, j₀) ∉ S := by simp [S]
              simp [hnot]⟩⟩
        invFun := fun X p => X.1 p.1.1 p.1.2
        left_inv := fun f => by ext ⟨⟨i, j⟩, hp⟩; simp [hp]
        right_inv := fun ⟨X, hXr, hXc⟩ => by
          apply Subtype.ext; ext i j
          by_cases h : (i, j) ∈ S
          · simp [h]
          · simp only [Matrix.of_apply, h, ↓reduceDIte]
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_not] at h
            rcases h with rfl | rfl
            · exact (hXr j).symm
            · exact (hXc i).symm
        map_add' := fun f g => by
          apply Subtype.ext; ext i j
          by_cases h : (i, j) ∈ S <;> simp [h]
        map_smul' := fun c f => by
          apply Subtype.ext; ext i j
          by_cases h : (i, j) ∈ S <;> simp [h] }
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hS_card]
  have hker_ge : 3 ≤ Module.finrank K (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hr : Module.finrank K (LinearMap.range L) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range L)
      simpa using this
    rw [hU_dim] at hrk
    omega
  let Wfull : Submodule K (Matrix (Fin 3) (Fin 3) K) := (LinearMap.ker L).map U.subtype
  have hWfull_ge : 3 ≤ Module.finrank K Wfull := by
    rw [← (Submodule.equivMapOfInjective U.subtype Subtype.val_injective (LinearMap.ker L)).finrank_eq]
    exact hker_ge
  let b := Module.finBasis K Wfull
  let i0 : Fin (Module.finrank K Wfull) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank K Wfull) := ⟨1, by omega⟩
  let i2 : Fin (Module.finrank K Wfull) := ⟨2, by omega⟩
  refine hasFlatSlice3_of_three_basis A₀ (b i0).1 (b i1).1 (b i2).1 ?_ ?_
  · intro x y z hlin
    let coeffs : Fin (Module.finrank K Wfull) → K :=
      fun j => if j = i0 then x else if j = i1 then y else if j = i2 then z else 0
    have hsum : ∑ j : Fin (Module.finrank K Wfull), coeffs j • b j = 0 := by
      apply Subtype.ext
      have hsub : ({i0, i1, i2} : Finset (Fin (Module.finrank K Wfull))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [Submodule.coe_sum, ← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
            Finset.sum_insert (by simp [i1, i2, Fin.ext_iff]),
            Finset.sum_singleton]
        simpa [coeffs, i0, i1, i2, Fin.ext_iff, add_assoc] using hlin
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [coeffs, hj.1, hj.2.1, hj.2.2]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeffs hsum
    exact ⟨by simpa [coeffs, i0, i1, i2, Fin.ext_iff] using h0 i0,
           by simpa [coeffs, i0, i1, i2, Fin.ext_iff] using h0 i1,
           by simpa [coeffs, i0, i1, i2, Fin.ext_iff] using h0 i2⟩
  · intro x y z
    have hmem : x • (b i0).1 + y • (b i1).1 + z • (b i2).1 ∈ Wfull :=
      Wfull.add_mem (Wfull.add_mem (Wfull.smul_mem x (b i0).2) (Wfull.smul_mem y (b i1).2))
        (Wfull.smul_mem z (b i2).2)
    rcases hmem with ⟨⟨X', hX'U⟩, hX'ker, hEq⟩
    dsimp only [Submodule.coe_subtype] at hEq
    rw [← hEq]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hX'ker)

/-- Diagonal row/column scaling by nonzero scalars preserves `HasFlatSlice3`. -/
lemma hasFlatSlice3_of_diag_scale {K : Type*} [Field K]
    (A₀ : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3 → K)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ j, c j ≠ 0)
    (h : HasFlatSlice3 (Matrix.of fun i j => r i * A₀ i j * c j)) :
    HasFlatSlice3 A₀ := by
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => r i * A₀ i j * c j
  rcases h with ⟨W, hW_dim, hW_flat⟩
  let scaleInv : Matrix (Fin 3) (Fin 3) K ≃ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun := fun Y => Matrix.of fun i j => (r i)⁻¹ * Y i j * (c j)⁻¹
      invFun := fun X => Matrix.of fun i j => r i * X i j * c j
      left_inv := fun Y => by ext i j; simp; field_simp [hr i, hc j]
      right_inv := fun X => by ext i j; simp; field_simp [hr i, hc j]
      map_add' := fun Y₁ Y₂ => by ext i j; simp; ring
      map_smul' := fun t Y => by ext i j; simp; ring }
  have hperm_scale : ∀ M : Matrix (Fin 3) (Fin 3) K,
      (Matrix.of fun i j => r i * M i j * c j).permanent =
        (∏ i : Fin 3, r i) * (∏ j : Fin 3, c j) * M.permanent := by
    intro M
    rw [permanent_fin3, permanent_fin3]
    simp only [Matrix.of_apply, Fin.prod_univ_three]
    ring
  have hprod_ne : (∏ i : Fin 3, r i) * (∏ j : Fin 3, c j) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hr i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hc j)
  refine ⟨W.map scaleInv.toLinearMap, ?_, ?_⟩
  · rw [(Submodule.equivMapOfInjective scaleInv.toLinearMap scaleInv.injective W).finrank_eq.symm]
    exact hW_dim
  · rintro _ ⟨Y, hYW, rfl⟩
    have hflatY := hW_flat Y hYW
    have hscale_add : Matrix.of (fun i j => r i * (A₀ + scaleInv Y) i j * c j) = B + Y := by
      ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, scaleInv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, B]
      field_simp [hr i, hc j]
    have h1 := hperm_scale (A₀ + scaleInv Y)
    have h2 := hperm_scale A₀
    rw [hscale_add] at h1
    change B.permanent = (∏ i : Fin 3, r i) * (∏ j : Fin 3, c j) * A₀.permanent at h2
    apply mul_left_cancel₀ hprod_ne
    change ((∏ i, r i) * ∏ j, c j) * (A₀ + scaleInv Y).permanent = ((∏ i, r i) * ∏ j, c j) * A₀.permanent
    rw [← h1, ← h2, hflatY]

/-- Helper checker for all 16 normalized zero-free matrices over `ZMod 3`. -/
private def allZMod3 : List (ZMod 3) := [0, 1, 2]

private lemma mem_allZMod3 (x : ZMod 3) : x ∈ allZMod3 := by
  fin_cases x
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private def checkTripleF3 (A E₀ E₁ E₂ : Matrix (Fin 3) (Fin 3) (ZMod 3)) : Bool :=
  allZMod3.all fun x =>
    allZMod3.all fun y =>
      allZMod3.all fun z =>
        ((x == 0 && y == 0 && z == 0) ||
          !(x • E₀ + y • E₁ + z • E₂ == 0)) &&
        ((A + (x • E₀ + y • E₁ + z • E₂)).permanent == A.permanent)

private lemma hasFlatSlice3_of_checkTripleF3
    (A E₀ E₁ E₂ : Matrix (Fin 3) (Fin 3) (ZMod 3))
    (h : checkTripleF3 A E₀ E₁ E₂ = true) : HasFlatSlice3 A := by
  refine hasFlatSlice3_of_three_basis A E₀ E₁ E₂ ?_ ?_
  · intro x y z hlin
    simp only [checkTripleF3, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
    have hxyz := (h x (mem_allZMod3 x) y (mem_allZMod3 y) z (mem_allZMod3 z)).1
    rcases hxyz with ⟨⟨hx, hy⟩, hz⟩ | hne
    · exact ⟨hx, hy, hz⟩
    · exact absurd hlin hne
  · intro x y z
    simp only [checkTripleF3, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact (h x (mem_allZMod3 x) y (mem_allZMod3 y) z (mem_allZMod3 z)).2

/-- All 16 normalized zero-free matrices `!![1, 1, 1; 1, a, b; 1, c, d]` over `ZMod 3`
    admit explicit 3-dimensional flat permanent slices. -/
lemma hasFlatSlice3_normalized_f3 (a b c d : ZMod 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    HasFlatSlice3 (!![(1 : ZMod 3), 1, 1; 1, a, b; 1, c, d]) := by
  fin_cases a <;> try contradiction
  all_goals fin_cases b <;> try contradiction
  all_goals fin_cases c <;> try contradiction
  all_goals fin_cases d <;> try contradiction
  · -- (1,1,1,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![1, 1, 1; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 1, 1, 1; 0, 0, 0] !![0, 0, 0; 0, 0, 0; 1, 1, 1]
      (by decide +kernel)
  · -- (1,1,1,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 1, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0] !![0, 0, 1; 0, 0, 0; 0, 0, 2]
      (by decide +kernel)
  · -- (1,1,2,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 1; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 0, 0] !![0, 1, 0; 0, 0, 0; 0, 2, 0]
      (by decide +kernel)
  · -- (1,1,2,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 1; 0, 0, 0] !![0, 0, 0; 0, 1, 0; 0, 0, 0] !![1, 0, 0; 0, 0, 0; 1, 0, 0]
      (by decide +kernel)
  · -- (1,2,1,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 0, 1; 0, 0, 2; 0, 0, 0]
      (by decide +kernel)
  · -- (1,2,1,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 0, 1; 0, 0, 2; 0, 0, 0]
      (by decide +kernel)
  · -- (1,2,2,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 0, 1; 0, 0, 2; 0, 0, 0]
      (by decide +kernel)
  · -- (1,2,2,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 0, 1; 0, 0, 2; 0, 0, 0]
      (by decide +kernel)
  · -- (2,1,1,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 1, 0; 0, 2, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,1,1,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 1, 0; 0, 2, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,1,2,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 1, 0; 0, 2, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,1,2,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 1, 0, 0] !![0, 1, 0; 0, 2, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,2,1,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![1, 0, 0; 1, 0, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,2,1,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![1, 0, 0; 1, 0, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,2,2,1)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![1, 0, 0; 1, 0, 0; 0, 0, 0]
      (by decide +kernel)
  · -- (2,2,2,2)
    exact hasFlatSlice3_of_checkTripleF3 _
      !![0, 0, 0; 0, 0, 0; 0, 0, 1] !![0, 0, 0; 0, 0, 0; 0, 1, 0] !![1, 0, 0; 1, 0, 0; 0, 0, 0]
      (by decide +kernel)

/-- **Proposition 6.4 (Universal `𝔽₃` Survival at `n = 3`)**:
    Every `3 × 3` matrix `A₀ ∈ M_3(ZMod 3)` (all `3^9 = 19,683` matrices, with zero exceptions)
    admits a 3-dimensional flat permanent slice `W ≤ M_3(ZMod 3)`. -/
theorem f3_universal_survival_n3 (A₀ : Matrix (Fin 3) (Fin 3) (ZMod 3)) :
    HasFlatSlice3 A₀ := by
  by_cases hzero : ∃ i j : Fin 3, A₀ i j = 0
  · rcases hzero with ⟨i, j, hij⟩
    exact hasFlatSlice3_of_zero_entry A₀ i j hij
  · push Not at hzero
    -- Scale row `i` by `(A₀ i 0)⁻¹` and col `j` by `(A₀ 0 0) * (A₀ 0 j)⁻¹`
    let r : Fin 3 → ZMod 3 := fun i => (A₀ i 0)⁻¹
    let c : Fin 3 → ZMod 3 := fun j => A₀ 0 0 * (A₀ 0 j)⁻¹
    have hr : ∀ i, r i ≠ 0 := fun i => inv_ne_zero (hzero i 0)
    have hc : ∀ j, c j ≠ 0 := fun j => mul_ne_zero (hzero 0 0) (inv_ne_zero (hzero 0 j))
    apply hasFlatSlice3_of_diag_scale A₀ r c hr hc
    have hnorm : Matrix.of (fun i j => r i * A₀ i j * c j) =
        !![(1 : ZMod 3), 1, 1;
           1, r 1 * A₀ 1 1 * c 1, r 1 * A₀ 1 2 * c 2;
           1, r 2 * A₀ 2 1 * c 1, r 2 * A₀ 2 2 * c 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [r, c]
      · field_simp [hzero 0 0]
      · field_simp [hzero 0 0, hzero 0 1]
      · field_simp [hzero 0 0, hzero 0 2]
      · field_simp [hzero 1 0, hzero 0 0]
      · field_simp [hzero 2 0, hzero 0 0]
    rw [hnorm]
    exact hasFlatSlice3_normalized_f3 _ _ _ _
      (mul_ne_zero (mul_ne_zero (hr 1) (hzero 1 1)) (hc 1))
      (mul_ne_zero (mul_ne_zero (hr 1) (hzero 1 2)) (hc 2))
      (mul_ne_zero (mul_ne_zero (hr 2) (hzero 2 1)) (hc 1))
      (mul_ne_zero (mul_ne_zero (hr 2) (hzero 2 2)) (hc 2))

/-! ### Part 4: Eigenbasis Dichotomy Lemma (Lemma 7.6) -/

/-- Helper: if two linear functionals `f, g : V →ₗ[K] K` satisfy `∀ x, f x * g x = 0`,
    then `f = 0 ∨ g = 0`. -/
lemma linearMap_mul_eq_zero_imp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f g : V →ₗ[K] K) (h : ∀ x : V, f x * g x = 0) : f = 0 ∨ g = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hf, hg⟩ := hne
  have hx : ∃ x, f x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf (LinearMap.ext hall)
  have hy : ∃ y, g y ≠ 0 := by
    by_contra hall; push Not at hall; exact hg (LinearMap.ext hall)
  rcases hx with ⟨x, hfx⟩
  rcases hy with ⟨y, hgy⟩
  have hgx : g x = 0 := (mul_eq_zero.mp (h x)).resolve_left hfx
  have hfy : f y = 0 := (mul_eq_zero.mp (h y)).resolve_right hgy
  have hxy := h (x + y)
  rw [map_add, map_add, hfy, hgx, add_zero, zero_add] at hxy
  exact mul_ne_zero hfx hgy hxy

/-- Helper: if `f₁ * g₁ = c • (f₂ * g₂)` with `c ≠ 0` and `f₁ ≠ 0, g₁ ≠ 0`, then `f₂` and `g₂`
    lie in `span {f₁, g₁}` in `V →ₗ[K] K`. -/
lemma quadratic_proportional_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f₁ g₁ f₂ g₂ : V →ₗ[K] K) (c : K) (hc : c ≠ 0)
    (hf₁ : f₁ ≠ 0) (hg₁ : g₁ ≠ 0)
    (heq : ∀ x : V, f₁ x * g₁ x = c * (f₂ x * g₂ x)) :
    f₂ ∈ Submodule.span K ({f₁, g₁} : Set (V →ₗ[K] K)) ∧
    g₂ ∈ Submodule.span K ({f₁, g₁} : Set (V →ₗ[K] K)) := by
  -- On `ker f₁`, `f₂ * g₂ = 0`, so either `ker f₁ ≤ ker f₂` or `ker f₁ ≤ ker g₂`!
  -- Hence either `f₂ = α • f₁` (and then `g₂ = β • g₁`) or `g₂ = α • f₁` (and `f₂ = β • g₁`)!
  have hker : ∀ x : LinearMap.ker f₁, (f₂.domRestrict (LinearMap.ker f₁)) x *
      (g₂.domRestrict (LinearMap.ker f₁)) x = 0 := by
    intro ⟨x, hx⟩
    have h0 := heq x
    rw [LinearMap.mem_ker.mp hx, zero_mul] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hc
  have hor := linearMap_mul_eq_zero_imp (f₂.domRestrict (LinearMap.ker f₁))
    (g₂.domRestrict (LinearMap.ker f₁)) hker
  -- Helper: if `ker f ≤ ker h` for linear functionals `f, h : V →ₗ[K] K` with `f ≠ 0`, then `∃ α, h = α • f`.
  have hscale : ∀ (f h : V →ₗ[K] K), f ≠ 0 → (∀ x, f x = 0 → h x = 0) → ∃ α : K, h = α • f := by
    intro f h hf hle
    have hex : ∃ x₀, f x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hf (LinearMap.ext hall)
    rcases hex with ⟨x₀, hx₀⟩
    refine ⟨h x₀ * (f x₀)⁻¹, LinearMap.ext fun x => ?_⟩
    have hker_mem : f (x - (f x * (f x₀)⁻¹) • x₀) = 0 := by
      simp [map_sub, map_smul, smul_eq_mul]; field_simp [hx₀]; ring
    have h0 := hle _ hker_mem
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.smul_apply] at h0 ⊢
    have := sub_eq_zero.mp h0
    rw [this]; ring
  rcases hor with hf2_ker | hg2_ker
  · obtain ⟨α, hα⟩ := hscale f₁ f₂ hf₁ fun x hx => by
      have := congrArg (fun φ => φ ⟨x, hx⟩) hf2_ker; exact this
    have hα_ne : α ≠ 0 := by
      intro h0; subst h0; simp only [zero_smul] at hα
      have : ∀ x, f₁ x * g₁ x = 0 := fun x => by rw [heq x, hα]; simp
      rcases linearMap_mul_eq_zero_imp f₁ g₁ this with h | h <;> contradiction
    have hrem : ∀ x, f₁ x * (g₁ x - (c * α) * g₂ x) = 0 := fun x => by
      have h := heq x; rw [hα] at h; simp only [LinearMap.smul_apply, smul_eq_mul] at h
      linear_combination h
    have hg2_eq : g₁ - (c * α) • g₂ = 0 := by
      rcases linearMap_mul_eq_zero_imp f₁ (g₁ - (c * α) • g₂) hrem with h | h
      · exact absurd h hf₁
      · exact h
    have hg2 : g₂ = (c * α)⁻¹ • g₁ := by
      have hsub := sub_eq_zero.mp hg2_eq
      rw [hsub, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hα_ne), one_smul]
    exact ⟨hα ▸ Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_insert _ _)),
           hg2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))⟩
  · obtain ⟨α, hα⟩ := hscale f₁ g₂ hf₁ fun x hx => by
      have := congrArg (fun φ => φ ⟨x, hx⟩) hg2_ker; exact this
    have hα_ne : α ≠ 0 := by
      intro h0; subst h0; simp only [zero_smul] at hα
      have : ∀ x, f₁ x * g₁ x = 0 := fun x => by rw [heq x, hα]; simp
      rcases linearMap_mul_eq_zero_imp f₁ g₁ this with h | h <;> contradiction
    have hrem : ∀ x, f₁ x * (g₁ x - (c * α) * f₂ x) = 0 := fun x => by
      have h := heq x; rw [hα] at h; simp only [LinearMap.smul_apply, smul_eq_mul] at h
      linear_combination h
    have hf2_eq : g₁ - (c * α) • f₂ = 0 := by
      rcases linearMap_mul_eq_zero_imp f₁ (g₁ - (c * α) • f₂) hrem with h | h
      · exact absurd h hf₁
      · exact h
    have hf2 : f₂ = (c * α)⁻¹ • g₁ := by
      have hsub := sub_eq_zero.mp hf2_eq
      rw [hsub, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hα_ne), one_smul]
    exact ⟨hf2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)),
           hα ▸ Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_insert _ _))⟩

/-- **Lemma 7.6 (Eigenbasis Dichotomy Lemma)**:
    Let `K` be any field, `λ : Fin 3 → K` be three pairwise distinct eigenvalues, and let
    `V ≤ (Fin 3 → K) × (Fin 3 → K)` be a 3-dimensional subspace on which both diagonal
    bilinear forms `∑ k, u_k v_k = 0` and `∑ k, λ_k u_k v_k = 0` vanish identically.
    Then for every `k : Fin 3`, either `u_k ≡ 0` on `V` or `v_k ≡ 0` on `V`. -/
theorem eigenbasis_dichotomy_3x3 {K : Type*} [Field K]
    (lam : Fin 3 → K) (hdist : Function.Injective lam)
    (V : Submodule K ((Fin 3 → K) × (Fin 3 → K)))
    (hV_dim : Module.finrank K V = 3)
    (hQ1 : ∀ x ∈ V, ∑ k : Fin 3, x.1 k * x.2 k = 0)
    (hQ2 : ∀ x ∈ V, ∑ k : Fin 3, lam k * (x.1 k * x.2 k) = 0) :
    ∀ k : Fin 3, (∀ x ∈ V, x.1 k = 0) ∨ (∀ x ∈ V, x.2 k = 0) := by
  let u : Fin 3 → (V →ₗ[K] K) := fun k =>
    { toFun := fun x => x.1.1 k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let v : Fin 3 → (V →ₗ[K] K) := fun k =>
    { toFun := fun x => x.1.2 k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  -- Express `u_0 v_0`, `u_1 v_1`, `u_2 v_2` in fixed nonzero proportions on `V`.
  have h01 : lam 0 - lam 1 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hdist h; omega)
  have h12 : lam 1 - lam 2 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hdist h; omega)
  have h20 : lam 2 - lam 0 ≠ 0 := sub_ne_zero.mpr (fun h => by have := hdist h; omega)
  have hprop01 : ∀ x : V, u 0 x * v 0 x = ((lam 1 - lam 2) / (lam 2 - lam 0)) * (u 1 x * v 1 x) := by
    intro x
    have e1 := hQ1 x.1 x.2
    have e2 := hQ2 x.1 x.2
    rw [Fin.sum_univ_three] at e1 e2
    field_simp [h20]
    linear_combination lam 2 * e1 - e2
  have hprop02 : ∀ x : V, u 0 x * v 0 x = ((lam 1 - lam 2) / (lam 0 - lam 1)) * (u 2 x * v 2 x) := by
    intro x
    have e1 := hQ1 x.1 x.2
    have e2 := hQ2 x.1 x.2
    rw [Fin.sum_univ_three] at e1 e2
    field_simp [h01]
    linear_combination e2 - lam 1 * e1
  -- Show `∀ x : V, u 0 x * v 0 x = 0` (otherwise all 6 coordinate functionals lie in a 2-dim span,
  -- forcing `dim V ≤ 2`, contradicting `dim V = 3`!).
  have hzero0 : ∀ x : V, u 0 x * v 0 x = 0 := by
    by_contra hne
    have hu0 : u 0 ≠ 0 := fun h0 => hne fun x => by rw [h0]; simp
    have hv0 : v 0 ≠ 0 := fun h0 => hne fun x => by rw [h0]; simp
    have hS1 := quadratic_proportional_span (u 0) (v 0) (u 1) (v 1)
      ((lam 1 - lam 2) / (lam 2 - lam 0)) (div_ne_zero h12 h20) hu0 hv0 hprop01
    have hS2 := quadratic_proportional_span (u 0) (v 0) (u 2) (v 2)
      ((lam 1 - lam 2) / (lam 0 - lam 1))
      (div_ne_zero h12 h01) hu0 hv0 hprop02
    -- Every `x : V` with `u 0 x = 0` and `v 0 x = 0` has all 6 coordinates zero, hence `x = 0`!
    let ev : V →ₗ[K] (Fin 2 → K) :=
      { toFun := fun x => ![u 0 x, v 0 x]
        map_add' := fun x y => by ext i; fin_cases i <;> simp
        map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx0 : u 0 x = 0 := congrFun hx 0
      have hy0 : v 0 x = 0 := congrFun hx 1
      have hvanish : ∀ f ∈ Submodule.span K ({u 0, v 0} : Set (V →ₗ[K] K)), f x = 0 := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem g hg =>
          rcases hg with rfl | rfl
          · exact hx0
          · exact hy0
        | zero => simp
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | smul r _ _ ih => simp [ih]
      apply Subtype.ext
      apply Prod.ext
      · ext k; fin_cases k
        · exact hx0
        · exact hvanish _ hS1.1
        · exact hvanish _ hS2.1
      · ext k; fin_cases k
        · exact hy0
        · exact hvanish _ hS1.2
        · exact hvanish _ hS2.2
    have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
    rw [hV_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
    omega
  have hzero1 : ∀ x : V, u 1 x * v 1 x = 0 := fun x => by
    have h := hprop01 x; rw [hzero0 x] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (div_ne_zero h12 h20)
  have hzero2 : ∀ x : V, u 2 x * v 2 x = 0 := fun x => by
    have h := hprop02 x; rw [hzero0 x] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (div_ne_zero h12 h01)
  intro k
  have hk : ∀ x : V, u k x * v k x = 0 := by
    fin_cases k
    · exact hzero0
    · exact hzero1
    · exact hzero2
  rcases linearMap_mul_eq_zero_imp (u k) (v k) hk with hu | hv
  · left; intro x hx; exact congrArg (fun φ => φ ⟨x, hx⟩) hu
  · right; intro x hx; exact congrArg (fun φ => φ ⟨x, hx⟩) hv

end PermSlices.F3AndCremonaRigidity
