import PermSlices.N5Obstruction

/-!
# `PermSlices.GeneralNObstruction` (`n ≥ 5`): Certified Mod-4 Global Non-Existence

Standalone certificate file importing `PermSlices.N5Obstruction` (pure core Lean 4 + Mathlib,
zero `macro`/`syntax`/`notation`/`elab`, zero `sorry`, zero `native_decide`).

## Main Results
1. **`block_embed_descent`** (Lemma 5.3):
   Over ANY field `k` of characteristic `2` and any `m ≥ 1`, for any `A : Matrix (Fin m) (Fin m) k`
   and any `P, Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) k` with `P * Pinv = 1`,
   `deltaN (blockOne A) P Pinv ∈ LinearMap.range (linMapEff k (m + 1))` implies
   `∃ P' P'inv, P' * P'inv = 1 ∧ deltaN A P' P'inv ∈ LinearMap.range (linMapEff k m)`.
2. **`prop_2A_general_n_delta_not_mem_range`** (Theorem 5.4, Part 1a):
   For EVERY `n ≥ 5` and EVERY `P, Pinv : Matrix (Fin n) (Fin n) (ZMod 2)` with `P * Pinv = 1`,
   `deltaN (A0_gen_F2 n) P Pinv ∉ LinearMap.range (linMapEff (ZMod 2) n)`.
3. **`prop_2A_general_n_no_mod4_slice`** (Theorem 5.4, Part 1b):
   For EVERY `n ≥ 5` and EVERY `P, Pinv : Matrix (Fin n) (Fin n) (ZMod 4)` with `P * Pinv = 1`,
   there is NO linear matrix function `Y(t) = ∑_{i<j} t_{ij} D_{ij}` over `ZMod 4` such that
   `per_n(A0_gen_Z4 n + A0_gen_Z4 n * P * (U(t) + 2 Y(t)) * Pinv) = per_n(A0_gen_Z4 n)`
   identically in `(ZMod 4)[t_{ij}]`.
-/

namespace PermSlices.GeneralNObstruction

open Matrix Finset PermSlices.Core PermSlices.Mod4Linearization
  PermSlices.N5Obstruction

/-! ## Section 1: Block-Diagonal Embedding `A ⊕ (1)` and Borel Last-Row Clearing -/

/-- Block-diagonal embedding `A ⊕ (1)` from `M_m(R)` into `M_{m+1}(R)`. -/
def blockOne {R : Type*} [Zero R] [One R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < m then 0 else 1

lemma blockOne_castSucc_castSucc {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    blockOne A i.castSucc j.castSucc = A i j := by
  simp [blockOne, i.isLt, j.isLt]

lemma blockOne_castSucc_last {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    blockOne A i.castSucc (Fin.last m) = 0 := by
  simp [blockOne, i.isLt]

lemma blockOne_last_castSucc {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    blockOne A (Fin.last m) j.castSucc = 0 := by
  simp [blockOne, j.isLt]

lemma blockOne_last_last {R : Type*} [Zero R] [One R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    blockOne A (Fin.last m) (Fin.last m) = 1 := by
  simp [blockOne]

lemma blockOne_mul {R : Type*} [CommRing R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    blockOne A * blockOne B = blockOne (A * B) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc, blockOne_last_last, blockOne_last_last,
      blockOne_last_last, mul_one]
    have h0 : ∑ k : Fin m, blockOne A (Fin.last m) k.castSucc * blockOne B k.castSucc (Fin.last m) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [blockOne_last_castSucc, zero_mul]
    rw [h0, zero_add]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc, blockOne_last_castSucc, blockOne_last_castSucc,
      mul_zero, add_zero]
    exact Finset.sum_eq_zero fun k _ => by rw [blockOne_last_castSucc, zero_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc, blockOne_castSucc_last, blockOne_castSucc_last,
      zero_mul, add_zero]
    exact Finset.sum_eq_zero fun k _ => by rw [blockOne_castSucc_last, mul_zero]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc, blockOne_castSucc_last, zero_mul, add_zero,
      blockOne_castSucc_castSucc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [blockOne_castSucc_castSucc, blockOne_castSucc_castSucc]

lemma blockOne_one {R : Type*} [CommRing R] (m : ℕ) :
    blockOne (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [blockOne_last_last]
  · simp [blockOne_last_castSucc, Ne.symm (Fin.castSucc_ne_last j)]
  · simp [blockOne_castSucc_last, Fin.castSucc_ne_last i]
  · simp [blockOne_castSucc_castSucc, Matrix.one_apply, Fin.castSucc_inj]

/-- Existence of the leftmost nonzero index in a nonzero row `r : Fin n → k`. -/
lemma exists_leftmost_nonzero {k : Type*} [Zero k] {n : ℕ} (r : Fin n → k)
    (hr : ∃ j, r j ≠ 0) :
    ∃ kstar : Fin n, r kstar ≠ 0 ∧ ∀ j : Fin n, j < kstar → r j = 0 := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun j => r j ≠ 0)
  have hs : s.Nonempty := by
    rcases hr with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨s.min' hs, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  · intro j hj
    by_contra hne
    have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact absurd hj (not_lt.mpr (Finset.min'_le s j hmem))

/-- Upper-triangular Borel matrix clearing a row `r` (with leftmost nonzero at `kstar`) to `e_{kstar}^T`. -/
noncomputable def borelClear {k : Type*} [Field k] {n : ℕ} (r : Fin n → k) (kstar : Fin n) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j =>
    if i = kstar then
      if j = kstar then (r kstar)⁻¹
      else if kstar < j then -((r kstar)⁻¹ * r j)
      else 0
    else if i = j then 1 else 0

/-- Explicit inverse of `borelClear r kstar`, also upper-triangular. -/
noncomputable def borelClearInv {k : Type*} [Field k] {n : ℕ} (r : Fin n → k) (kstar : Fin n) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j =>
    if i = kstar then
      if j = kstar then r kstar
      else if kstar < j then r j
      else 0
    else if i = j then 1 else 0

lemma borelClear_upper {k : Type*} [Field k] {n : ℕ} (r : Fin n → k) (kstar : Fin n) :
    ∀ i j : Fin n, j < i → borelClear r kstar i j = 0 := by
  intro i j hji
  simp only [borelClear, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4
  · subst i; subst j; exact absurd hji (lt_irrefl _)
  · subst i; exact absurd (lt_trans hji h3) (lt_irrefl _)
  · rfl
  · subst i; exact absurd hji (lt_irrefl _)
  · rfl

lemma borelClearInv_upper {k : Type*} [Field k] {n : ℕ} (r : Fin n → k) (kstar : Fin n) :
    ∀ i j : Fin n, j < i → borelClearInv r kstar i j = 0 := by
  intro i j hji
  simp only [borelClearInv, Matrix.of_apply]
  split_ifs with h1 h2 h3 h4
  · subst i; subst j; exact absurd hji (lt_irrefl _)
  · subst i; exact absurd (lt_trans hji h3) (lt_irrefl _)
  · rfl
  · subst i; exact absurd hji (lt_irrefl _)
  · rfl

lemma borelClear_mul_inv {k : Type*} [Field k] {n : ℕ} (r : Fin n → k) (kstar : Fin n)
    (hr : r kstar ≠ 0) :
    borelClear r kstar * borelClearInv r kstar = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = kstar
  · subst i
    by_cases hj : kstar = j
    · subst j
      rw [Finset.sum_eq_single kstar]
      · simp [borelClear, borelClearInv, inv_mul_cancel₀ hr]
      · intro l _ hl
        simp [borelClear, borelClearInv, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hlt : kstar < j
      · have hne : j ≠ kstar := Ne.symm hj
        rw [show ∑ l : Fin n, borelClear r kstar kstar l * borelClearInv r kstar l j =
            borelClear r kstar kstar kstar * borelClearInv r kstar kstar j +
            borelClear r kstar kstar j * borelClearInv r kstar j j by
          rw [← Finset.sum_subset (s₁ := {kstar, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hj]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [borelClearInv, hl.1, hl.2]]
        simp [borelClear, borelClearInv, hj, hne, hlt]
      · simp only [hj, ite_false]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l = kstar
        · subst l; simp [borelClearInv, Ne.symm hj, hlt]
        · by_cases hlj : l = j
          · subst l; simp [borelClear, Ne.symm hj, hlt]
          · simp [borelClearInv, hl, hlj]
  · rw [Finset.sum_eq_single i]
    · simp [borelClear, borelClearInv, hi]
    · intro l _ hl
      simp [borelClear, hi, Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma borelClearInv_mul {k : Type*} [Field k] {n : ℕ} (r : Fin n → k) (kstar : Fin n)
    (hr : r kstar ≠ 0) :
    borelClearInv r kstar * borelClear r kstar = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i = kstar
  · subst i
    by_cases hj : kstar = j
    · subst j
      rw [Finset.sum_eq_single kstar]
      · simp [borelClear, borelClearInv, mul_inv_cancel₀ hr]
      · intro l _ hl
        simp [borelClear, borelClearInv, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hlt : kstar < j
      · have hne : j ≠ kstar := Ne.symm hj
        rw [show ∑ l : Fin n, borelClearInv r kstar kstar l * borelClear r kstar l j =
            borelClearInv r kstar kstar kstar * borelClear r kstar kstar j +
            borelClearInv r kstar kstar j * borelClear r kstar j j by
          rw [← Finset.sum_subset (s₁ := {kstar, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hj]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [borelClear, hl.1, hl.2]]
        simp [borelClear, borelClearInv, hj, hne, hlt, mul_neg, ← mul_assoc, mul_inv_cancel₀ hr]
      · simp only [hj, ite_false]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l = kstar
        · subst l; simp [borelClear, Ne.symm hj, hlt]
        · by_cases hlj : l = j
          · subst l; simp [borelClearInv, Ne.symm hj, hlt]
          · simp [borelClear, hl, hlj]
  · rw [Finset.sum_eq_single i]
    · simp [borelClear, borelClearInv, hi]
    · intro l _ hl
      simp [borelClearInv, hi, Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma row_mul_borelClear {k : Type*} [Field k] {n : ℕ} (P : Matrix (Fin n) (Fin n) k)
    (i0 kstar : Fin n) (hr : P i0 kstar ≠ 0) (hmin : ∀ j : Fin n, j < kstar → P i0 j = 0) :
    ∀ j : Fin n, (P * borelClear (P i0) kstar) i0 j = if j = kstar then 1 else 0 := by
  intro j
  rw [Matrix.mul_apply]
  by_cases hj : j = kstar
  · subst j
    simp only [ite_true]
    rw [Finset.sum_eq_single kstar]
    · simp [borelClear, mul_inv_cancel₀ hr]
    · intro l _ hl
      simp [borelClear, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, ite_false]
    by_cases hlt : kstar < j
    · rw [show ∑ l : Fin n, P i0 l * borelClear (P i0) kstar l j =
          P i0 kstar * borelClear (P i0) kstar kstar j +
          P i0 j * borelClear (P i0) kstar j j by
        rw [← Finset.sum_subset (s₁ := {kstar, j}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (Ne.symm hj)]
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [borelClear, hl.1, hl.2]]
      simp [borelClear, hj, hlt, mul_neg, ← mul_assoc, mul_inv_cancel₀ hr]
    · have hjlt : j < kstar := lt_of_le_of_ne (not_lt.mp hlt) hj
      rw [Finset.sum_eq_single j]
      · rw [hmin j hjlt, zero_mul]
      · intro l _ hl
        by_cases hlk : l = kstar
        · subst l; simp [borelClear, hj, hlt]
        · simp [borelClear, hlk, hl]
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: Submatrix Inverse & `oddperm` of Block-Upper Matrix -/

lemma submat_mul_inv {k : Type*} [CommRing k] {m : ℕ}
    (P Q : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (kstar : Fin (m + 1))
    (hPQ : P * Q = 1)
    (hlast : ∀ j : Fin (m + 1), P (Fin.last m) j = if j = kstar then 1 else 0) :
    (P.submatrix Fin.castSucc kstar.succAbove) * (Q.submatrix kstar.succAbove Fin.castSucc) = 1 := by
  have hQrow : ∀ j : Fin (m + 1), Q kstar j = if j = Fin.last m then 1 else 0 := by
    intro j
    have h1 := congrFun (congrFun hPQ (Fin.last m)) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [Finset.sum_eq_single kstar] at h1
    · simp only [hlast, ite_true, one_mul] at h1
      rw [h1]; by_cases hj : j = Fin.last m <;> simp [hj, eq_comm]
    · intro l _ hl; simp [hlast, hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 := congrFun (congrFun hPQ i.castSucc) j.castSucc
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  have hcast : (i.castSucc = j.castSucc) ↔ (i = j) := Fin.castSucc_inj
  simp only [hcast] at h1
  rw [← h1]
  rw [Fin.sum_univ_succAbove _ kstar]
  have h0 : P i.castSucc kstar * Q kstar j.castSucc = 0 := by
    rw [hQrow j.castSucc]; simp [Fin.castSucc_ne_last j]
  rw [h0, zero_add]
  rfl

/-- `oddperm` commutes with any ring homomorphism. -/
lemma oddperm_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    f (oddperm M) = oddperm (M.map f) := by
  simp only [oddperm, map_sum, map_prod, Matrix.map_apply]

/-- `oddperm` of a matrix whose last row is `e_{last}^T` equals `oddperm` of its leading `m × m` block. -/
lemma oddperm_blockUpper {S : Type*} [CommRing S] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (hlast : ∀ j : Fin (m + 1), M (Fin.last m) j = if j = Fin.last m then 1 else 0) :
    oddperm M = oddperm (M.submatrix Fin.castSucc Fin.castSucc) := by
  classical
  simp only [oddperm]
  -- First restrict the LHS sum to permutations fixing `Fin.last m`
  have hrestrict :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => Equiv.Perm.sign σ = -1),
        ∏ i : Fin (m + 1), M (σ i) i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
          Equiv.Perm.sign σ = -1 ∧ σ (Fin.last m) = Fin.last m),
        ∏ i : Fin (m + 1), M (σ i) i := by
    symm
    refine Finset.sum_subset (fun σ hσ => ?_) (fun σ hσ hnot => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hnot
      have hne : σ.symm (Fin.last m) ≠ Fin.last m := fun heq =>
        hnot ⟨hσ, by calc σ (Fin.last m) = σ (σ.symm (Fin.last m)) := congrArg σ heq.symm
          _ = Fin.last m := Equiv.apply_symm_apply σ _⟩
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm (Fin.last m))) ?_
      rw [Equiv.apply_symm_apply, hlast]; simp [hne]
  rw [hrestrict]
  let eSub : Fin m ≃ {x : Fin (m + 1) // x ≠ Fin.last m} :=
    { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun x => ⟨x.1.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt)
        (fun h => x.2 (Fin.ext h))⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun x => Subtype.ext (Fin.ext rfl) }
  let fixEmb : Equiv.Perm (Fin m) ↪ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun τ => Equiv.Perm.extendDomain τ eSub
      inj' := fun τ₁ τ₂ h => by
        apply Equiv.ext
        intro i
        have hi := congrFun (congrArg DFunLike.coe h) i.castSucc
        have h1 : Equiv.Perm.extendDomain τ₁ eSub (eSub i).1 = (eSub (τ₁ i)).1 :=
          Equiv.Perm.extendDomain_apply_image τ₁ eSub i
        have h2 : Equiv.Perm.extendDomain τ₂ eSub (eSub i).1 = (eSub (τ₂ i)).1 :=
          Equiv.Perm.extendDomain_apply_image τ₂ eSub i
        change Equiv.Perm.extendDomain τ₁ eSub (eSub i).1 =
          Equiv.Perm.extendDomain τ₂ eSub (eSub i).1 at hi
        rw [h1, h2] at hi
        exact Fin.castSucc_injective m hi }
  have hfix_last : ∀ τ : Equiv.Perm (Fin m), fixEmb τ (Fin.last m) = Fin.last m := fun τ =>
    Equiv.Perm.extendDomain_apply_not_subtype τ eSub (not_not.mpr rfl)
  have hfix_cast : ∀ (τ : Equiv.Perm (Fin m)) (i : Fin m), fixEmb τ i.castSucc = (τ i).castSucc :=
    fun τ i => Equiv.Perm.extendDomain_apply_image τ eSub i
  have hfix_sign : ∀ τ : Equiv.Perm (Fin m), Equiv.Perm.sign (fixEmb τ) = Equiv.Perm.sign τ :=
    fun τ => Equiv.Perm.sign_extendDomain τ eSub
  symm
  refine Finset.sum_nbij fixEmb ?_ ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact ⟨by rw [hfix_sign, hτ], hfix_last τ⟩
  · intro τ₁ _ τ₂ _ h; exact fixEmb.injective h
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨hsign, hlastσ⟩
    have hne : ∀ i : Fin m, σ i.castSucc ≠ Fin.last m := fun i h =>
      Fin.castSucc_ne_last i (σ.injective (h.trans hlastσ.symm))
    have hne_symm : ∀ i : Fin m, σ.symm i.castSucc ≠ Fin.last m := fun i h =>
      Fin.castSucc_ne_last i (σ.symm.injective (h.trans (by
        calc Fin.last m = σ.symm (σ (Fin.last m)) := (Equiv.symm_apply_apply σ _).symm
          _ = σ.symm (Fin.last m) := congrArg σ.symm hlastσ)))
    let τ : Equiv.Perm (Fin m) :=
      { toFun := fun i => eSub.symm ⟨σ i.castSucc, hne i⟩
        invFun := fun i => eSub.symm ⟨σ.symm i.castSucc, hne_symm i⟩
        left_inv := fun i => by
          apply Fin.castSucc_injective m
          change (eSub (eSub.symm _)).1 = i.castSucc
          rw [Equiv.apply_symm_apply]
          have hval : (eSub (eSub.symm ⟨σ i.castSucc, hne i⟩)).1 = σ i.castSucc :=
            congrArg Subtype.val (Equiv.apply_symm_apply eSub _)
          change σ.symm (eSub (eSub.symm ⟨σ i.castSucc, hne i⟩)).1 = i.castSucc
          rw [hval, Equiv.symm_apply_apply]
        right_inv := fun i => by
          apply Fin.castSucc_injective m
          change (eSub (eSub.symm _)).1 = i.castSucc
          rw [Equiv.apply_symm_apply]
          have hval : (eSub (eSub.symm ⟨σ.symm i.castSucc, hne_symm i⟩)).1 = σ.symm i.castSucc :=
            congrArg Subtype.val (Equiv.apply_symm_apply eSub _)
          change σ (eSub (eSub.symm ⟨σ.symm i.castSucc, hne_symm i⟩)).1 = i.castSucc
          rw [hval, Equiv.apply_symm_apply] }
    have hfix_eq : fixEmb τ = σ := by
      apply Equiv.ext
      intro x
      refine Fin.lastCases ?_ ?_ x
      · rw [hfix_last, hlastσ]
      · intro i
        rw [hfix_cast]
        exact congrArg Subtype.val (Equiv.apply_symm_apply eSub ⟨σ i.castSucc, hne i⟩)
    exact ⟨τ, by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hfix_sign, hfix_eq, hsign], hfix_eq⟩
  · intro τ _
    rw [Fin.prod_univ_castSucc, hfix_last, hlast]
    simp only [ite_true, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfix_cast]; rfl

/-! ## Section 3: Variable-Restriction Homomorphism `ρ_{k*}` and Image Compatibility -/

/-- Order-preserving partial inverse of `kstar.succAbove`: maps `i ≠ kstar` to `Fin m`. -/
def predIdx {m : ℕ} (kstar i : Fin (m + 1)) (h : i ≠ kstar) : Fin m :=
  if hlt : i.val < kstar.val then ⟨i.val, by omega⟩
  else ⟨i.val - 1, by
    have hne : i.val ≠ kstar.val := fun hv => h (Fin.ext hv)
    omega⟩

lemma succAbove_predIdx {m : ℕ} (kstar i : Fin (m + 1)) (h : i ≠ kstar) :
    kstar.succAbove (predIdx kstar i h) = i := by
  have hne : i.val ≠ kstar.val := fun hv => h (Fin.ext hv)
  ext
  by_cases hlt : i.val < kstar.val
  · simp [predIdx, hlt, Fin.succAbove, Fin.lt_def]
  · simp only [predIdx, hlt, dite_false, Fin.succAbove]
    have hge : ¬ ((⟨i.val - 1, by omega⟩ : Fin m).castSucc < kstar) := by
      simp only [Fin.lt_def, Fin.val_castSucc]; omega
    simp only [hge, ite_false, Fin.val_succ]
    omega

lemma predIdx_succAbove {m : ℕ} (kstar : Fin (m + 1)) (j : Fin m) :
    predIdx kstar (kstar.succAbove j) (Fin.succAbove_ne kstar j) = j := by
  apply kstar.succAbove_right_injective
  exact succAbove_predIdx kstar (kstar.succAbove j) (Fin.succAbove_ne kstar j)

lemma predIdx_lt_iff {m : ℕ} (kstar i j : Fin (m + 1)) (hi : i ≠ kstar) (hj : j ≠ kstar) :
    predIdx kstar i hi < predIdx kstar j hj ↔ i < j := by
  constructor
  · intro h
    have := Fin.strictMono_succAbove kstar h
    rwa [succAbove_predIdx, succAbove_predIdx] at this
  · intro h
    have h1 : kstar.succAbove (predIdx kstar i hi) < kstar.succAbove (predIdx kstar j hj) := by
      rwa [succAbove_predIdx, succAbove_predIdx]
    exact (Fin.strictMono_succAbove kstar).lt_iff_lt.mp h1

lemma predIdx_le_iff {m : ℕ} (kstar i j : Fin (m + 1)) (hi : i ≠ kstar) (hj : j ≠ kstar) :
    predIdx kstar i hi ≤ predIdx kstar j hj ↔ i ≤ j := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, predIdx_lt_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; have := congrArg kstar.succAbove h; rwa [succAbove_predIdx, succAbove_predIdx] at this
  · rintro (h | h)
    · exact Or.inl h
    · right; subst h; rfl

/-- Evaluation `k`-algebra homomorphism `ρ_{k*}` setting all variables touching `kstar` to `0`
and relabeling remaining variables via `predIdx`. -/
noncomputable def restrictVertex (k : Type*) [CommRing k] {m : ℕ} (kstar : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) k →ₐ[k] MvPolynomial (Fin m × Fin m) k :=
  MvPolynomial.aeval fun p =>
    if h1 : p.1 = kstar then 0
    else if h2 : p.2 = kstar then 0
    else MvPolynomial.X (predIdx kstar p.1 h1, predIdx kstar p.2 h2)

lemma strictUpperU_map_restrictVertex (k : Type*) [CommRing k] {m : ℕ} (kstar : Fin (m + 1))
    (i j : Fin (m + 1)) :
    restrictVertex k kstar (strictUpperU k (m + 1) i j) =
      if hi : i = kstar then 0
      else if hj : j = kstar then 0
      else strictUpperU k m (predIdx kstar i hi) (predIdx kstar j hj) := by
  by_cases hi : i = kstar
  · subst i; simp only [dite_true, strictUpperU, Matrix.of_apply]; split_ifs <;> simp [restrictVertex]
  · by_cases hj : j = kstar
    · subst j; simp only [hi, dite_false, dite_true, strictUpperU, Matrix.of_apply]; split_ifs <;> simp [restrictVertex, hi]
    · simp only [hi, hj, dite_false, strictUpperU, Matrix.of_apply]
      by_cases hlt : i < j
      · have hlt' : predIdx kstar i hi < predIdx kstar j hj := (predIdx_lt_iff kstar i j hi hj).mpr hlt
        simp [hlt, hlt', restrictVertex, hi, hj]
      · have hlt' : ¬ (predIdx kstar i hi < predIdx kstar j hj) := by
          rwa [predIdx_lt_iff]
        simp [hlt, hlt']

lemma strictUpperU_pow_map_restrictVertex (k : Type*) [CommRing k] {m : ℕ} (kstar : Fin (m + 1)) :
    ∀ (r : ℕ) (i j : Fin (m + 1)),
      restrictVertex k kstar ((strictUpperU k (m + 1) ^ r) i j) =
        if hi : i = kstar then
          if j = kstar ∧ r = 0 then 1 else 0
        else if hj : j = kstar then 0
        else (strictUpperU k m ^ r) (predIdx kstar i hi) (predIdx kstar j hj) := by
  intro r
  induction r with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    by_cases hi : i = kstar
    · subst i; by_cases hj : j = kstar
      · subst j; simp
      · simp [hj, Ne.symm hj]
    · by_cases hj : j = kstar
      · subst j; simp [hi]
      · simp only [hi, hj, dite_false]
        have heq : (i = j) ↔ (predIdx kstar i hi = predIdx kstar j hj) := by
          constructor
          · intro h; subst h; rfl
          · intro h; have := congrArg kstar.succAbove h; rwa [succAbove_predIdx, succAbove_predIdx] at this
        split_ifs <;> simp_all
  | succ r ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, map_sum]
    simp only [map_mul, ih, strictUpperU_map_restrictVertex]
    by_cases hi : i = kstar
    · subst i
      simp only [dite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = kstar
      · subst l; simp
      · simp [hl]
    · by_cases hj : j = kstar
      · subst j
        simp only [hi, dite_false, dite_true]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l = kstar
        · subst l; simp
        · simp [hl]
      · simp only [hi, hj, dite_false, pow_succ, Matrix.mul_apply]
        rw [Fin.sum_univ_succAbove _ kstar]
        simp only [dite_true, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [Fin.succAbove_ne, predIdx_succAbove]

lemma restrictVertex_pathMat (k : Type*) [CommRing k] {m : ℕ} (kstar : Fin (m + 1))
    (u v : Fin (m + 1)) :
    restrictVertex k kstar (pathMat k (m + 1) u v) =
      if hu : u = kstar then
        if v = kstar then 1 else 0
      else if hv : v = kstar then 0
      else pathMat k m (predIdx kstar u hu) (predIdx kstar v hv) := by
  simp only [pathMat, Matrix.sum_apply, map_sum]
  by_cases hu : u = kstar
  · subst u
    simp only [dite_true]
    rw [Finset.sum_eq_single 0]
    · rw [strictUpperU_pow_map_restrictVertex]; simp
    · intro r _ hr
      rw [strictUpperU_pow_map_restrictVertex]; simp [hr]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
  · by_cases hv : v = kstar
    · subst v
      simp only [hu, dite_false, dite_true]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [strictUpperU_pow_map_restrictVertex]; simp [hu]
    · simp only [hu, hv, dite_false]
      rw [Finset.sum_range_succ]
      have htop : restrictVertex k kstar ((strictUpperU k (m + 1) ^ m) u v) = 0 := by
        rw [strictUpperU_pow_map_restrictVertex]
        simp only [hu, hv, dite_false, strictUpperU_pow_n_eq_zero k m, Matrix.zero_apply]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [strictUpperU_pow_map_restrictVertex]
      simp [hu, hv]

lemma restrictVertex_mem_range_linMapEff (k : Type*) [CommRing k] {m : ℕ} (hm : 1 ≤ m)
    (kstar : Fin (m + 1)) (c : Edge (m + 1) × PairLE (m + 1) → k) :
    restrictVertex k kstar (linMapEff k (m + 1) c) ∈ LinearMap.range (linMapEff k m) := by
  classical
  have hsum : linMapEff k (m + 1) c =
      ∑ x : Edge (m + 1) × PairLE (m + 1),
        c x • (MvPolynomial.X x.1.1 * pathMat k (m + 1) x.2.1.1 x.2.1.2) := by
    simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun ⟨⟨⟨i, j⟩, hij⟩, ⟨⟨u, v⟩, huv⟩⟩ _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [map_mul, restrictVertex_pathMat]
  by_cases hi : i = kstar
  · subst i; simp [restrictVertex]
  · by_cases hj : j = kstar
    · subst j; simp [restrictVertex, hi]
    · have hX : restrictVertex k kstar (MvPolynomial.X (i, j)) =
          MvPolynomial.X (predIdx kstar i hi, predIdx kstar j hj) := by
        simp [restrictVertex, hi, hj]
      rw [hX]
      let e' : Edge m := ⟨(predIdx kstar i hi, predIdx kstar j hj), (predIdx_lt_iff kstar i j hi hj).mpr hij⟩
      by_cases hu : u = kstar
      · subst u
        by_cases hv : v = kstar
        · subst v
          simp only [dite_true, ite_true, mul_one]
          let p0 : PairLE m := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩
          refine ⟨Pi.single (e', p0) 1, ?_⟩
          simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single (e', p0)]
          · simp [e', p0, pathMat_diag]
          · intro y _ hy; simp [Pi.single_eq_of_ne hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hv]
      · by_cases hv : v = kstar
        · subst v; simp [hu]
        · simp only [hu, hv, dite_false]
          let p' : PairLE m := ⟨(predIdx kstar u hu, predIdx kstar v hv), (predIdx_le_iff kstar u v hu hv).mpr huv⟩
          refine ⟨Pi.single (e', p') 1, ?_⟩
          simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single (e', p')]
          · simp [e', p']
          · intro y _ hy; simp [Pi.single_eq_of_ne hy]
          · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 4: Inductive Block-Embedding Descent (Lemma 5.3) & General `n ≥ 5` (Theorem 5.4) -/

/-- **Lemma 5.3 (Inductive Block-Embedding Descent)**:
Over ANY field `k` of characteristic `2` and any `m ≥ 1`, if `Δ_{m+1}(A ⊕ (1), P, Pinv) ∈ Im(ℒ_eff)`,
then there exists `P', P'inv ∈ GL_m(k)` such that `Δ_m(A, P', P'inv) ∈ Im(ℒ_eff)`. -/
theorem block_embed_descent {k : Type*} [Field k] [CharP k 2] {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin m) (Fin m) k)
    (P Pinv : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (hPP : P * Pinv = 1)
    (hmem : deltaN (blockOne A) P Pinv ∈ LinearMap.range (linMapEff k (m + 1))) :
    ∃ P' P'inv : Matrix (Fin m) (Fin m) k,
      P' * P'inv = 1 ∧ deltaN A P' P'inv ∈ LinearMap.range (linMapEff k m) := by
  -- Step 1: Row `Fin.last m` of `P` is nonzero
  have hrow_ne : ∃ j : Fin (m + 1), P (Fin.last m) j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := congrFun (congrFun hPP (Fin.last m)) (Fin.last m)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ j : Fin (m + 1), P (Fin.last m) j * Pinv j (Fin.last m) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
    rw [h0] at h1
    exact zero_ne_one h1
  rcases exists_leftmost_nonzero (P (Fin.last m)) hrow_ne with ⟨kstar, hk_ne, hk_min⟩
  -- Step 2: Clear row `Fin.last m` of `P` via upper-triangular Borel matrix `B`
  let B := borelClear (P (Fin.last m)) kstar
  let Binv := borelClearInv (P (Fin.last m)) kstar
  have hBB : B * Binv = 1 := borelClear_mul_inv (P (Fin.last m)) kstar hk_ne
  have hBB' : Binv * B = 1 := borelClearInv_mul (P (Fin.last m)) kstar hk_ne
  have hmem_tilde : deltaN (blockOne A) (P * B) (Binv * Pinv) ∈ LinearMap.range (linMapEff k (m + 1)) :=
    (mem_range_linMapEff_borel_inv (blockOne A) P Pinv B Binv hBB hBB'
      (borelClear_upper _ _) (borelClearInv_upper _ _)).mpr hmem
  let Ptilde := P * B
  let Q := Binv * Pinv
  have hPQ : Ptilde * Q = 1 := by
    show (P * B) * (Binv * Pinv) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B Binv Pinv, hBB, Matrix.one_mul, hPP]
  have hlast_Ptilde : ∀ j : Fin (m + 1), Ptilde (Fin.last m) j = if j = kstar then 1 else 0 :=
    row_mul_borelClear P (Fin.last m) kstar hk_ne hk_min
  -- Step 3: Extract `(m × m)` invertible submatrix `(P', Q')`
  let P' : Matrix (Fin m) (Fin m) k := Ptilde.submatrix Fin.castSucc kstar.succAbove
  let Q' : Matrix (Fin m) (Fin m) k := Q.submatrix kstar.succAbove Fin.castSucc
  have hP'Q' : P' * Q' = 1 := submat_mul_inv Ptilde Q kstar hPQ hlast_Ptilde
  refine ⟨P', Q', hP'Q', ?_⟩
  -- Step 4: Apply `ρ_{k*} = restrictVertex k kstar` to `hmem_tilde`
  rcases hmem_tilde with ⟨c, hc⟩
  have hrho_mem : restrictVertex k kstar (deltaN (blockOne A) Ptilde Q) ∈ LinearMap.range (linMapEff k m) := by
    rw [← hc]
    exact restrictVertex_mem_range_linMapEff k hm kstar c
  suffices hdelta_eq : restrictVertex k kstar (deltaN (blockOne A) Ptilde Q) = deltaN A P' Q' by
    rwa [← hdelta_eq]
  have hrhoC : ∀ x : k, restrictVertex k kstar (MvPolynomial.C x) = MvPolynomial.C x := fun x => by
    simp [restrictVertex]
  simp only [deltaN, map_sub, hrhoC]
  have hconst : oddperm (blockOne A) = oddperm A := by
    have h1 := oddperm_blockUpper (blockOne A) (fun j => by
      refine Fin.lastCases ?_ ?_ j
      · simp [blockOne_last_last]
      · intro i; simp [blockOne_last_castSucc, Fin.castSucc_ne_last])
    rw [h1]; congr 1; ext i j; exact blockOne_castSucc_castSucc A i j
  rw [hconst]
  congr 1
  -- Main term: `restrictVertex k kstar (oddperm M_{m+1}) = oddperm M_m`
  rw [show (restrictVertex k kstar) (oddperm ((blockOne A).map MvPolynomial.C +
      (blockOne A * Ptilde).map MvPolynomial.C * strictUpperU k (m + 1) * Q.map MvPolynomial.C)) =
      oddperm (((blockOne A).map MvPolynomial.C +
      (blockOne A * Ptilde).map MvPolynomial.C * strictUpperU k (m + 1) * Q.map MvPolynomial.C).map
      (restrictVertex k kstar).toRingHom) from oddperm_map (restrictVertex k kstar).toRingHom _]
  set M := ((blockOne A).map MvPolynomial.C +
      (blockOne A * Ptilde).map MvPolynomial.C * strictUpperU k (m + 1) * Q.map MvPolynomial.C).map
      (restrictVertex k kstar).toRingHom
  have hM_entry : ∀ r c : Fin (m + 1), M r c =
      MvPolynomial.C (blockOne A r c) +
      ∑ x : Fin (m + 1), (∑ y : Fin (m + 1),
        MvPolynomial.C ((blockOne A * Ptilde) r y) *
          restrictVertex k kstar (strictUpperU k (m + 1) y x)) * MvPolynomial.C (Q x c) := by
    intro r c
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrhoC]
  have hM_last : ∀ j : Fin (m + 1), M (Fin.last m) j = if j = Fin.last m then 1 else 0 := by
    intro j
    rw [hM_entry]
    have hAP_last : ∀ a : Fin (m + 1), (blockOne A * Ptilde) (Fin.last m) a = if a = kstar then 1 else 0 := by
      intro a
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have h0 : ∑ i : Fin m, blockOne A (Fin.last m) i.castSucc * Ptilde i.castSucc a = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [blockOne_last_castSucc, zero_mul]
      rw [h0, zero_add, blockOne_last_last, one_mul, hlast_Ptilde]
    have hU0 : ∑ x : Fin (m + 1),
        (∑ y : Fin (m + 1), MvPolynomial.C ((blockOne A * Ptilde) (Fin.last m) y) *
          restrictVertex k kstar (strictUpperU k (m + 1) y x)) * MvPolynomial.C (Q x j) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hinner : ∑ y : Fin (m + 1), MvPolynomial.C ((blockOne A * Ptilde) (Fin.last m) y) *
          restrictVertex k kstar (strictUpperU k (m + 1) y x) = 0 := by
        rw [Finset.sum_eq_single kstar]
        · rw [strictUpperU_map_restrictVertex]; simp
        · intro y _ hy; rw [hAP_last y]; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, zero_mul]
    rw [hU0, add_zero]
    refine Fin.lastCases ?_ ?_ j
    · simp [blockOne_last_last]
    · intro i; simp [blockOne_last_castSucc, Fin.castSucc_ne_last]
  rw [oddperm_blockUpper M hM_last]
  congr 1
  apply Matrix.ext
  intro i j
  rw [Matrix.submatrix_apply, hM_entry, blockOne_castSucc_castSucc]
  rw [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply]
  congr 1
  rw [Fin.sum_univ_succAbove _ kstar]
  have hx_kstar : (∑ y : Fin (m + 1), MvPolynomial.C ((blockOne A * Ptilde) i.castSucc y) *
      restrictVertex k kstar (strictUpperU k (m + 1) y kstar)) *
      MvPolynomial.C (Q kstar j.castSucc) = 0 := by
    have hinner : ∑ y : Fin (m + 1), MvPolynomial.C ((blockOne A * Ptilde) i.castSucc y) *
        restrictVertex k kstar (strictUpperU k (m + 1) y kstar) = 0 :=
      Finset.sum_eq_zero fun y _ => by
        rw [strictUpperU_map_restrictVertex]
        by_cases hy : y = kstar <;> simp [hy]
    rw [hinner, zero_mul]
  rw [hx_kstar, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Matrix.map_apply]
  congr 1
  rw [Fin.sum_univ_succAbove _ kstar]
  have hy_kstar : MvPolynomial.C ((blockOne A * Ptilde) i.castSucc kstar) *
      restrictVertex k kstar (strictUpperU k (m + 1) kstar (kstar.succAbove b)) = 0 := by
    rw [strictUpperU_map_restrictVertex]; simp
  rw [hy_kstar, zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.map_apply, strictUpperU_map_restrictVertex]
  simp only [Fin.succAbove_ne, dite_false, predIdx_succAbove]
  congr 2
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, blockOne_castSucc_last, zero_mul, add_zero, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [blockOne_castSucc_castSucc]; rfl

/-! ## Section 5: Explicit Family `A_0^{(n)} = A_0^{(5)} ⊕ I_{n-5}` and Theorem 5.4 (`n ≥ 5`) -/

/-- General-`n` unimodular base point `A_0^{(n)} := A_0^{(5)} ⊕ I_{n-5} ∈ SL_n(ZMod 4)` for `n ≥ 5`. -/
def A0_gen_Z4 (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 4) :=
  Matrix.of fun i j =>
    if hi : i.val < 5 then
      if hj : j.val < 5 then A0_5_Z4 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Mod-2 reduction `Ā_0^{(n)} := Ā_0^{(5)} ⊕ I_{n-5} ∈ GL_n(ZMod 2)` for `n ≥ 5`. -/
def A0_gen_F2 (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if hi : i.val < 5 then
      if hj : j.val < 5 then A0_5_F2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

/-- Explicit inverse of `A0_gen_Z4 n` over `ZMod 4`. -/
def A0_gen_Z4_inv (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 4) :=
  Matrix.of fun i j =>
    if hi : i.val < 5 then
      if hj : j.val < 5 then A0_5_Z4_inv ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if i = j then 1 else 0

lemma A0_gen_F2_five : A0_gen_F2 5 = A0_5_F2 := by
  ext i j; simp [A0_gen_F2]

lemma A0_gen_Z4_five : A0_gen_Z4 5 = A0_5_Z4 := by
  ext i j; simp [A0_gen_Z4]

lemma A0_gen_Z4_inv_five : A0_gen_Z4_inv 5 = A0_5_Z4_inv := by
  ext i j; simp [A0_gen_Z4_inv]

lemma A0_gen_F2_succ (m : ℕ) (hm : 5 ≤ m) :
    A0_gen_F2 (m + 1) = blockOne (A0_gen_F2 m) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [A0_gen_F2, blockOne_last_last, show ¬ (m < 5) by omega]
  · simp [A0_gen_F2, blockOne_last_castSucc, show ¬ (m < 5) by omega, Ne.symm (Fin.castSucc_ne_last j)]
  · rw [blockOne_castSucc_last]
    simp only [A0_gen_F2, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · exact absurd h3 (Fin.castSucc_ne_last i)
    · rfl
  · rw [blockOne_castSucc_castSucc]
    simp [A0_gen_F2, Fin.castSucc_inj]

lemma A0_gen_Z4_succ (m : ℕ) (hm : 5 ≤ m) :
    A0_gen_Z4 (m + 1) = blockOne (A0_gen_Z4 m) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [A0_gen_Z4, blockOne_last_last, show ¬ (m < 5) by omega]
  · simp [A0_gen_Z4, blockOne_last_castSucc, show ¬ (m < 5) by omega, Ne.symm (Fin.castSucc_ne_last j)]
  · rw [blockOne_castSucc_last]
    simp only [A0_gen_Z4, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · exact absurd h3 (Fin.castSucc_ne_last i)
    · rfl
  · rw [blockOne_castSucc_castSucc]
    simp [A0_gen_Z4, Fin.castSucc_inj]

lemma A0_gen_Z4_inv_succ (m : ℕ) (hm : 5 ≤ m) :
    A0_gen_Z4_inv (m + 1) = blockOne (A0_gen_Z4_inv m) := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [A0_gen_Z4_inv, blockOne_last_last, show ¬ (m < 5) by omega]
  · simp [A0_gen_Z4_inv, blockOne_last_castSucc, show ¬ (m < 5) by omega, Ne.symm (Fin.castSucc_ne_last j)]
  · rw [blockOne_castSucc_last]
    simp only [A0_gen_Z4_inv, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs with h1 h2 h3
    · omega
    · rfl
    · exact absurd h3 (Fin.castSucc_ne_last i)
    · rfl
  · rw [blockOne_castSucc_castSucc]
    simp [A0_gen_Z4_inv, Fin.castSucc_inj]

lemma A0_gen_Z4_mul_inv (n : ℕ) (hn : 5 ≤ n) :
    A0_gen_Z4 n * A0_gen_Z4_inv n = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [A0_gen_Z4_five, A0_gen_Z4_inv_five]
    exact A0_5_Z4_mul_inv
  | succ m hm ih =>
    rw [A0_gen_Z4_succ m hm, A0_gen_Z4_inv_succ m hm, blockOne_mul, ih, blockOne_one]

lemma A0_gen_Z4_map_eq (n : ℕ) :
    (A0_gen_Z4 n).map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) = A0_gen_F2 n := by
  ext i j
  simp only [Matrix.map_apply, A0_gen_Z4, A0_gen_F2, Matrix.of_apply]
  split_ifs with hi hj hEq
  · have h := congrFun (congrFun A0_5_Z4_map_eq ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simpa [Matrix.map_apply] using h
  · simp
  · simp
  · simp

/-- **Theorem 5.4 (Part 1a — Global Mod-2 Obstruction for ALL `n ≥ 5`)**:
For EVERY `n ≥ 5` and EVERY invertible `P ∈ GL_n(ZMod 2)` (`P * Pinv = 1`),
`deltaN (A0_gen_F2 n) P Pinv ∉ LinearMap.range (linMapEff (ZMod 2) n)`. -/
theorem prop_2A_general_n_delta_not_mem_range (n : ℕ) (hn : 5 ≤ n)
    (P Pinv : Matrix (Fin n) (Fin n) (ZMod 2)) (hPP : P * Pinv = 1) :
    deltaN (A0_gen_F2 n) P Pinv ∉ LinearMap.range (linMapEff (ZMod 2) n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [A0_gen_F2_five]
    exact prop_2A_delta5_not_mem_range P Pinv hPP
  | succ m hm ih =>
    intro hmem
    rw [A0_gen_F2_succ m hm] at hmem
    rcases block_embed_descent (by omega : 1 ≤ m) (A0_gen_F2 m) P Pinv hPP hmem with
      ⟨P', P'inv, hP'P', hmem'⟩
    exact ih P' P'inv hP'P' hmem'

/-- **Theorem 5.4 (Part 1b — Global Mod-4 Non-Existence for ALL `n ≥ 5`)**:
For EVERY `n ≥ 5` and EVERY invertible `P ∈ GL_n(ZMod 4)` (`P * Pinv = 1`),
there is NO linear matrix function `Y(t) = ∑_{i<j} t_{ij} D_{ij}` over `ZMod 4` such that
`per_n(A_0^{(n)} + A_0^{(n)} P (U(t) + 2 Y(t)) Pinv) = per_n(A_0^{(n)})` in `(ZMod 4)[t_{ij}]`. -/
theorem prop_2A_general_n_no_mod4_slice (n : ℕ) (hn : 5 ≤ n)
    (P Pinv : Matrix (Fin n) (Fin n) (ZMod 4)) (hPP : P * Pinv = 1) :
    ¬ ∃ D : Edge n → Matrix (Fin n) (Fin n) (ZMod 4),
      let Y : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod 4)) :=
        ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) (ZMod 4)) • (D e).map MvPolynomial.C
      let X : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) (ZMod 4)) :=
        (A0_gen_Z4 n).map (MvPolynomial.C (σ := Fin n × Fin n)) * P.map (MvPolynomial.C (σ := Fin n × Fin n)) *
          (strictUpperU (ZMod 4) n + (2 : MvPolynomial (Fin n × Fin n) (ZMod 4)) • Y) *
          Pinv.map (MvPolynomial.C (σ := Fin n × Fin n))
      ((A0_gen_Z4 n).map (MvPolynomial.C (σ := Fin n × Fin n)) + X).permanent =
        ((A0_gen_Z4 n).map (MvPolynomial.C (σ := Fin n × Fin n))).permanent := by
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hπ_surj : Function.Surjective π := by
    intro y; fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have h2_iff : ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 ↔ π x = 0 := by
    intro x; fin_cases x <;> decide
  have hA0_unit : IsUnit (A0_gen_Z4 n).det := by
    have hdet : (A0_gen_Z4 n).det * (A0_gen_Z4_inv n).det = 1 := by
      rw [← Matrix.det_mul, A0_gen_Z4_mul_inv n hn, Matrix.det_one]
    exact IsUnit.of_mul_eq_one _ hdet
  rw [prop_1_lift_iff_mem_range_linMapEff π hπ_surj h2_iff (A0_gen_Z4 n) P Pinv hA0_unit hPP]
  rw [A0_gen_Z4_map_eq n]
  have hPP2 : P.map π * Pinv.map π = 1 := by
    rw [← Matrix.map_mul, hPP, Matrix.map_one π (map_zero π) (map_one π)]
  exact prop_2A_general_n_delta_not_mem_range n hn (P.map π) (Pinv.map π) hPP2

end PermSlices.GeneralNObstruction
