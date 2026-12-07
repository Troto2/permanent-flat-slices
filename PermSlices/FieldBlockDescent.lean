import Mathlib

/-!
# `PermSlices.FieldBlockDescent`: Lossless Block-Embedding Descent Over an Arbitrary Field

Pure core Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Certified Theorems
1. **`permanent_blockEmbedOne`**, **`permCofactor_blockEmbedOne`**, **`det_permCofactor_blockEmbedOne`**:
   For any commutative ring `R` and `A : Matrix (Fin (m + 1)) (Fin (m + 1)) R`,
   the block embedding `Ã = A ⊕ (1)` satisfies:
   - `per(Ã) = per(A)`
   - `C(Ã) = C(A) ⊕ (per(A))`
   - `det C(Ã) = det C(A) * per(A)`.
2. **`permanent_block_expansion`**:
   For any commutative ring `R` and any `(m + 2) × (m + 2)` matrix `M`,
   `per(M) = s * per(Z) + ∑ i, ∑ j, u i * C(Z)_{i,j} * v j`.
3. **`field_block_embedding_descent`**:
   Over an arbitrary field `K` (of any characteristic), if `per(A) ≠ 0` and `det C(A) ≠ 0`,
   and `W ≤ M_{m+2}(K)` is a polynomial flat permanent slice at `A ⊕ (1)`,
   then there exists a polynomial flat permanent slice `W₀ ≤ M_{m+1}(K)` at `A` with
   `dim_K W ≤ dim_K W₀ + (m + 1)`.
4. **`A0_5_permanent_and_detCofactor`**:
   Machine-certified values `per_5(A_0^(5)) = 53` and `det C(A_0^(5)) = 189` over `ℤ`.
-/

namespace PermSlices.FieldBlockDescent

open Matrix Finset

/-! ## Part 1: Block Embedding `A ⊕ (1)`, Cofactor Matrix `C(A)`, and Permutation Bijections -/

/-- Block embedding `A ⊕ (1) ∈ M_{n+1}(R)` placing `1` at `(last, last)` and `0` on the border. -/
def blockEmbedOne {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => A i' j') j) i

@[simp] lemma blockEmbedOne_last_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    blockEmbedOne A (Fin.last n) (Fin.last n) = 1 := by
  simp [blockEmbedOne]

@[simp] lemma blockEmbedOne_last_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    blockEmbedOne A (Fin.last n) j.castSucc = 0 := by
  simp [blockEmbedOne]

@[simp] lemma blockEmbedOne_castSucc_last {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    blockEmbedOne A i.castSucc (Fin.last n) = 0 := by
  simp [blockEmbedOne]

@[simp] lemma blockEmbedOne_castSucc_castSucc {R : Type*} [Zero R] [One R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    blockEmbedOne A i.castSucc j.castSucc = A i j := by
  simp [blockEmbedOne]

/-- Permanent cofactor matrix `C(A)_{i,j} = per(A^{(i,j)})` for an `(m + 1) × (m + 1)` matrix. -/
def permCofactor {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => (A.submatrix i.succAbove j.succAbove).permanent

/-- Clean inverse to `i.succAbove : Fin m → Fin (m + 1)` on `{x // x ≠ i}`. -/
def predOfNe {m : ℕ} (i x : Fin (m + 1)) (h : x ≠ i) : Fin m :=
  if hx : x < i then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ i.val := fun hv => h (Fin.ext hv)
    omega⟩

lemma succAbove_predOfNe {m : ℕ} (i x : Fin (m + 1)) (h : x ≠ i) :
    i.succAbove (predOfNe i x h) = x := by
  have hne : x.val ≠ i.val := fun hv => h (Fin.ext hv)
  ext
  unfold predOfNe
  split_ifs with h1
  · have hlt : (⟨x.val, by omega⟩ : Fin m).castSucc < i := by
      rw [Fin.lt_def, Fin.val_castSucc]
      exact h1
    rw [Fin.succAbove_of_castSucc_lt i _ hlt]
    rfl
  · have hnotlt : ¬ x.val < i.val := fun hc => h1 hc
    have hle : i ≤ (⟨x.val - 1, by omega⟩ : Fin m).castSucc := by
      change i.val ≤ x.val - 1
      omega
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    simp only [Fin.val_succ]
    have hnotlt : ¬ x.val < i.val := h1
    omega

lemma predOfNe_succAbove {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    predOfNe i (i.succAbove k) (Fin.succAbove_ne i k) = k := by
  apply Fin.succAbove_right_injective (p := i)
  exact succAbove_predOfNe i (i.succAbove k) (Fin.succAbove_ne i k)

/-- Embedding a permutation of `Fin n` into `Perm (Fin (n+1))` fixing `Fin.last n`. -/
def permExtendLast {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (τ.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

@[simp] lemma permExtendLast_last {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    permExtendLast τ (Fin.last n) = Fin.last n := by
  simp [permExtendLast]

@[simp] lemma permExtendLast_castSucc {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    permExtendLast τ i.castSucc = (τ i).castSucc := by
  simp [permExtendLast]

lemma permExtendLast_injective {n : ℕ} : Function.Injective (@permExtendLast n) := by
  intro τ₁ τ₂ h
  ext i
  have h1 := Equiv.congr_fun h i.castSucc
  simp only [permExtendLast_castSucc] at h1
  exact congr_arg Fin.val (Fin.castSucc_injective n h1)

lemma exists_permExtendLast_of_fix_last {n : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : σ (Fin.last n) = Fin.last n) :
    ∃ τ : Equiv.Perm (Fin n), permExtendLast τ = σ := by
  have hcast : ∀ i : Fin n, σ i.castSucc ≠ Fin.last n := by
    intro i hi
    exact Fin.castSucc_ne_last i (σ.injective (hi.trans hσ.symm))
  have hcast_symm : ∀ i : Fin n, σ.symm i.castSucc ≠ Fin.last n := by
    intro i hi
    have h1 : σ (Fin.last n) = i.castSucc := by rw [← hi]; simp
    exact Fin.castSucc_ne_last i (h1.symm.trans hσ)
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun i => (σ i.castSucc).castPred (hcast i)
      invFun := fun i => (σ.symm i.castSucc).castPred (hcast_symm i)
      left_inv := fun i => by apply Fin.castSucc_injective; simp [Fin.castSucc_castPred]
      right_inv := fun i => by apply Fin.castSucc_injective; simp [Fin.castSucc_castPred] }
  refine ⟨τ, ?_⟩
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [hσ]
  · intro i; simp [τ, Fin.castSucc_castPred]

/-- Direct construction of the permutation mapping `last ↦ castSucc i`, `castSucc j ↦ last`,
    and `castSucc (j.succAbove k) ↦ castSucc (i.succAbove (τ k))`
    (tailored to Mathlib's column-indexed `Matrix.permanent M = ∑ σ, ∏ col, M (σ col) col`). -/
def permOffDiag {m : ℕ} (i j : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.lastCases i.castSucc (fun y =>
    if hy : y = j then Fin.last (m + 1)
    else (i.succAbove (τ (predOfNe j y hy))).castSucc)
  invFun := Fin.lastCases j.castSucc (fun x =>
    if hx : x = i then Fin.last (m + 1)
    else (j.succAbove (τ.symm (predOfNe i x hx))).castSucc)
  left_inv := by
    intro y
    refine Fin.lastCases ?_ ?_ y
    · simp
    · intro b
      by_cases hb : b = j
      · subst hb; simp
      · simp only [Fin.lastCases_castSucc]
        rw [dite_eq_right_of_eq_false (eq_false hb)]
        have hne : i.succAbove (τ (predOfNe j b hb)) ≠ i := Fin.succAbove_ne i _
        rw [Fin.lastCases_castSucc, dite_eq_right_of_eq_false (eq_false hne)]
        congr 1
        rw [predOfNe_succAbove, Equiv.symm_apply_apply, succAbove_predOfNe]
  right_inv := by
    intro x
    refine Fin.lastCases ?_ ?_ x
    · simp
    · intro a
      by_cases ha : a = i
      · subst ha; simp
      · simp only [Fin.lastCases_castSucc]
        rw [dite_eq_right_of_eq_false (eq_false ha)]
        have hne : j.succAbove (τ.symm (predOfNe i a ha)) ≠ j := Fin.succAbove_ne j _
        rw [Fin.lastCases_castSucc, dite_eq_right_of_eq_false (eq_false hne)]
        congr 1
        rw [predOfNe_succAbove, Equiv.apply_symm_apply, succAbove_predOfNe]

@[simp] lemma permOffDiag_last {m : ℕ} (i j : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    permOffDiag i j τ (Fin.last (m + 1)) = i.castSucc := by
  simp [permOffDiag]

@[simp] lemma permOffDiag_self {m : ℕ} (i j : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    permOffDiag i j τ j.castSucc = Fin.last (m + 1) := by
  simp [permOffDiag]

@[simp] lemma permOffDiag_succAbove {m : ℕ} (i j : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (k : Fin m) :
    permOffDiag i j τ (j.succAbove k).castSucc = (i.succAbove (τ k)).castSucc := by
  simp only [permOffDiag, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
  rw [dite_eq_right_of_eq_false (eq_false (Fin.succAbove_ne j k)), predOfNe_succAbove]

lemma permOffDiag_injective {m : ℕ} :
    Function.Injective (fun p : Fin (m + 1) × Fin (m + 1) × Equiv.Perm (Fin m) =>
      permOffDiag p.1 p.2.1 p.2.2) := by
  rintro ⟨i₁, j₁, τ₁⟩ ⟨i₂, j₂, τ₂⟩ h
  have hi : i₁ = i₂ := by
    have := Equiv.congr_fun h (Fin.last (m + 1))
    simpa using this
  subst hi
  have hj : j₁ = j₂ := by
    have h1 := Equiv.congr_fun h j₁.castSucc
    simp only [permOffDiag_self] at h1
    have h2 : (permOffDiag i₁ j₂ τ₂).symm (Fin.last (m + 1)) = j₁.castSucc := by
      rw [h1, Equiv.symm_apply_apply]
    have h3 : (permOffDiag i₁ j₂ τ₂).symm (Fin.last (m + 1)) = j₂.castSucc := by
      simp [permOffDiag]
    exact Fin.castSucc_injective _ (h2.symm.trans h3)
  subst hj
  have hτ : τ₁ = τ₂ := by
    ext k
    have h1 := Equiv.congr_fun h (j₁.succAbove k).castSucc
    simp only [permOffDiag_succAbove] at h1
    exact congr_arg Fin.val (Fin.succAbove_right_injective (Fin.castSucc_injective _ h1))
  subst hτ
  rfl

lemma exists_permOffDiag_of_ne_last {m : ℕ} {σ : Equiv.Perm (Fin (m + 2))}
    (hσ : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    ∃ (i j : Fin (m + 1)) (τ : Equiv.Perm (Fin m)), permOffDiag i j τ = σ := by
  have hσ_symm : σ.symm (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
    intro h
    apply hσ
    calc σ (Fin.last (m + 1)) = σ (σ.symm (Fin.last (m + 1))) := by rw [h]
      _ = Fin.last (m + 1) := Equiv.apply_symm_apply σ _
  let i : Fin (m + 1) := (σ (Fin.last (m + 1))).castPred hσ
  let j : Fin (m + 1) := (σ.symm (Fin.last (m + 1))).castPred hσ_symm
  have hi : σ (Fin.last (m + 1)) = i.castSucc := (Fin.castSucc_castPred _ hσ).symm
  have hj : σ j.castSucc = Fin.last (m + 1) := by
    have : j.castSucc = σ.symm (Fin.last (m + 1)) := Fin.castSucc_castPred _ hσ_symm
    rw [this, Equiv.apply_symm_apply]
  have hmap : ∀ k : Fin m, σ (j.succAbove k).castSucc ≠ Fin.last (m + 1) := by
    intro k hk
    exact Fin.succAbove_ne j k (Fin.castSucc_injective _ (σ.injective (hk.trans hj.symm)))
  have hmap_ne_i : ∀ k : Fin m, (σ (j.succAbove k).castSucc).castPred (hmap k) ≠ i := by
    intro k hk
    have h1 : σ (j.succAbove k).castSucc = i.castSucc := by rw [← hk, Fin.castSucc_castPred]
    exact Fin.castSucc_ne_last _ (σ.injective (h1.trans hi.symm))
  have hinv : ∀ k : Fin m, σ.symm (i.succAbove k).castSucc ≠ Fin.last (m + 1) := by
    intro k hk
    have h1 : (i.succAbove k).castSucc = σ (Fin.last (m + 1)) := by
      rw [← hk, Equiv.apply_symm_apply]
    rw [hi] at h1
    exact Fin.succAbove_ne i k (Fin.castSucc_injective _ h1)
  have hinv_ne_j : ∀ k : Fin m, (σ.symm (i.succAbove k).castSucc).castPred (hinv k) ≠ j := by
    intro k hk
    have h1 : σ.symm (i.succAbove k).castSucc = j.castSucc := by rw [← hk, Fin.castSucc_castPred]
    have h2 : (i.succAbove k).castSucc = σ j.castSucc := by rw [← h1, Equiv.apply_symm_apply]
    rw [hj] at h2
    exact Fin.castSucc_ne_last _ h2
  let τ : Equiv.Perm (Fin m) :=
    { toFun := fun k => predOfNe i ((σ (j.succAbove k).castSucc).castPred (hmap k)) (hmap_ne_i k)
      invFun := fun k => predOfNe j ((σ.symm (i.succAbove k).castSucc).castPred (hinv k)) (hinv_ne_j k)
      left_inv := fun k => by
        have h1 : (i.succAbove (predOfNe i ((σ (j.succAbove k).castSucc).castPred (hmap k)) (hmap_ne_i k))).castSucc
            = σ (j.succAbove k).castSucc := by
          rw [succAbove_predOfNe, Fin.castSucc_castPred]
        have h2 : (σ.symm (i.succAbove (predOfNe i ((σ (j.succAbove k).castSucc).castPred (hmap k)) (hmap_ne_i k))).castSucc).castPred
              (hinv (predOfNe i ((σ (j.succAbove k).castSucc).castPred (hmap k)) (hmap_ne_i k)))
            = j.succAbove k := by
          apply Fin.castSucc_injective
          rw [Fin.castSucc_castPred, h1, Equiv.symm_apply_apply]
        simpa [h2] using predOfNe_succAbove j k
      right_inv := fun k => by
        have h1 : (j.succAbove (predOfNe j ((σ.symm (i.succAbove k).castSucc).castPred (hinv k)) (hinv_ne_j k))).castSucc
            = σ.symm (i.succAbove k).castSucc := by
          rw [succAbove_predOfNe, Fin.castSucc_castPred]
        have h2 : (σ (j.succAbove (predOfNe j ((σ.symm (i.succAbove k).castSucc).castPred (hinv k)) (hinv_ne_j k))).castSucc).castPred
              (hmap (predOfNe j ((σ.symm (i.succAbove k).castSucc).castPred (hinv k)) (hinv_ne_j k)))
            = i.succAbove k := by
          apply Fin.castSucc_injective
          rw [Fin.castSucc_castPred, h1, Equiv.apply_symm_apply]
        simpa [h2] using predOfNe_succAbove i k }
  refine ⟨i, j, τ, ?_⟩
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [hi]
  · intro b
    by_cases hb : b = j
    · subst hb; simp [hj]
    · have hb' : b = j.succAbove (predOfNe j b hb) := (succAbove_predOfNe j b hb).symm
      conv_lhs => rw [hb']
      conv_rhs => rw [hb']
      rw [permOffDiag_succAbove]
      simp only [τ, Equiv.coe_fn_mk]
      rw [succAbove_predOfNe, Fin.castSucc_castPred]

/-! ## Part 2: Exact Block Expansion of `per(M)` and Nondegeneracy Inheritance -/

/-- **Exact Block Expansion Identity** (valid over any commutative ring `R`):
    For any `M : Matrix (Fin (m + 2)) (Fin (m + 2)) R` with top-left block `Z`,
    right column `u`, bottom row `v`, and bottom-right entry `s`,
    `per(M) = s * per(Z) + ∑ i, ∑ j, u i * C(Z)_{i,j} * v j`. -/
theorem permanent_block_expansion {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    M.permanent =
      M (Fin.last (m + 1)) (Fin.last (m + 1)) *
        (M.submatrix Fin.castSucc Fin.castSucc).permanent +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        M i.castSucc (Fin.last (m + 1)) *
          permCofactor (M.submatrix Fin.castSucc Fin.castSucc) i j *
          M (Fin.last (m + 1)) j.castSucc := by
  change (∑ σ : Equiv.Perm (Fin (m + 2)), ∏ c : Fin (m + 2), M (σ c) c) = _
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))))
    (p := fun σ => σ (Fin.last (m + 1)) = Fin.last (m + 1))
    (f := fun σ => ∏ c : Fin (m + 2), M (σ c) c)).symm
  rw [hsplit]
  congr 1
  · change _ = M (Fin.last (m + 1)) (Fin.last (m + 1)) *
      ∑ τ : Equiv.Perm (Fin (m + 1)), ∏ c : Fin (m + 1), M (τ c).castSucc c.castSucc
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun σ hσ => (exists_permExtendLast_of_fix_last (Finset.mem_filter.mp hσ).2).choose)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := (exists_permExtendLast_of_fix_last (Finset.mem_filter.mp hσ₁).2).choose_spec
      have h2 := (exists_permExtendLast_of_fix_last (Finset.mem_filter.mp hσ₂).2).choose_spec
      rw [← h1, ← h2, heq]
    · intro τ _
      refine ⟨permExtendLast τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, permExtendLast_last τ⟩, ?_⟩
      exact permExtendLast_injective (exists_permExtendLast_of_fix_last (permExtendLast_last τ)).choose_spec
    · intro σ hσ
      set τ := (exists_permExtendLast_of_fix_last (Finset.mem_filter.mp hσ).2).choose
      have hτ : permExtendLast τ = σ :=
        (exists_permExtendLast_of_fix_last (Finset.mem_filter.mp hσ).2).choose_spec
      rw [← hτ, Fin.prod_univ_castSucc]
      simp [mul_comm]
  · have hrhs :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          M i.castSucc (Fin.last (m + 1)) *
            permCofactor (M.submatrix Fin.castSucc Fin.castSucc) i j *
            M (Fin.last (m + 1)) j.castSucc)
        = ∑ p : Fin (m + 1) × Fin (m + 1) × Equiv.Perm (Fin m),
            M p.1.castSucc (Fin.last (m + 1)) *
              (∏ k : Fin m, M (p.1.succAbove (p.2.2 k)).castSucc (p.2.1.succAbove k).castSucc) *
              M (Fin.last (m + 1)) p.2.1.castSucc := by
      simp_rw [permCofactor, Matrix.of_apply, Matrix.permanent, Matrix.submatrix_apply,
        Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    rw [hrhs]
    symm
    refine Finset.sum_bij (fun p _ => permOffDiag p.1 p.2.1 p.2.2) ?_ ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [Fin.castSucc_ne_last]
    · intro p₁ _ p₂ _ h
      exact permOffDiag_injective h
    · intro σ hσ
      have hne : σ (Fin.last (m + 1)) ≠ Fin.last (m + 1) := (Finset.mem_filter.mp hσ).2
      obtain ⟨i, j, τ, hτ⟩ := exists_permOffDiag_of_ne_last hne
      exact ⟨(i, j, τ), Finset.mem_univ _, hτ⟩
    · intro ⟨i, j, τ⟩ _
      rw [Fin.prod_univ_castSucc, permOffDiag_last]
      rw [Fin.prod_univ_succAbove _ j]
      simp only [permOffDiag_self, permOffDiag_succAbove]
      ring

/-- **Part 1(a)**: `per(A ⊕ (1)) = per(A)` over any commutative ring `R`. -/
theorem permanent_blockEmbedOne {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    (blockEmbedOne A).permanent = A.permanent := by
  cases n with
  | zero =>
    have h1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ => Subsingleton.elim σ 1
    have h0 : ∀ σ : Equiv.Perm (Fin 0), σ = 1 := fun σ => Subsingleton.elim σ 1
    rw [Matrix.permanent, Matrix.permanent,
        Finset.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun b _ hb => (hb (h1 b)).elim) (fun h => (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single (1 : Equiv.Perm (Fin 0)) (fun b _ hb => (hb (h0 b)).elim) (fun h => (h (Finset.mem_univ _)).elim),
        Fin.prod_univ_one, Fin.prod_univ_zero]
    exact blockEmbedOne_last_last A
  | succ m =>
    rw [permanent_block_expansion]
    have hsub : (blockEmbedOne A).submatrix Fin.castSucc Fin.castSucc = A := by
      ext i j; simp
    rw [hsub, blockEmbedOne_last_last, one_mul]
    simp

private lemma succAbove_castSucc_last {m : ℕ} (i : Fin (m + 1)) :
    i.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
  have hi := i.isLt
  rw [Fin.succAbove_of_le_castSucc i.castSucc (Fin.last m)]
  · ext; simp
  · rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]; omega

private lemma succAbove_castSucc_castSucc {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    i.castSucc.succAbove k.castSucc = (i.succAbove k).castSucc := by
  ext
  simp only [Fin.succAbove, Fin.val_castSucc]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 (by simpa [Fin.lt_def] using h1)
  · exfalso; exact h1 (by simpa [Fin.lt_def] using h3)
  · simp

/-- **Part 1(b)**: `C(A ⊕ (1)) = C(A) ⊕ (per(A))`. -/
theorem permCofactor_blockEmbedOne {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    permCofactor (blockEmbedOne A) =
      Matrix.of fun i j =>
        Fin.lastCases (Fin.lastCases A.permanent (fun _ => 0) j)
          (fun i' => Fin.lastCases 0 (fun j' => permCofactor A i' j') j) i := by
  ext i j
  simp only [permCofactor, Matrix.of_apply]
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · have h : (blockEmbedOne A).submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove = A := by
        ext a b; simp [Fin.succAbove_last]
      rw [h]; simp
    · intro j'
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      change (∑ σ : Equiv.Perm (Fin (m + 1)), ∏ c : Fin (m + 1),
        blockEmbedOne A ((Fin.last (m + 1)).succAbove (σ c)) (j'.castSucc.succAbove c)) = 0
      refine Finset.sum_eq_zero fun σ _ => ?_
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.last m))
      rw [Fin.succAbove_last, succAbove_castSucc_last, blockEmbedOne_castSucc_last]
  · intro i'
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      change (∑ σ : Equiv.Perm (Fin (m + 1)), ∏ c : Fin (m + 1),
        blockEmbedOne A (i'.castSucc.succAbove (σ c)) ((Fin.last (m + 1)).succAbove c)) = 0
      refine Finset.sum_eq_zero fun σ _ => ?_
      apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm (Fin.last m)))
      rw [Equiv.apply_symm_apply, succAbove_castSucc_last, Fin.succAbove_last, blockEmbedOne_last_castSucc]
    · intro j'
      simp only [Fin.lastCases_castSucc]
      have h : (blockEmbedOne A).submatrix i'.castSucc.succAbove j'.castSucc.succAbove =
          blockEmbedOne (A.submatrix i'.succAbove j'.succAbove) := by
        ext a b
        refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
        · simp only [Matrix.submatrix_apply, succAbove_castSucc_last, blockEmbedOne_last_last]
        · intro b'
          simp only [Matrix.submatrix_apply, succAbove_castSucc_last, succAbove_castSucc_castSucc,
            blockEmbedOne_last_castSucc]
        · intro a'
          simp only [Matrix.submatrix_apply, succAbove_castSucc_castSucc, succAbove_castSucc_last,
            blockEmbedOne_castSucc_last]
        · intro a' b'
          simp only [Matrix.submatrix_apply, succAbove_castSucc_castSucc, blockEmbedOne_castSucc_castSucc]
      rw [h, permanent_blockEmbedOne]

/-- **Part 1(c)**: `det C(A ⊕ (1)) = det C(A) * per(A)`. -/
theorem det_permCofactor_blockEmbedOne {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    (permCofactor (blockEmbedOne A)).det = (permCofactor A).det * A.permanent := by
  rw [permCofactor_blockEmbedOne]
  rw [Matrix.det_succ_row _ (Fin.last (m + 1))]
  rw [Fin.sum_univ_castSucc]
  have hzero : ∑ j : Fin (m + 1),
      (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (j.castSucc : ℕ)) *
        (Matrix.of fun i j =>
          Fin.lastCases (Fin.lastCases A.permanent (fun _ => 0) j)
            (fun i' => Fin.lastCases 0 (fun j' => permCofactor A i' j') j) i)
          (Fin.last (m + 1)) j.castSucc *
        ((Matrix.of fun i j =>
          Fin.lastCases (Fin.lastCases A.permanent (fun _ => 0) j)
            (fun i' => Fin.lastCases 0 (fun j' => permCofactor A i' j') j) i).submatrix
          (Fin.last (m + 1)).succAbove j.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  rw [hzero, zero_add]
  have hsign : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hsub : (Matrix.of fun i j =>
      Fin.lastCases (Fin.lastCases A.permanent (fun _ => 0) j)
        (fun i' => Fin.lastCases 0 (fun j' => permCofactor A i' j') j) i).submatrix
      (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove = permCofactor A := by
    ext a b; simp [Fin.succAbove_last]
  rw [hsign, hsub]
  simp [mul_comm]

/-! ## Part 3: Lossless Dimension Descent Over an Arbitrary Field `K` -/

/-- A `K`-linear subspace `W ≤ M_n(K)` is a polynomial flat permanent slice at `A` if
    `per_n(A + ∑ t_k E_k) = per_n(A)` identically in `K[t_1,...,t_r]` for all `E_k ∈ W`. -/
def IsFlatPermSlice {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (W : Submodule K (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ (r : ℕ) (E : Fin r → Matrix (Fin n) (Fin n) K),
    (∀ k, E k ∈ W) →
    (A.map (MvPolynomial.C (σ := Fin r)) +
      ∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) •
        (E k).map (MvPolynomial.C (σ := Fin r))).permanent
      = MvPolynomial.C A.permanent

/-- Right-column projection `π_u : M_{m+2}(K) → K^{m+1}`. -/
def projU {K : Type*} [CommRing K] {m : ℕ} :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K →ₗ[K] (Fin (m + 1) → K) where
  toFun X i := X i.castSucc (Fin.last (m + 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Top-left block projection `π_Z : M_{m+2}(K) → M_{m+1}(K)`. -/
def projZ {K : Type*} [CommRing K] {m : ℕ} :
    Matrix (Fin (m + 2)) (Fin (m + 2)) K →ₗ[K] Matrix (Fin (m + 1)) (Fin (m + 1)) K where
  toFun X := X.submatrix Fin.castSucc Fin.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bottom-row embedding `v ↦ [[0, 0], [vᵀ, 0]]`. -/
def embedV {K : Type*} [CommRing K] {m : ℕ} :
    (Fin (m + 1) → K) →ₗ[K] Matrix (Fin (m + 2)) (Fin (m + 2)) K where
  toFun v := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 0 v j) (fun _ => 0) i
  map_add' v₁ v₂ := by
    ext i j; refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j <;> simp
    · intro _; simp
  map_smul' c v := by
    ext i j; refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j <;> simp
    · intro _; simp

@[simp] lemma embedV_last_last {K : Type*} [CommRing K] {m : ℕ} (v : Fin (m + 1) → K) :
    embedV v (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
  simp [embedV]

@[simp] lemma embedV_last_castSucc {K : Type*} [CommRing K] {m : ℕ} (v : Fin (m + 1) → K) (j : Fin (m + 1)) :
    embedV v (Fin.last (m + 1)) j.castSucc = v j := by
  simp [embedV]

@[simp] lemma embedV_castSucc_last {K : Type*} [CommRing K] {m : ℕ} (v : Fin (m + 1) → K) (i : Fin (m + 1)) :
    embedV v i.castSucc (Fin.last (m + 1)) = 0 := by
  simp [embedV]

@[simp] lemma embedV_castSucc_castSucc {K : Type*} [CommRing K] {m : ℕ} (v : Fin (m + 1) → K) (i j : Fin (m + 1)) :
    embedV v i.castSucc j.castSucc = 0 := by
  simp [embedV]

/-- Helper: on `W₁ = ker(π_u|_W)`, the bottom-right entry `s` vanishes identically. -/
lemma bottomRight_eq_zero_of_projU_eq_zero {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hper : A.permanent ≠ 0)
    {W : Submodule K (Matrix (Fin (m + 2)) (Fin (m + 2)) K)}
    (hflat : IsFlatPermSlice (blockEmbedOne A) W)
    {X : Matrix (Fin (m + 2)) (Fin (m + 2)) K} (hX : X ∈ W) (hu : projU X = 0) :
    X (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
  have h1 := hflat 1 (fun _ => X) (fun _ => hX)
  rw [Fin.sum_univ_one] at h1
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial (Fin 1) K) :=
    (blockEmbedOne A).map (MvPolynomial.C (σ := Fin 1)) +
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) K) • X.map (MvPolynomial.C (σ := Fin 1))
  change M.permanent = MvPolynomial.C (blockEmbedOne A).permanent at h1
  rw [permanent_block_expansion, permanent_blockEmbedOne] at h1
  have hzero_u : ∀ i : Fin (m + 1), M i.castSucc (Fin.last (m + 1)) = 0 := by
    intro i
    have hi : X i.castSucc (Fin.last (m + 1)) = 0 := congr_fun hu i
    simp [M, hi]
  have hsum0 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      M i.castSucc (Fin.last (m + 1)) *
        permCofactor (M.submatrix Fin.castSucc Fin.castSucc) i j *
        M (Fin.last (m + 1)) j.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hzero_u i]; simp
  rw [hsum0, add_zero] at h1
  let f : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial K))
  have hf := congr_arg f h1
  simp only [map_mul] at hf
  have hfrhs : f (MvPolynomial.C A.permanent) = Polynomial.C A.permanent := by
    simp [f]
  rw [hfrhs] at hf
  have hs : f (M (Fin.last (m + 1)) (Fin.last (m + 1))) =
      Polynomial.C (X (Fin.last (m + 1)) (Fin.last (m + 1))) * Polynomial.X + Polynomial.C 1 := by
    simp only [M, Matrix.add_apply, Matrix.map_apply, blockEmbedOne_last_last,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_one, f,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
    ring
  rw [hs] at hf
  set s := X (Fin.last (m + 1)) (Fin.last (m + 1))
  set P := f (M.submatrix Fin.castSucc Fin.castSucc).permanent
  by_contra hs0
  have hP0 : P ≠ 0 := by
    intro hP
    rw [hP, mul_zero] at hf
    exact hper (Polynomial.C_eq_zero.mp hf.symm)
  have hlin0 : (Polynomial.C s * Polynomial.X + Polynomial.C 1 : Polynomial K) ≠ 0 := by
    intro h
    have := congr_arg (fun q : Polynomial K => q.coeff 0) h
    simp at this
  have hdeg := congr_arg Polynomial.natDegree hf
  rw [Polynomial.natDegree_mul hlin0 hP0, Polynomial.natDegree_C,
      Polynomial.natDegree_linear hs0] at hdeg
  omega

/-- Helper: bilinear orthogonality `uᵀ C(A) v₀ = 0` for `u ∈ π_u(W)` and `v₀ ∈ K_v`. -/
lemma orthogonality_u_C_v {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {W : Submodule K (Matrix (Fin (m + 2)) (Fin (m + 2)) K)}
    (hflat : IsFlatPermSlice (blockEmbedOne A) W)
    {X : Matrix (Fin (m + 2)) (Fin (m + 2)) K} (hX : X ∈ W)
    {v₀ : Fin (m + 1) → K} (hv₀ : embedV v₀ ∈ W) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      projU X i * permCofactor A i j * v₀ j = 0 := by
  let E : Fin 2 → Matrix (Fin (m + 2)) (Fin (m + 2)) K := ![embedV v₀, X]
  have hE : ∀ k : Fin 2, E k ∈ W := fun k => by fin_cases k <;> assumption
  have h2 := hflat 2 E hE
  rw [Fin.sum_univ_two] at h2
  simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  -- Map `MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K)` via `X 0 ↦ t` (outer), `X 1 ↦ y` (inner)!
  let g : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
    MvPolynomial.aeval (![(Polynomial.X : Polynomial (Polynomial K)),
                          Polynomial.C (Polynomial.X : Polynomial K)])
  have hg_perm : ∀ {k : ℕ} (N : Matrix (Fin k) (Fin k) (MvPolynomial (Fin 2) K)),
      g N.permanent = (N.map g).permanent := by
    intro k N
    unfold Matrix.permanent
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_prod]
    rfl
  have h2' := congr_arg g h2
  rw [hg_perm, permanent_block_expansion, permanent_blockEmbedOne] at h2'
  set N : Matrix (Fin (m + 2)) (Fin (m + 2)) (Polynomial (Polynomial K)) :=
    ((blockEmbedOne A).map (MvPolynomial.C (σ := Fin 2)) +
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) • (embedV v₀).map (MvPolynomial.C (σ := Fin 2)) +
       (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) • X.map (MvPolynomial.C (σ := Fin 2)))).map g
  have hgC : ∀ c : K, g (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := fun c => by
    rw [MvPolynomial.aeval_C]; rfl
  have hgX0 : g (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by simp [g]
  have hgX1 : g (MvPolynomial.X (1 : Fin 2)) = Polynomial.C Polynomial.X := by simp [g]
  let Ny : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial K) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial K) • (projZ X).map Polynomial.C
  have hN_sub : N.submatrix Fin.castSucc Fin.castSucc = Ny.map Polynomial.C := by
    refine Matrix.ext fun a b => ?_
    simp only [N, Ny, Matrix.submatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, blockEmbedOne_castSucc_castSucc, embedV_castSucc_castSucc,
      projZ, map_add, map_mul, map_zero, mul_zero, zero_add, hgC, hgX1]
    rfl
  have hN_last : N (Fin.last (m + 1)) (Fin.last (m + 1)) =
      Polynomial.C (1 + Polynomial.X * Polynomial.C (X (Fin.last (m + 1)) (Fin.last (m + 1)))) := by
    simp only [N, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      blockEmbedOne_last_last, embedV_last_last,
      map_add, map_mul, map_one, map_zero, mul_zero, zero_add, hgC, hgX1]
  have hper_C : (Ny.map Polynomial.C).permanent = Polynomial.C Ny.permanent := by
    simp [Matrix.permanent, map_sum, map_prod]
  have hcof_C : ∀ i j : Fin (m + 1),
      permCofactor (Ny.map Polynomial.C) i j = Polynomial.C (permCofactor Ny i j) := by
    intro i j
    simp [permCofactor, Matrix.permanent, map_sum, map_prod]
  have hg_rhs : g (MvPolynomial.C A.permanent) = Polynomial.C (Polynomial.C A.permanent) := by
    simp [g, Polynomial.algebraMap_eq]
  -- Extract outer `t`-coeff 1 (all `Polynomial.C _` terms vanish immediately!)
  have ht1 := congr_arg (fun q : Polynomial (Polynomial K) => q.coeff 1) h2'
  rw [hg_rhs, Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0)] at ht1
  rw [Polynomial.coeff_add, hN_last, hN_sub, hper_C, ← map_mul,
      Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0), zero_add] at ht1
  change (Polynomial.lcoeff (Polynomial K) 1) _ = _ at ht1
  rw [map_sum] at ht1
  change (∑ i : Fin (m + 1), _) = 0 at ht1
  have hterm : ∀ i : Fin (m + 1),
      (∑ j : Fin (m + 1), N i.castSucc (Fin.last (m + 1)) *
        permCofactor (Ny.map Polynomial.C) i j * N (Fin.last (m + 1)) j.castSucc).coeff 1 =
      ∑ j : Fin (m + 1),
        Polynomial.X * Polynomial.C (projU X i) * permCofactor Ny i j * Polynomial.C (v₀ j) := by
    intro i
    change (Polynomial.lcoeff (Polynomial K) 1) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.lcoeff_apply]
    have hNu : N i.castSucc (Fin.last (m + 1)) = Polynomial.C (Polynomial.X * Polynomial.C (projU X i)) := by
      simp only [N, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        blockEmbedOne_castSucc_last, embedV_castSucc_last,
        map_mul, map_zero, mul_zero, zero_add, hgC, hgX1]
      rfl
    have hNv : N (Fin.last (m + 1)) j.castSucc =
        Polynomial.X * Polynomial.C (Polynomial.C (v₀ j)) +
        Polynomial.C (Polynomial.X * Polynomial.C (X (Fin.last (m + 1)) j.castSucc)) := by
      simp only [N, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        blockEmbedOne_last_castSucc, embedV_last_castSucc,
        map_add, map_mul, map_zero, zero_add, hgC, hgX0, hgX1]
    rw [hNu, hcof_C i j, hNv, mul_add, Polynomial.coeff_add]
    have h2nd : (Polynomial.C (Polynomial.X * Polynomial.C (projU X i)) *
        Polynomial.C (permCofactor Ny i j) *
        Polynomial.C (Polynomial.X * Polynomial.C (X (Fin.last (m + 1)) j.castSucc))).coeff 1 = 0 := by
      rw [← map_mul, ← map_mul, Polynomial.coeff_C_of_ne_zero (by decide : (1 : ℕ) ≠ 0)]
    rw [h2nd, add_zero]
    have h1st : Polynomial.C (Polynomial.X * Polynomial.C (projU X i)) *
        Polynomial.C (permCofactor Ny i j) * (Polynomial.X * Polynomial.C (Polynomial.C (v₀ j))) =
        Polynomial.C (Polynomial.X * Polynomial.C (projU X i) * permCofactor Ny i j * Polynomial.C (v₀ j)) *
          Polynomial.X := by
      simp only [map_mul]; ring
    rw [h1st, Polynomial.coeff_C_mul_X]; simp
  simp only [Polynomial.lcoeff_apply] at ht1
  simp_rw [hterm] at ht1
  -- Now extract inner `y`-coeff 1 from `ht1`!
  have hy1 := congr_arg (fun q : Polynomial K => q.coeff 1) ht1
  simp only [Polynomial.coeff_zero] at hy1
  change (Polynomial.lcoeff K 1) (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), _) = 0 at hy1
  simp only [map_sum] at hy1
  simp only [Polynomial.lcoeff_apply] at hy1
  have hcof_eval0 : ∀ i j : Fin (m + 1), (permCofactor Ny i j).coeff 0 = permCofactor A i j := by
    intro i j
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change Polynomial.evalRingHom (0 : K) (permCofactor Ny i j) = permCofactor A i j
    have hNy0 : Ny.map (Polynomial.evalRingHom (0 : K)) = A := by
      refine Matrix.ext fun a b => ?_
      simp [Ny, Polynomial.coe_evalRingHom]
    rw [← hNy0]
    unfold permCofactor
    simp only [Matrix.of_apply, Matrix.permanent, Matrix.submatrix_apply, map_sum, map_prod, Matrix.map_apply]
  have hy_term : ∀ i j : Fin (m + 1),
      (Polynomial.X * Polynomial.C (projU X i) * permCofactor Ny i j * Polynomial.C (v₀ j)).coeff 1 =
      projU X i * permCofactor A i j * v₀ j := by
    intro i j
    have hre : Polynomial.X * Polynomial.C (projU X i) * permCofactor Ny i j * Polynomial.C (v₀ j) =
        (Polynomial.C (projU X i * v₀ j) * permCofactor Ny i j) * Polynomial.X := by
      rw [map_mul]; ring
    rw [hre, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hcof_eval0]
    ring
  simp only [hy_term] at hy1
  exact hy1

/-- **Main Theorem (Lossless Block-Embedding Descent Over an Arbitrary Field `K`)**:
    Let `K` be an arbitrary field, `A ∈ M_{m+1}(K)` with `per(A) ≠ 0` and `det C(A) ≠ 0`.
    If `W ≤ M_{m+2}(K)` is a polynomial flat permanent slice at `A ⊕ (1)`, then there exists
    a polynomial flat permanent slice `W₀ ≤ M_{m+1}(K)` at `A` with
    `dim_K W ≤ dim_K W₀ + (m + 1)`. -/
theorem field_block_embedding_descent {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hper : A.permanent ≠ 0) (hdet : (permCofactor A).det ≠ 0)
    (W : Submodule K (Matrix (Fin (m + 2)) (Fin (m + 2)) K))
    (hflat : IsFlatPermSlice (blockEmbedOne A) W) :
    ∃ W₀ : Submodule K (Matrix (Fin (m + 1)) (Fin (m + 1)) K),
      IsFlatPermSlice A W₀ ∧
      Module.finrank K W ≤ Module.finrank K W₀ + (m + 1) := by
  let πu : W →ₗ[K] (Fin (m + 1) → K) := projU.comp W.subtype
  let W₁ : Submodule K (Matrix (Fin (m + 2)) (Fin (m + 2)) K) :=
    (LinearMap.ker πu).map W.subtype
  have hW₁_le : W₁ ≤ W := by
    rintro X ⟨⟨Y, hY⟩, _, rfl⟩; exact hY
  have hW₁_u : ∀ X ∈ W₁, projU X = 0 := by
    rintro X ⟨⟨Y, hY⟩, hker, rfl⟩; exact hker
  have hW₁_s : ∀ X ∈ W₁, X (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 :=
    fun X hX => bottomRight_eq_zero_of_projU_eq_zero hper hflat (hW₁_le hX) (hW₁_u X hX)
  let W₀ : Submodule K (Matrix (Fin (m + 1)) (Fin (m + 1)) K) := W₁.map projZ
  have hW₀_flat : IsFlatPermSlice A W₀ := by
    intro r Z hZ
    choose E hE_mem hE_Z using fun k => hZ k
    have hflat_E := hflat r E (fun k => hW₁_le (hE_mem k))
    set M : Matrix (Fin (m + 2)) (Fin (m + 2)) (MvPolynomial (Fin r) K) :=
      (blockEmbedOne A).map (MvPolynomial.C (σ := Fin r)) +
      ∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) • (E k).map (MvPolynomial.C (σ := Fin r))
    change M.permanent = MvPolynomial.C (blockEmbedOne A).permanent at hflat_E
    rw [permanent_block_expansion, permanent_blockEmbedOne] at hflat_E
    have hM_last : M (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
      simp only [M, Matrix.add_apply, Matrix.map_apply, blockEmbedOne_last_last, map_one,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have h0 : (∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) *
          MvPolynomial.C (E k (Fin.last (m + 1)) (Fin.last (m + 1)))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hW₁_s (E k) (hE_mem k)]; simp
      rw [h0, add_zero]
    have hM_u : ∀ i : Fin (m + 1), M i.castSucc (Fin.last (m + 1)) = 0 := by
      intro i
      simp only [M, Matrix.add_apply, Matrix.map_apply, blockEmbedOne_castSucc_last, map_zero,
        zero_add, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : E k i.castSucc (Fin.last (m + 1)) = 0 := congr_fun (hW₁_u (E k) (hE_mem k)) i
      rw [hk]; simp
    have hM_Z : M.submatrix Fin.castSucc Fin.castSucc =
        A.map (MvPolynomial.C (σ := Fin r)) +
        ∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) • (Z k).map (MvPolynomial.C (σ := Fin r)) := by
      refine Matrix.ext fun i j => ?_
      simp only [M, Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply,
        blockEmbedOne_castSucc_castSucc]
      have hL : (∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) • (E k).map (MvPolynomial.C (σ := Fin r))) i.castSucc j.castSucc =
          ∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) * MvPolynomial.C (σ := Fin r) (E k i.castSucc j.castSucc) := by
        simp [Matrix.sum_apply]
      have hR : (∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) • (Z k).map (MvPolynomial.C (σ := Fin r))) i j =
          ∑ k : Fin r, (MvPolynomial.X k : MvPolynomial (Fin r) K) * MvPolynomial.C (σ := Fin r) (Z k i j) := by
        simp [Matrix.sum_apply]
      rw [hL, hR]
      congr 1
      refine Finset.sum_congr (rfl : (Finset.univ : Finset (Fin r)) = Finset.univ) fun k _ => ?_
      have hk : E k i.castSucc j.castSucc = Z k i j := by rw [← hE_Z k]; rfl
      rw [hk]
    have hsum0 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        M i.castSucc (Fin.last (m + 1)) *
          permCofactor (M.submatrix Fin.castSucc Fin.castSucc) i j *
          M (Fin.last (m + 1)) j.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hM_u i]; simp
    rw [hsum0, hM_last, one_mul, hM_Z, add_zero] at hflat_E
    exact hflat_E
  refine ⟨W₀, hW₀_flat, ?_⟩
  have hrank1 : Module.finrank K (LinearMap.range πu) + Module.finrank K (LinearMap.ker πu) =
      Module.finrank K W := LinearMap.finrank_range_add_finrank_ker πu
  have hW₁_dim : Module.finrank K W₁ = Module.finrank K (LinearMap.ker πu) :=
    Submodule.finrank_map_subtype_eq W (LinearMap.ker πu)
  let πZ₁ : W₁ →ₗ[K] Matrix (Fin (m + 1)) (Fin (m + 1)) K := projZ.comp W₁.subtype
  have hrank2 : Module.finrank K (LinearMap.range πZ₁) + Module.finrank K (LinearMap.ker πZ₁) =
      Module.finrank K W₁ := LinearMap.finrank_range_add_finrank_ker πZ₁
  have hW₀_dim : Module.finrank K W₀ = Module.finrank K (LinearMap.range πZ₁) := by
    have hEq : LinearMap.range πZ₁ = W₀ := by ext Z; simp [πZ₁, W₀]
    rw [hEq]
  let Kv : Submodule K (Fin (m + 1) → K) := W.comap embedV
  let toKv : LinearMap.ker πZ₁ →ₗ[K] Kv :=
    { toFun := fun ⟨⟨X, hX₁⟩, hker⟩ =>
        ⟨fun j => X (Fin.last (m + 1)) j.castSucc, by
          change embedV (fun j => X (Fin.last (m + 1)) j.castSucc) ∈ W
          have hEq : embedV (fun j => X (Fin.last (m + 1)) j.castSucc) = X := by
            ext i j
            refine Fin.lastCases ?_ ?_ i
            · refine Fin.lastCases ?_ ?_ j
              · simp [embedV, hW₁_s X hX₁]
              · intro j'; simp [embedV]
            · intro i'
              refine Fin.lastCases ?_ ?_ j
              · have hu : X i'.castSucc (Fin.last (m + 1)) = 0 := congr_fun (hW₁_u X hX₁) i'
                simp [embedV, hu]
              · intro j'
                have h0 : projZ X = 0 := hker
                have hZ0 : X i'.castSucc j'.castSucc = 0 := congr_fun (congr_fun h0 i') j'
                simp [embedV, hZ0]
          rw [hEq]
          exact hW₁_le hX₁⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htoKv_inj : Function.Injective toKv := by
    rintro ⟨⟨X₁, hX₁⟩, hk₁⟩ ⟨⟨X₂, hX₂⟩, hk₂⟩ h
    apply Subtype.ext; apply Subtype.ext
    ext i j
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j
      · have hs1 := hW₁_s X₁ hX₁
        have hs2 := hW₁_s X₂ hX₂
        exact hs1.trans hs2.symm
      · intro j'; exact congr_fun (congr_arg Subtype.val h) j'
    · intro i'
      refine Fin.lastCases ?_ ?_ j
      · have hu1 : X₁ i'.castSucc (Fin.last (m + 1)) = 0 := congr_fun (hW₁_u X₁ hX₁) i'
        have hu2 : X₂ i'.castSucc (Fin.last (m + 1)) = 0 := congr_fun (hW₁_u X₂ hX₂) i'
        exact hu1.trans hu2.symm
      · intro j'
        have h1 : projZ X₁ = 0 := hk₁
        have h2 : projZ X₂ = 0 := hk₂
        have hz1 : X₁ i'.castSucc j'.castSucc = 0 := congr_fun (congr_fun h1 i') j'
        have hz2 : X₂ i'.castSucc j'.castSucc = 0 := congr_fun (congr_fun h2 i') j'
        exact hz1.trans hz2.symm
  have hker_le_Kv : Module.finrank K (LinearMap.ker πZ₁) ≤ Module.finrank K Kv :=
    LinearMap.finrank_le_finrank_of_injective htoKv_inj
  let dotMap : (Fin (m + 1) → K) →ₗ[K] (LinearMap.range πu →ₗ[K] K) :=
    { toFun := fun w =>
        { toFun := fun u => ∑ i : Fin (m + 1), u.1 i * w i
          map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by simp [mul_assoc, Finset.mul_sum] }
      map_add' := fun w₁ w₂ => by ext u; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext u; simp [Finset.mul_sum]; congr 1; ext i; ring }
  have hdot_surj : Function.Surjective dotMap := by
    intro φ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range πu)
    let ψ : (Fin (m + 1) → K) →ₗ[K] K := φ.comp ((LinearMap.range πu).projectionOnto C hC)
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext ⟨u, hu⟩
    have hu_exp : u = ∑ i : Fin (m + 1), u i • Pi.single i (1 : K) := by
      ext j; simp [Pi.single_apply]
    have h1 : φ ⟨u, hu⟩ = ψ u := by
      change φ ⟨u, hu⟩ = φ (((LinearMap.range πu).projectionOnto C hC) u)
      congr 1
      exact (Submodule.projectionOnto_apply_left hC ⟨u, hu⟩).symm
    rw [h1]
    change ∑ i : Fin (m + 1), u i * ψ (Pi.single i 1) = ψ u
    conv_rhs => rw [hu_exp]
    simp [map_sum, map_smul, smul_eq_mul]
  have hdot_rank : Module.finrank K (LinearMap.range πu) + Module.finrank K (LinearMap.ker dotMap) = m + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker dotMap
    have h2 : LinearMap.range dotMap = ⊤ := LinearMap.range_eq_top.mpr hdot_surj
    rw [h2, finrank_top, Subspace.dual_finrank_eq, Module.finrank_pi] at h1
    simpa [Fintype.card_fin] using h1
  have hC_orth : Kv.map (permCofactor A).mulVecLin ≤ LinearMap.ker dotMap := by
    rintro w ⟨v₀, hv₀, rfl⟩
    rw [LinearMap.mem_ker]
    ext ⟨u, ⟨⟨X, hX⟩, hu⟩⟩
    change ∑ i : Fin (m + 1), u i * ((permCofactor A).mulVec v₀) i = 0
    have hhu : u = projU X := hu.symm
    rw [hhu]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    simpa [mul_assoc] using orthogonality_u_C_v hflat hX hv₀
  have hC_inj : Function.Injective (permCofactor A).mulVecLin :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det (permCofactor A)).mpr (isUnit_iff_ne_zero.mpr hdet))
  have hKv_le_ker : Module.finrank K Kv ≤ Module.finrank K (LinearMap.ker dotMap) := by
    have hle : Module.finrank K Kv ≤ Module.finrank K (Kv.map (permCofactor A).mulVecLin) := by
      let f : Kv →ₗ[K] Kv.map (permCofactor A).mulVecLin :=
        { toFun := fun v => ⟨(permCofactor A).mulVecLin v.1, ⟨v.1, v.2, rfl⟩⟩
          map_add' := fun v₁ v₂ => Subtype.ext (map_add (permCofactor A).mulVecLin v₁.1 v₂.1)
          map_smul' := fun c v => Subtype.ext (map_smul (permCofactor A).mulVecLin c v.1) }
      exact LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ h =>
        Subtype.ext (hC_inj (congr_arg Subtype.val h))
    exact hle.trans (Submodule.finrank_mono hC_orth)
  omega

/-! ## Part 4: Certified Non-Degeneracy of `A_0^(5)` (`per = 53`, `det C = 189`) -/

/-- Explicit unimodular basepoint `A_0^(5) ∈ SL_5(ℤ)`. -/
def A0_5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 1, 1, 1;
     1, 0, 1, 1, 1;
     1, 1, 0, 1, 1;
     1, 1, 1, 0, 1;
     1, 1, 1, 1, 1]

/-- Explicit permanent cofactor matrix `C(A_0^(5))`. -/
def C0_5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![11, 14, 14, 14, 11;
     14, 11, 14, 14, 11;
     14, 14, 11, 14, 11;
     14, 14, 14, 11, 11;
     11, 11, 11, 11, 9]

lemma A0_5_permanent_eq : A0_5.permanent = 53 := by
  decide +kernel

lemma permCofactor_A0_5_eq : permCofactor A0_5 = C0_5 := by
  decide +kernel

lemma C0_5_det_eq : C0_5.det = 189 := by
  decide +kernel

/-- **Certified Non-Degeneracy of `A_0^(5)`**: `per_5(A_0^(5)) = 53` and `det C(A_0^(5)) = 189`. -/
theorem A0_5_permanent_and_detCofactor :
    A0_5.permanent = 53 ∧ (permCofactor A0_5).det = 189 := by
  rw [A0_5_permanent_eq, permCofactor_A0_5_eq, C0_5_det_eq]
  exact ⟨rfl, rfl⟩

end PermSlices.FieldBlockDescent
