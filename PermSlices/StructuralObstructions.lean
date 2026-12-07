import Mathlib
import PermSlices.FieldBlockDescent

/-!
# `PermSlices.StructuralObstructions`: Unconditional Structural Theorems Toward Linear Collapse

Pure-kernel Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Certified Theorems
1. **Zero-Level Forcing (`zero_level_forcing`)**:
   For any subspace `W ≤ M_{m+1}(K)` with `W ⊆ {per = 0}` and `V ≤ frobPerp W`, if
   `dim_K V = (m+1)^2 - dim_K W`, then every base point `A₀` orthogonal to `V` satisfies
   `A₀ ∈ W` and hence `A₀.permanent = 0`.
2. **Rank-1 Cofactor Factorization & Full-Block Killer for `(r, s)`-Compressions
   (`compression_permanent_zero`, `compression_cofactor_zero_outside`,
    `compression_cofactor_rank1_factorization`, `compression_full_block_killer`)**:
   For any `r = r' + 1`, `s = s' + 1` with `r + s = n + 1` and any matrix `X` vanishing on
   the bottom-right `r × s` block `B`, `rectPerm X = 0`, `rectCofactor X` vanishes outside `B`,
   and on `B` it factors as the exact rank-1 outer product `rectPerm(L_hat i) * rectPerm(U_hat j)`.
   Consequently, any `A₀` orthogonal to a full-block cofactor span vanishes on `B` and has
   `rectPerm A₀ = 0`.
3. **Two-Row Dual Pairing Identity (`two_row_dual_pairing_eq_permanent`)**:
   Over any commutative ring `R` and any `n = m + 2 ≥ 2`, the permanent cofactor rows `c₀, c₁`
   satisfy `c₀ = M₀₁ a₁`, `c₁ = M₀₁ᵀ a₀`, and `a₀ᵀ M₀₁ a₁ = per(A)`. Whenever `M₀₁` is
   invertible with `M₀₁ * M_inv = 1`, `c₀ᵀ M_invᵀ c₁ = per(A)` unconditionally.
4. **Invertibility of the `Q₄(J_n, X)` Operator `T_op` (`T_op_on_Vds`, `T_op_eq_zero_imp`)**:
   Over any field `K` of characteristic `0` and any `n ≥ 3`, the symmetric operator
   `T(Y) = 6 Y - 3 (Y 1) 1ᵀ - 3 1 (1ᵀ Y)` acts as `6 • Y` on `V_ds(J_n)` and is injective.
5. **Single-Zero Degree-Drop at `n = 4` (`n4_single_zero_Q3_Q4_vanish`)**:
   If `A ∈ M₄(R)` has `A 3 3 = 0` and `X ∈ M₄(R)` vanishes on row `3` and column `3`,
   then `per₄(A + t X)` has degree at most `2` in `t` (both `t³` and `t⁴` coefficients vanish).
-/

namespace PermSlices.StructuralObstructions

open Matrix Finset BigOperators

/-! ## Part 1: Frobenius Bilinear Pairing and Zero-Level Forcing -/

section ZeroLevelForcing

variable {K : Type*} [Field K]

/-- Non-Hermitian bilinear Frobenius pairing `⟨A, B⟩_F = ∑ i, ∑ j, A i j * B i j`. -/
def frobPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : K :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

lemma frobPair_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    frobPair A B = frobPair B A := by
  unfold frobPair
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma frobPair_add_left {n : ℕ} (A₁ A₂ B : Matrix (Fin n) (Fin n) K) :
    frobPair (A₁ + A₂) B = frobPair A₁ B + frobPair A₂ B := by
  simp only [frobPair, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobPair_smul_left {n : ℕ} (c : K) (A B : Matrix (Fin n) (Fin n) K) :
    frobPair (c • A) B = c * frobPair A B := by
  simp only [frobPair, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma frobPair_add_right {n : ℕ} (A B₁ B₂ : Matrix (Fin n) (Fin n) K) :
    frobPair A (B₁ + B₂) = frobPair A B₁ + frobPair A B₂ := by
  rw [frobPair_comm, frobPair_add_left, frobPair_comm, frobPair_comm B₂]

lemma frobPair_smul_right {n : ℕ} (c : K) (A B : Matrix (Fin n) (Fin n) K) :
    frobPair A (c • B) = c * frobPair A B := by
  rw [frobPair_comm, frobPair_smul_left, frobPair_comm]

/-- Orthogonal complement of a subspace `W ≤ M_n(K)` under `frobPair`. -/
def frobPerp {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {A | ∀ B ∈ W, frobPair A B = 0}
  add_mem' ha hb B hB := by rw [frobPair_add_left, ha B hB, hb B hB, add_zero]
  zero_mem' B _ := by simp [frobPair]
  smul_mem' c A hA B hB := by rw [frobPair_smul_left, hA B hB, mul_zero]

lemma mem_frobPerp_iff {n : ℕ} {W : Submodule K (Matrix (Fin n) (Fin n) K)}
    {A : Matrix (Fin n) (Fin n) K} :
    A ∈ frobPerp W ↔ ∀ B ∈ W, frobPair A B = 0 := Iff.rfl

/-- Linear map `A ↦ (B ↦ frobPair A B)` from `M_n(K)` to `Dual K W`. -/
def frobRestrictDual {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Matrix (Fin n) (Fin n) K →ₗ[K] Module.Dual K W where
  toFun A :=
    { toFun := fun B => frobPair A B.1
      map_add' := fun B₁ B₂ => frobPair_add_right A B₁.1 B₂.1
      map_smul' := fun c B => by simpa using frobPair_smul_right c A B.1 }
  map_add' A₁ A₂ := by ext B; exact frobPair_add_left A₁ A₂ B.1
  map_smul' c A := by ext B; simpa using frobPair_smul_left c A B.1

lemma ker_frobRestrictDual {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    LinearMap.ker (frobRestrictDual W) = frobPerp W := by
  ext A
  simp only [LinearMap.mem_ker, mem_frobPerp_iff, LinearMap.ext_iff, LinearMap.zero_apply,
    frobRestrictDual, LinearMap.coe_mk, AddHom.coe_mk, Subtype.forall]

lemma frobRestrictDual_surjective {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Function.Surjective (frobRestrictDual W) := by
  intro φ
  -- Extend `φ : W →ₗ[K] K` to `ψ : M_n(K) →ₗ[K] K` using a linear projection onto `W`.
  obtain ⟨p, hp⟩ := W.exists_isCompl
  let proj : Matrix (Fin n) (Fin n) K →ₗ[K] W := W.projectionOnto p hp
  let ψ : Matrix (Fin n) (Fin n) K →ₗ[K] K := φ.comp proj
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ψ (Matrix.single i j 1)
  refine ⟨A, ?_⟩
  ext ⟨B, hB⟩
  have h1 : (frobRestrictDual W A) ⟨B, hB⟩ = frobPair A B := rfl
  rw [h1]
  have hB_exp : B = ∑ i : Fin n, ∑ j : Fin n, B i j • Matrix.single i j (1 : K) := by
    ext i j
    simp [Matrix.sum_apply, Matrix.single, ite_and]
  have hψB : ψ B = frobPair A B := by
    conv_lhs => rw [hB_exp]
    simp only [map_sum, map_smul, smul_eq_mul, frobPair, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [← hψB]
  change φ (W.projectionOnto p hp (⟨B, hB⟩ : W)) = φ ⟨B, hB⟩
  rw [Submodule.projectionOnto_apply_left hp ⟨B, hB⟩]

lemma finrank_add_finrank_frobPerp {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Module.finrank K W + Module.finrank K (frobPerp W) = n * n := by
  have h := LinearMap.finrank_range_add_finrank_ker (frobRestrictDual W)
  rw [LinearMap.range_eq_top.mpr (frobRestrictDual_surjective W), finrank_top,
    Subspace.dual_finrank_eq, ker_frobRestrictDual] at h
  have hM : Module.finrank K (Matrix (Fin n) (Fin n) K) = n * n := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  omega

lemma le_frobPerp_frobPerp {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    W ≤ frobPerp (frobPerp W) := by
  intro A hA B hB
  rw [frobPair_comm]
  exact hB A hA

lemma frobPerp_frobPerp {n : ℕ} (W : Submodule K (Matrix (Fin n) (Fin n) K)) :
    frobPerp (frobPerp W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_frobPerp_frobPerp W)
  have h1 := finrank_add_finrank_frobPerp W
  have h2 := finrank_add_finrank_frobPerp (frobPerp W)
  omega

/-- **Theorem (Zero-Level Forcing)**:
If `W ≤ M_{m+1}(K)` lies in `{per = 0}` and a subspace `V ≤ frobPerp W` (such as the permanent
cofactor span `span{C(X) : X ∈ W}`) attains the maximal dimension `(m+1)^2 - dim_K W`, then
every base point `A₀ ∈ frobPerp V` must lie in `W`, forcing `A₀.permanent = 0`. -/
theorem zero_level_forcing {m : ℕ}
    (W V : Submodule K (Matrix (Fin (m + 1)) (Fin (m + 1)) K))
    (hW_zero : ∀ X ∈ W, X.permanent = 0)
    (hV_le : V ≤ frobPerp W)
    (hV_dim : Module.finrank K V = (m + 1) * (m + 1) - Module.finrank K W)
    (A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hA₀_perp : A₀ ∈ frobPerp V) :
    A₀ ∈ W ∧ A₀.permanent = 0 := by
  have hdim_sum := finrank_add_finrank_frobPerp W
  have hV_eq : V = frobPerp W :=
    Submodule.eq_of_le_of_finrank_eq hV_le (by omega)
  rw [hV_eq, frobPerp_frobPerp] at hA₀_perp
  exact ⟨hA₀_perp, hW_zero A₀ hA₀_perp⟩

end ZeroLevelForcing

/-! ## Part 2: Generalized Permanent & Rank-1 Cofactor Factorization for `(r, s)`-Compressions -/

section CompressionRank1

/-- Generalized permanent of a square matrix `M : Matrix α β R` summed over all bijections
`α ≃ β`. When `α = β = Fin n`, this equals `Matrix.permanent`. -/
def rectPerm {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (M : Matrix α β R) : R :=
  ∑ σ : α ≃ β, ∏ i : α, M i (σ i)

lemma rectPerm_eq_permanent {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    rectPerm M = M.permanent := by
  unfold rectPerm Matrix.permanent
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

private lemma card_fin_ne {k : ℕ} (p : Fin k) :
    Fintype.card {x : Fin k // x ≠ p} = k - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have h1 : Fintype.card {x : Fin k // x = p} = 1 := Fintype.card_unique
  omega

/-- An `(r' + 1, s' + 1)`-compression matrix of order `n = r' + s' + 1`, indexed by
`Fin s' ⊕ Fin (r' + 1)` and `Fin r' ⊕ Fin (s' + 1)` so that the bottom-right block
`B = inr × inr` has size `(r' + 1) × (s' + 1)` with `(r'+1) + (s'+1) = n + 1`. -/
def IsCompression {r' s' : ℕ} {R : Type*} [Zero R]
    (X : Matrix (Fin s' ⊕ Fin (r' + 1)) (Fin r' ⊕ Fin (s' + 1)) R) : Prop :=
  ∀ (i : Fin (r' + 1)) (j : Fin (s' + 1)), X (Sum.inr i) (Sum.inr j) = 0

/-- **Frobenius–König Vanishing for `(r, s)`-Compressions**:
Every matrix vanishing on a bottom-right `(r'+1) × (s'+1)` block has `rectPerm X = 0`. -/
theorem compression_permanent_zero {r' s' : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin s' ⊕ Fin (r' + 1)) (Fin r' ⊕ Fin (s' + 1)) R)
    (hX : IsCompression X) :
    rectPerm X = 0 := by
  unfold rectPerm
  apply Finset.sum_eq_zero
  intro σ _
  by_contra hne
  have hall : ∀ i : Fin (r' + 1), ∃ j : Fin r', σ (Sum.inr i) = Sum.inl j := by
    intro i
    cases h : σ (Sum.inr i) with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      exfalso
      apply hne
      apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr i))
      rw [h, hX i j]
  choose f hf using hall
  have hinj : Function.Injective f := by
    intro i₁ i₂ hEq
    have : σ (Sum.inr i₁) = σ (Sum.inr i₂) := by rw [hf i₁, hf i₂, hEq]
    exact Sum.inr.inj (σ.injective this)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Cofactor `C(X)_{p, q}` as the generalized permanent of the minor deleting row `p` and col `q`. -/
def rectCofactor {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (X : Matrix α β R) (p : α) (q : β) : R :=
  rectPerm (X.submatrix (Subtype.val : {a : α // a ≠ p} → α)
                        (Subtype.val : {b : β // b ≠ q} → β))

/-- **Cofactor Vanishing Outside the Zero Block `B`**:
If `X` is an `(r'+1, s'+1)`-compression, then `C(X)_{p, q} = 0` whenever `(p, q) ∉ inr × inr`. -/
theorem compression_cofactor_zero_outside {r' s' : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin s' ⊕ Fin (r' + 1)) (Fin r' ⊕ Fin (s' + 1)) R)
    (hX : IsCompression X)
    (p : Fin s' ⊕ Fin (r' + 1)) (q : Fin r' ⊕ Fin (s' + 1))
    (hout : ¬ (Sum.isRight p ∧ Sum.isRight q)) :
    rectCofactor X p q = 0 := by
  unfold rectCofactor rectPerm
  apply Finset.sum_eq_zero
  intro σ _
  by_contra hne
  cases p with
  | inl p₀ =>
    have hall : ∀ i : Fin (r' + 1), ∃ j : Fin r', (σ ⟨Sum.inr i, by simp⟩).1 = Sum.inl j := by
      intro i
      cases h : (σ ⟨Sum.inr i, by simp⟩).1 with
      | inl j => exact ⟨j, rfl⟩
      | inr j =>
        exfalso
        apply hne
        apply Finset.prod_eq_zero (Finset.mem_univ ⟨Sum.inr i, by simp⟩)
        simp only [Matrix.submatrix_apply, h, hX i j]
    choose f hf using hall
    have hinj : Function.Injective f := by
      intro i₁ i₂ hEq
      have h1 : σ ⟨Sum.inr i₁, by simp⟩ = σ ⟨Sum.inr i₂, by simp⟩ :=
        Subtype.ext (by rw [hf i₁, hf i₂, hEq])
      exact Sum.inr.inj (congr_arg Subtype.val (σ.injective h1))
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  | inr p₀ =>
    cases q with
    | inr q₀ => exact hout ⟨rfl, rfl⟩
    | inl q₀ =>
      have hall : ∀ i : {i : Fin (r' + 1) // i ≠ p₀},
          ∃ j : {j : Fin r' // j ≠ q₀},
            (σ ⟨Sum.inr i.1, fun h => i.2 (Sum.inr.inj h)⟩).1 = Sum.inl j.1 := by
        intro i
        have hmem := (σ ⟨Sum.inr i.1, fun h => i.2 (Sum.inr.inj h)⟩).2
        cases h : (σ ⟨Sum.inr i.1, fun h => i.2 (Sum.inr.inj h)⟩).1 with
        | inl j => exact ⟨⟨j, fun hj => hmem (by rw [h, hj])⟩, rfl⟩
        | inr j =>
          exfalso
          apply hne
          apply Finset.prod_eq_zero (Finset.mem_univ ⟨Sum.inr i.1, fun h => i.2 (Sum.inr.inj h)⟩)
          simp only [Matrix.submatrix_apply, h, hX i.1 j]
      choose f hf using hall
      have hinj : Function.Injective f := by
        intro i₁ i₂ hEq
        have h1 : σ ⟨Sum.inr i₁.1, fun h => i₁.2 (Sum.inr.inj h)⟩ =
                  σ ⟨Sum.inr i₂.1, fun h => i₂.2 (Sum.inr.inj h)⟩ :=
          Subtype.ext (by rw [hf i₁, hf i₂, hEq])
        exact Subtype.ext (Sum.inr.inj (congr_arg Subtype.val (σ.injective h1)))
      have hcard := Fintype.card_le_of_injective f hinj
      rw [card_fin_ne p₀, card_fin_ne q₀] at hcard
      have hr' : 0 < r' := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 q₀)
      omega

/-- **Theorem (Rank-1 Cofactor Outer-Product Factorization)**:
Inside the zero block `B = inr × inr` of an `(r'+1, s'+1)`-compression `X`, the permanent
cofactor factors as the exact rank-1 outer product independent of the top-left block `P`:
`C(X)_{inr i₀, inr j₀} = rectPerm(L_{hat i₀}) * rectPerm(U_{hat j₀})`. -/
theorem compression_cofactor_rank1_factorization {r' s' : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin s' ⊕ Fin (r' + 1)) (Fin r' ⊕ Fin (s' + 1)) R)
    (hX : IsCompression X)
    (i₀ : Fin (r' + 1)) (j₀ : Fin (s' + 1)) :
    rectCofactor X (Sum.inr i₀) (Sum.inr j₀) =
      rectPerm (Matrix.of fun (i : {i : Fin (r' + 1) // i ≠ i₀}) (c : Fin r') =>
                  X (Sum.inr i.1) (Sum.inl c)) *
      rectPerm (Matrix.of fun (r : Fin s') (j : {j : Fin (s' + 1) // j ≠ j₀}) =>
                  X (Sum.inl r) (Sum.inr j.1)) := by
  unfold rectCofactor rectPerm
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  let Row := {a : Fin s' ⊕ Fin (r' + 1) // a ≠ Sum.inr i₀}
  let Col := {b : Fin r' ⊕ Fin (s' + 1) // b ≠ Sum.inr j₀}
  let R_sub := {i : Fin (r' + 1) // i ≠ i₀}
  let S_sub := {j : Fin (s' + 1) // j ≠ j₀}
  let eRow : Row ≃ Fin s' ⊕ R_sub :=
    { toFun := fun ⟨a, ha⟩ => match a, ha with
        | Sum.inl r, _ => Sum.inl r
        | Sum.inr i, ha => Sum.inr ⟨i, fun h => ha (by rw [h])⟩
      invFun := fun s => match s with
        | Sum.inl r => ⟨Sum.inl r, by simp⟩
        | Sum.inr ⟨i, hi⟩ => ⟨Sum.inr i, fun h => hi (Sum.inr.inj h)⟩
      left_inv := fun ⟨a, ha⟩ => by cases a <;> rfl
      right_inv := fun s => by rcases s with r | ⟨i, hi⟩ <;> rfl }
  let eCol : Col ≃ Fin r' ⊕ S_sub :=
    { toFun := fun ⟨b, hb⟩ => match b, hb with
        | Sum.inl c, _ => Sum.inl c
        | Sum.inr j, hb => Sum.inr ⟨j, fun h => hb (by rw [h])⟩
      invFun := fun s => match s with
        | Sum.inl c => ⟨Sum.inl c, by simp⟩
        | Sum.inr ⟨j, hj⟩ => ⟨Sum.inr j, fun h => hj (Sum.inr.inj h)⟩
      left_inv := fun ⟨b, hb⟩ => by cases b <;> rfl
      right_inv := fun s => by rcases s with c | ⟨j, hj⟩ <;> rfl }
  let pairToEquiv : (R_sub ≃ Fin r') × (Fin s' ≃ S_sub) → (Row ≃ Col) := fun ⟨τL, τU⟩ =>
    eRow.trans ((Equiv.sumCongr τU τL).trans ((Equiv.sumComm S_sub (Fin r')).trans eCol.symm))
  have h_inj : Function.Injective pairToEquiv := by
    intro ⟨τL₁, τU₁⟩ ⟨τL₂, τU₂⟩ hEq
    refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun r => ?_)
    · have := congr_arg (fun e : Row ≃ Col => eCol (e (eRow.symm (Sum.inr i)))) hEq
      simpa [pairToEquiv] using this
    · have := congr_arg (fun e : Row ≃ Col => eCol (e (eRow.symm (Sum.inl r)))) hEq
      simpa [pairToEquiv] using this
  have h_restrict :
      (∑ σ : Row ≃ Col, ∏ a : Row, X a.1 (σ a).1) =
      ∑ σ ∈ Finset.univ.image pairToEquiv, ∏ a : Row, X a.1 (σ a).1 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro σ _ hnotmem
    by_contra hne
    have hL : ∀ i : R_sub, ∃ c : Fin r', eCol (σ (eRow.symm (Sum.inr i))) = Sum.inl c := by
      intro i
      cases h : eCol (σ (eRow.symm (Sum.inr i))) with
      | inl c => exact ⟨c, rfl⟩
      | inr j =>
        exfalso
        apply hne
        apply Finset.prod_eq_zero (Finset.mem_univ (eRow.symm (Sum.inr i)))
        have hcol : σ (eRow.symm (Sum.inr i)) = eCol.symm (Sum.inr j) := by
          rw [← h, eCol.symm_apply_apply]
        have hval : (σ (eRow.symm (Sum.inr i))).1 = Sum.inr j.1 := by
          rw [hcol]; rfl
        have ha : (eRow.symm (Sum.inr i)).1 = Sum.inr i.1 := rfl
        rw [ha, hval, hX i.1 j.1]
    choose fL hfL using hL
    have hfL_inj : Function.Injective fL := by
      intro i₁ i₂ hEq
      have h1 : eCol (σ (eRow.symm (Sum.inr i₁))) = eCol (σ (eRow.symm (Sum.inr i₂))) := by
        rw [hfL i₁, hfL i₂, hEq]
      exact Sum.inr.inj (eRow.symm.injective (σ.injective (eCol.injective h1)))
    have hcardL : Fintype.card R_sub = Fintype.card (Fin r') := by
      rw [card_fin_ne i₀, Fintype.card_fin]; omega
    have hfL_bij : Function.Bijective fL :=
      (Fintype.bijective_iff_injective_and_card fL).mpr ⟨hfL_inj, hcardL⟩
    let τL : R_sub ≃ Fin r' := Equiv.ofBijective fL hfL_bij
    have hU : ∀ r : Fin s', ∃ j : S_sub, eCol (σ (eRow.symm (Sum.inl r))) = Sum.inr j := by
      intro r
      cases h : eCol (σ (eRow.symm (Sum.inl r))) with
      | inr j => exact ⟨j, rfl⟩
      | inl c =>
        exfalso
        obtain ⟨i, hi⟩ := hfL_bij.2 c
        have h1 : eCol (σ (eRow.symm (Sum.inl r))) = eCol (σ (eRow.symm (Sum.inr i))) := by
          rw [h, hfL i, hi]
        exact Sum.inl_ne_inr (eRow.symm.injective (σ.injective (eCol.injective h1)))
    choose fU hfU using hU
    have hfU_inj : Function.Injective fU := by
      intro r₁ r₂ hEq
      have h1 : eCol (σ (eRow.symm (Sum.inl r₁))) = eCol (σ (eRow.symm (Sum.inl r₂))) := by
        rw [hfU r₁, hfU r₂, hEq]
      exact Sum.inl.inj (eRow.symm.injective (σ.injective (eCol.injective h1)))
    have hcardU : Fintype.card (Fin s') = Fintype.card S_sub := by
      rw [card_fin_ne j₀, Fintype.card_fin]; omega
    let τU : Fin s' ≃ S_sub :=
      Equiv.ofBijective fU ((Fintype.bijective_iff_injective_and_card fU).mpr ⟨hfU_inj, hcardU⟩)
    apply hnotmem
    refine Finset.mem_image.mpr ⟨(τL, τU), Finset.mem_univ _, ?_⟩
    apply Equiv.ext
    intro a
    apply eCol.injective
    have ha := eRow.symm_apply_apply a
    rw [← ha]
    cases eRow a with
    | inl r =>
      have : pairToEquiv (τL, τU) (eRow.symm (Sum.inl r)) = eCol.symm (Sum.inr (τU r)) := by
        simp [pairToEquiv]
      rw [this, eCol.apply_symm_apply, hfU r]
      rfl
    | inr i =>
      have : pairToEquiv (τL, τU) (eRow.symm (Sum.inr i)) = eCol.symm (Sum.inl (τL i)) := by
        simp [pairToEquiv]
      rw [this, eCol.apply_symm_apply, hfL i]
      rfl
  rw [h_restrict, Finset.sum_image (fun p₁ _ p₂ _ h => h_inj h), Finset.sum_mul_sum,
    ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨τL, τU⟩ _ => ?_
  rw [Fintype.prod_equiv eRow _
        (fun z => X (eRow.symm z).1 (pairToEquiv (τL, τU) (eRow.symm z)).1) (fun a => by simp)]
  rw [Fintype.prod_sum_type, mul_comm]
  rfl

/-- **Corollary (Full-Block Killer)**:
If `A₀` vanishes on the bottom-right `(r'+1) × (s'+1)` block `B = inr × inr`, then `rectPerm A₀ = 0`. -/
theorem compression_full_block_killer {r' s' : ℕ} {R : Type*} [CommRing R]
    (A₀ : Matrix (Fin s' ⊕ Fin (r' + 1)) (Fin r' ⊕ Fin (s' + 1)) R)
    (hB : ∀ (i : Fin (r' + 1)) (j : Fin (s' + 1)), A₀ (Sum.inr i) (Sum.inr j) = 0) :
    rectPerm A₀ = 0 :=
  compression_permanent_zero A₀ hB

end CompressionRank1

/-! ## Part 3: Two-Row Dual Pairing Identity `c₀ᵀ M₀₁⁻ᵀ c₁ = per(A)` -/

section TwoRowDualPairing

/-- For `A : Matrix (Fin (m + 2)) (Fin (m + 2)) R`, the `(m+2) × (m+2)` matrix `M₀₁ A` whose
`(i, j)` entry is the `m × m` permanent minor obtained by deleting rows `{0, 1}` and columns
`{i, j}` when `i ≠ j`, and `0` on the diagonal `i = j`. -/
def twoRowMinorMat {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.of fun i j =>
    if i = j then 0
    else rectPerm (A.submatrix
      (Subtype.val : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} → Fin (m + 2))
      (Subtype.val : {c : Fin (m + 2) // c ≠ i ∧ c ≠ j} → Fin (m + 2)))

private lemma fin_one_ne_zero {m : ℕ} : (1 : Fin (m + 2)) ≠ 0 := by
  intro h
  have := congr_arg Fin.val h
  simp at this

private lemma fin_zero_ne_one {m : ℕ} : (0 : Fin (m + 2)) ≠ 1 :=
  Ne.symm fin_one_ne_zero

/-- Row-0 permanent cofactor identity: `C(A)_{0, i} = ∑ j, M₀₁(A)_{i, j} * A_{1, j}`. -/
theorem two_row_cofactor0_eq {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (i : Fin (m + 2)) :
    rectCofactor A 0 i = ∑ j : Fin (m + 2), twoRowMinorMat A i j * A 1 j := by
  unfold rectCofactor twoRowMinorMat rectPerm
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  let Row0 := {r : Fin (m + 2) // r ≠ 0}
  let Coli := {c : Fin (m + 2) // c ≠ i}
  let r1 : Row0 := ⟨1, fin_one_ne_zero⟩
  have hpart :
      (∑ σ : Row0 ≃ Coli, ∏ r : Row0, A r.1 (σ r).1) =
      ∑ j : Coli, ∑ σ ∈ Finset.univ.filter (fun σ : Row0 ≃ Coli => σ r1 = j),
        ∏ r : Row0, A r.1 (σ r).1 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Row0 ≃ Coli => σ r1)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hrhs :
      (∑ j : Fin (m + 2),
        (if i = j then (0 : R)
         else ∑ τ : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} ≃ {c : Fin (m + 2) // c ≠ i ∧ c ≠ j},
              ∏ r, A r.1 (τ r).1) * A 1 j) =
      ∑ j : Coli,
        (∑ τ : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} ≃ {c : Fin (m + 2) // c ≠ i ∧ c ≠ j.1},
          ∏ r, A r.1 (τ r).1) * A 1 j.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + 2) => j ≠ i)]
    have hzero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => ¬ j ≠ i),
          (if i = j then (0 : R)
           else ∑ τ : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} ≃ {c : Fin (m + 2) // c ≠ i ∧ c ≠ j},
                ∏ r, A r.1 (τ r).1) * A 1 j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simp [hj]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (j : Coli) _ => j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ h; exact Subtype.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro j _; simp [Ne.symm j.2]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  let Row01 := {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1}
  let Colij := {c : Fin (m + 2) // c ≠ i ∧ c ≠ j.1}
  let liftEquiv (τ : Row01 ≃ Colij) : Row0 ≃ Coli :=
    { toFun := fun r =>
        if hr : r.1 = 1 then j
        else ⟨(τ ⟨r.1, r.2, hr⟩).1, (τ ⟨r.1, r.2, hr⟩).2.1⟩
      invFun := fun c =>
        if hc : c.1 = j.1 then r1
        else ⟨(τ.symm ⟨c.1, c.2, hc⟩).1, (τ.symm ⟨c.1, c.2, hc⟩).2.1⟩
      left_inv := fun r => by
        by_cases hr : r.1 = 1
        · simp [hr, r1]; exact Subtype.ext hr.symm
        · have hne : (τ ⟨r.1, r.2, hr⟩).1 ≠ j.1 := (τ ⟨r.1, r.2, hr⟩).2.2
          simp [hr, hne]
      right_inv := fun c => by
        by_cases hc : c.1 = j.1
        · simp [hc, r1]; exact Subtype.ext hc.symm
        · have hne : (τ.symm ⟨c.1, c.2, hc⟩).1 ≠ 1 := (τ.symm ⟨c.1, c.2, hc⟩).2.2
          simp [hc, hne] }
  symm
  refine Finset.sum_nbij (fun τ => liftEquiv τ) ?_ ?_ ?_ ?_
  · intro τ _
    simp [liftEquiv, r1]
  · intro τ₁ _ τ₂ _ hEq
    apply Equiv.ext; intro r; apply Subtype.ext
    have h1 := Equiv.congr_fun hEq ⟨r.1, r.2.1⟩
    simp only [liftEquiv, Equiv.coe_fn_mk, r.2.2, ↓reduceDIte] at h1
    exact Subtype.mk.inj h1
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let τ : Row01 ≃ Colij :=
      { toFun := fun r =>
          ⟨(σ ⟨r.1, r.2.1⟩).1, (σ ⟨r.1, r.2.1⟩).2, fun h => by
            have h1 : σ ⟨r.1, r.2.1⟩ = j := Subtype.ext h
            rw [← hσ] at h1
            exact r.2.2 (congr_arg Subtype.val (σ.injective h1))⟩
        invFun := fun c =>
          ⟨(σ.symm ⟨c.1, c.2.1⟩).1, (σ.symm ⟨c.1, c.2.1⟩).2, fun h => by
            have h1 : σ.symm ⟨c.1, c.2.1⟩ = r1 := Subtype.ext h
            have h2 := congr_arg σ h1
            rw [Equiv.apply_symm_apply, hσ] at h2
            exact c.2.2 (congr_arg Subtype.val h2)⟩
        left_inv := fun r => by ext; simp
        right_inv := fun c => by ext; simp }
    refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext r
    by_cases hr : r.1 = 1
    · have : r = r1 := Subtype.ext hr
      rw [this]; simp [liftEquiv, r1, hσ]
    · simp [liftEquiv, τ, hr]
  · intro τ _
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Row0 => A r.1 (liftEquiv τ r).1)
      (Finset.mem_univ r1), mul_comm]
    congr 1
    refine Finset.prod_bij (fun (r : Row01) _ => (⟨r.1, r.2.1⟩ : Row0)) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, r1]
      intro h; exact r.2.2 (Subtype.mk.inj h)
    · intro r₁ _ r₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, r1] at hr
      exact ⟨⟨r.1, r.2, fun h => hr (Subtype.ext h)⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      simp [liftEquiv, r.2.2]

/-- Row-1 permanent cofactor identity: `C(A)_{1, j} = ∑ i, M₀₁(A)_{i, j} * A_{0, i}`. -/
theorem two_row_cofactor1_eq {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (j : Fin (m + 2)) :
    rectCofactor A 1 j = ∑ i : Fin (m + 2), twoRowMinorMat A i j * A 0 i := by
  unfold rectCofactor twoRowMinorMat rectPerm
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  let Row1 := {r : Fin (m + 2) // r ≠ 1}
  let Colj := {c : Fin (m + 2) // c ≠ j}
  let r0 : Row1 := ⟨0, fin_zero_ne_one⟩
  have hpart :
      (∑ σ : Row1 ≃ Colj, ∏ r : Row1, A r.1 (σ r).1) =
      ∑ i : Colj, ∑ σ ∈ Finset.univ.filter (fun σ : Row1 ≃ Colj => σ r0 = i),
        ∏ r : Row1, A r.1 (σ r).1 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Row1 ≃ Colj => σ r0)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  have hrhs :
      (∑ i : Fin (m + 2),
        (if i = j then (0 : R)
         else ∑ τ : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} ≃ {c : Fin (m + 2) // c ≠ i ∧ c ≠ j},
              ∏ r, A r.1 (τ r).1) * A 0 i) =
      ∑ i : Colj,
        (∑ τ : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} ≃ {c : Fin (m + 2) // c ≠ i.1 ∧ c ≠ j},
          ∏ r, A r.1 (τ r).1) * A 0 i.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (m + 2) => i ≠ j)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) => ¬ i ≠ j),
          (if i = j then (0 : R)
           else ∑ τ : {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1} ≃ {c : Fin (m + 2) // c ≠ i ∧ c ≠ j},
                ∏ r, A r.1 (τ r).1) * A 0 i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      simp [hi]
    rw [hzero, add_zero]
    symm
    refine Finset.sum_bij (fun (i : Colj) _ => i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro i₁ _ i₂ _ h; exact Subtype.ext h
    · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro i _; simp [i.2]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  let Row01 := {r : Fin (m + 2) // r ≠ 0 ∧ r ≠ 1}
  let Colij := {c : Fin (m + 2) // c ≠ i.1 ∧ c ≠ j}
  let liftEquiv (τ : Row01 ≃ Colij) : Row1 ≃ Colj :=
    { toFun := fun r =>
        if hr : r.1 = 0 then i
        else ⟨(τ ⟨r.1, hr, r.2⟩).1, (τ ⟨r.1, hr, r.2⟩).2.2⟩
      invFun := fun c =>
        if hc : c.1 = i.1 then r0
        else ⟨(τ.symm ⟨c.1, hc, c.2⟩).1, (τ.symm ⟨c.1, hc, c.2⟩).2.2⟩
      left_inv := fun r => by
        by_cases hr : r.1 = 0
        · simp [hr, r0]; exact Subtype.ext hr.symm
        · have hne : (τ ⟨r.1, hr, r.2⟩).1 ≠ i.1 := (τ ⟨r.1, hr, r.2⟩).2.1
          simp [hr, hne]
      right_inv := fun c => by
        by_cases hc : c.1 = i.1
        · simp [hc, r0]; exact Subtype.ext hc.symm
        · have hne : (τ.symm ⟨c.1, hc, c.2⟩).1 ≠ 0 := (τ.symm ⟨c.1, hc, c.2⟩).2.1
          simp [hc, hne] }
  symm
  refine Finset.sum_nbij (fun τ => liftEquiv τ) ?_ ?_ ?_ ?_
  · intro τ _
    simp [liftEquiv, r0]
  · intro τ₁ _ τ₂ _ hEq
    apply Equiv.ext; intro r; apply Subtype.ext
    have h1 := Equiv.congr_fun hEq ⟨r.1, r.2.2⟩
    simp only [liftEquiv, Equiv.coe_fn_mk, r.2.1, ↓reduceDIte] at h1
    exact Subtype.mk.inj h1
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let τ : Row01 ≃ Colij :=
      { toFun := fun r =>
          ⟨(σ ⟨r.1, r.2.2⟩).1, fun h => by
            have h1 : σ ⟨r.1, r.2.2⟩ = i := Subtype.ext h
            rw [← hσ] at h1
            exact r.2.1 (congr_arg Subtype.val (σ.injective h1)),
            (σ ⟨r.1, r.2.2⟩).2⟩
        invFun := fun c =>
          ⟨(σ.symm ⟨c.1, c.2.2⟩).1, fun h => by
            have h1 : σ.symm ⟨c.1, c.2.2⟩ = r0 := Subtype.ext h
            have h2 := congr_arg σ h1
            rw [Equiv.apply_symm_apply, hσ] at h2
            exact c.2.1 (congr_arg Subtype.val h2),
            (σ.symm ⟨c.1, c.2.2⟩).2⟩
        left_inv := fun r => by ext; simp
        right_inv := fun c => by ext; simp }
    refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext r
    by_cases hr : r.1 = 0
    · have : r = r0 := Subtype.ext hr
      rw [this]; simp [liftEquiv, r0, hσ]
    · simp [liftEquiv, τ, hr]
  · intro τ _
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Row1 => A r.1 (liftEquiv τ r).1)
      (Finset.mem_univ r0), mul_comm]
    congr 1
    refine Finset.prod_bij (fun (r : Row01) _ => (⟨r.1, r.2.2⟩ : Row1)) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, r0]
      intro h; exact r.2.1 (Subtype.mk.inj h)
    · intro r₁ _ r₂ _ h
      exact Subtype.ext (Subtype.mk.inj h)
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, r0] at hr
      exact ⟨⟨r.1, fun h => hr (Subtype.ext h), r.2⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      simp [liftEquiv, r.2.1]

/-- Permanent expansion along row `0`: `per(A) = ∑ i, A_{0, i} * C(A)_{0, i}`. -/
theorem permanent_expand_row0 {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    A.permanent = ∑ i : Fin (m + 2), A 0 i * rectCofactor A 0 i := by
  rw [← rectPerm_eq_permanent]
  unfold rectCofactor rectPerm
  simp only [Matrix.submatrix_apply]
  have hpart :
      (∑ σ : Fin (m + 2) ≃ Fin (m + 2), ∏ r : Fin (m + 2), A r (σ r)) =
      ∑ i : Fin (m + 2), ∑ σ ∈ Finset.univ.filter (fun σ : Fin (m + 2) ≃ Fin (m + 2) => σ 0 = i),
        ∏ r : Fin (m + 2), A r (σ r) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun σ : Fin (m + 2) ≃ Fin (m + 2) => σ 0)
      (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  let Row0 := {r : Fin (m + 2) // r ≠ 0}
  let Coli := {c : Fin (m + 2) // c ≠ i}
  let lift0 (τ : Row0 ≃ Coli) : Fin (m + 2) ≃ Fin (m + 2) :=
    { toFun := fun r => if hr : r = 0 then i else (τ ⟨r, hr⟩).1
      invFun := fun c => if hc : c = i then 0 else (τ.symm ⟨c, hc⟩).1
      left_inv := fun r => by
        by_cases hr : r = 0
        · simp [hr]
        · have hne : (τ ⟨r, hr⟩).1 ≠ i := (τ ⟨r, hr⟩).2
          simp [hr, hne]
      right_inv := fun c => by
        by_cases hc : c = i
        · simp [hc]
        · have hne : (τ.symm ⟨c, hc⟩).1 ≠ 0 := (τ.symm ⟨c, hc⟩).2
          simp [hc, hne] }
  symm
  refine Finset.sum_nbij (fun τ => lift0 τ) ?_ ?_ ?_ ?_
  · intro τ _; simp [lift0]
  · intro τ₁ _ τ₂ _ hEq
    apply Equiv.ext; intro r; apply Subtype.ext
    have h1 := Equiv.congr_fun hEq r.1
    simpa [lift0, r.2] using h1
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let τ : Row0 ≃ Coli :=
      { toFun := fun r => ⟨σ r.1, fun h => r.2 (σ.injective (h.trans hσ.symm))⟩
        invFun := fun c => ⟨σ.symm c.1, fun h => c.2 (by have h1 := congr_arg σ h; rw [Equiv.apply_symm_apply, hσ] at h1; exact h1)⟩
        left_inv := fun r => by ext; simp
        right_inv := fun c => by ext; simp }
    refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    ext r
    by_cases hr : r = 0
    · simp [lift0, hr, hσ]
    · simp [lift0, τ, hr]
  · intro τ _
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin (m + 2) => A r (lift0 τ r))
      (Finset.mem_univ 0)]
    congr 1
    refine Finset.prod_bij (fun (r : Row0) _ => r.1) ?_ ?_ ?_ ?_
    · intro r _; simp [Finset.mem_erase, r.2]
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
      exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩
    · intro r _; simp [lift0, r.2]

/-- **Theorem (Two-Row Dual Pairing Identity)**:
For any commutative ring `R`, any `m : ℕ`, and any `A ∈ M_{m+2}(R)` whose two-row minor matrix
`M₀₁ A` has a right-inverse `M_inv` (`M₀₁ A * M_inv = 1`), the dual pairing of the first two
cofactor rows equals `per(A)` identically:
`∑ i, ∑ j, C(A)_{0, i} * (M_inv)ᵀ_{i, j} * C(A)_{1, j} = A.permanent`. -/
theorem two_row_dual_pairing_eq_permanent {m : ℕ} {R : Type*} [CommRing R]
    (A M_inv : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (hinv : twoRowMinorMat A * M_inv = 1) :
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      rectCofactor A 0 i * M_inv j i * rectCofactor A 1 j = A.permanent := by
  have h2 : ∀ j, rectCofactor A 1 j = ∑ l, twoRowMinorMat A l j * A 0 l := two_row_cofactor1_eq A
  calc ∑ i, ∑ j, rectCofactor A 0 i * M_inv j i * rectCofactor A 1 j
      = ∑ i, ∑ j, rectCofactor A 0 i * M_inv j i * (∑ l, twoRowMinorMat A l j * A 0 l) := by
          simp_rw [h2]
    _ = ∑ i, ∑ l, rectCofactor A 0 i * A 0 l * (∑ j, twoRowMinorMat A l j * M_inv j i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ l, rectCofactor A 0 i * A 0 l * (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R) l i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          have hli : (twoRowMinorMat A * M_inv) l i = (1 : Matrix _ _ R) l i :=
            congr_fun (congr_fun hinv l) i
          simpa [Matrix.mul_apply] using congr_arg (fun z => rectCofactor A 0 i * A 0 l * z) hli
    _ = ∑ i, A 0 i * rectCofactor A 0 i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.one_apply, mul_comm]
    _ = A.permanent := (permanent_expand_row0 A).symm

end TwoRowDualPairing

/-! ## Part 4: Exact Eigenvalues & Invertibility of the `Q₄(J_n, X)` Operator `T_op` -/

section QuarticOperatorT

variable {K : Type*} [Field K]

/-- The symmetric operator `T(Y) = 6 Y - 3 (Y 1) 1ᵀ - 3 1 (1ᵀ Y)` appearing in the exact
Gram–Hadamard decomposition of `Q₄(J_n, X)` on `V_ds(J_n)`. -/
def T_op {n : ℕ} (Y : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => 6 * Y i j - 3 * (∑ k : Fin n, Y i k) - 3 * (∑ k : Fin n, Y k j)

/-- On `V_ds(J_n)` (zero row sums and zero column sums), `T_op` acts as scalar multiplication by `6`. -/
theorem T_op_on_Vds {n : ℕ} (Y : Matrix (Fin n) (Fin n) K)
    (hrow : ∀ i, ∑ k : Fin n, Y i k = 0) (hcol : ∀ j, ∑ k : Fin n, Y k j = 0) :
    T_op Y = (6 : K) • Y := by
  ext i j
  simp [T_op, hrow i, hcol j]

/-- **Theorem (Invertibility of `T_op` for all `n ≥ 3` in characteristic `0`)**:
If `CharZero K` and `n ≥ 3`, then `T_op Y = 0` implies `Y = 0`. -/
theorem T_op_eq_zero_imp {n : ℕ} [CharZero K] (hn : 3 ≤ n)
    (Y : Matrix (Fin n) (Fin n) K) (hT : T_op Y = 0) : Y = 0 := by
  have hentry : ∀ i j, 6 * Y i j - 3 * (∑ k, Y i k) - 3 * (∑ k, Y k j) = 0 := fun i j => by
    have := congr_fun (congr_fun hT i) j
    simpa [T_op] using this
  -- Step 1: Total sum `S = ∑ i, ∑ j, Y i j` satisfies `(6 - 6n) S = 0`, hence `S = 0`.
  have hS : (∑ i : Fin n, ∑ j : Fin n, Y i j) = 0 := by
    have hsum : ∑ i : Fin n, ∑ j : Fin n,
        (6 * Y i j - 3 * (∑ k, Y i k) - 3 * (∑ k, Y k j)) = 0 := by
      simp [hentry]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hswap : ∑ i : Fin n, ∑ k : Fin n, Y k i = ∑ i : Fin n, ∑ j : Fin n, Y i j :=
      Finset.sum_comm
    rw [hswap] at hsum
    have hfac : ((6 : K) - 6 * (n : K)) * (∑ i : Fin n, ∑ j : Fin n, Y i j) = 0 := by
      linear_combination hsum
    have hne : (6 : K) - 6 * (n : K) ≠ 0 := by
      intro hc
      have h1 : (n : K) = (1 : ℕ) := by push_cast; linear_combination -hc / 6
      have hnat : n = 1 := Nat.cast_injective h1
      omega
    exact (mul_eq_zero.mp hfac).resolve_left hne
  -- Step 2: Each row sum `R_i = ∑ j, Y i j` satisfies `(6 - 3n) R_i = 0`, hence `R_i = 0`.
  have hrow : ∀ i : Fin n, ∑ j : Fin n, Y i j = 0 := by
    intro i
    have hsum : ∑ j : Fin n, (6 * Y i j - 3 * (∑ k, Y i k) - 3 * (∑ k, Y k j)) = 0 := by
      simp [hentry i]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcolsum : ∑ j : Fin n, ∑ k : Fin n, Y k j = 0 := by
      rw [Finset.sum_comm]; exact hS
    rw [hcolsum, mul_zero, sub_zero] at hsum
    have hfac : ((6 : K) - 3 * (n : K)) * (∑ j : Fin n, Y i j) = 0 := by
      linear_combination hsum
    have hne : (6 : K) - 3 * (n : K) ≠ 0 := by
      intro hc
      have h2 : (n : K) = (2 : ℕ) := by push_cast; linear_combination -hc / 3
      have hnat : n = 2 := Nat.cast_injective h2
      omega
    exact (mul_eq_zero.mp hfac).resolve_left hne
  -- Step 3: Each col sum `C_j = ∑ i, Y i j` satisfies `(6 - 3n) C_j = 0`, hence `C_j = 0`.
  have hcol : ∀ j : Fin n, ∑ i : Fin n, Y i j = 0 := by
    intro j
    have hsum : ∑ i : Fin n, (6 * Y i j - 3 * (∑ k, Y i k) - 3 * (∑ k, Y k j)) = 0 := by
      simp [fun i => hentry i j]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [hS, mul_zero, sub_zero] at hsum
    have hfac : ((6 : K) - 3 * (n : K)) * (∑ i : Fin n, Y i j) = 0 := by
      linear_combination hsum
    have hne : (6 : K) - 3 * (n : K) ≠ 0 := by
      intro hc
      have h2 : (n : K) = (2 : ℕ) := by push_cast; linear_combination -hc / 3
      have hnat : n = 2 := Nat.cast_injective h2
      omega
    exact (mul_eq_zero.mp hfac).resolve_left hne
  -- Step 4: Now `6 * Y i j = 0` for all `i, j`, hence `Y = 0`.
  ext i j
  have h0 := hentry i j
  rw [hrow i, hcol j] at h0
  have h6 : (6 : K) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp (by linear_combination h0 : (6 : K) * Y i j = 0)).resolve_left h6

end QuarticOperatorT

/-! ## Part 5: Single-Zero Degree-Drop Lemma at `n = 4` -/

section SingleZeroN4

/-- **Theorem (Single-Zero Degree-Drop at `n = 4`)**:
Over any commutative ring `R`, if `A ∈ M₄(R)` satisfies `A 3 3 = 0` and `X ∈ M₄(R)` vanishes on
row `3` and column `3`, then every permutation term in `per₄(A + t X)` has `t`-degree at most `2`;
in particular, the coefficients of `t³` and `t⁴` in `per₄(A + t X)` vanish identically. -/
theorem n4_single_zero_Q3_Q4_vanish {R : Type*} [CommRing R]
    (A X : Matrix (Fin 4) (Fin 4) R)
    (hA33 : A 3 3 = 0)
    (hXrow : ∀ j : Fin 4, X 3 j = 0)
    (hXcol : ∀ i : Fin 4, X i 3 = 0) :
    ((A.map (Polynomial.C (R := R)) +
      (Polynomial.X : Polynomial R) • X.map (Polynomial.C (R := R))).permanent).natDegree ≤ 2 := by
  let M : Matrix (Fin 4) (Fin 4) (Polynomial R) :=
    A.map (Polynomial.C (R := R)) + (Polynomial.X : Polynomial R) • X.map (Polynomial.C (R := R))
  change (∑ σ : Equiv.Perm (Fin 4), ∏ i : Fin 4, M (σ i) i).natDegree ≤ 2
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le 2, fun σ _ => ?_⟩
  by_cases hfix : σ 3 = 3
  · have hzero : M (σ 3) 3 = 0 := by
      simp [M, hfix, hA33, hXrow 3]
    have hprod : ∏ i : Fin 4, M (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (3 : Fin 4)) hzero
    simp [hprod]
  · let c : Fin 4 := σ.symm 3
    have hc3 : c ≠ 3 := fun h => hfix (by have h1 : σ c = 3 := Equiv.apply_symm_apply σ 3; rwa [h] at h1)
    have hdeg_entry : ∀ i : Fin 4, (M (σ i) i).natDegree ≤ (if i = 3 ∨ i = c then 0 else 1) := by
      intro i
      by_cases hi3 : i = 3
      · subst hi3
        have : M (σ 3) 3 = Polynomial.C (A (σ 3) 3) := by simp [M, hXcol]
        simp [this]
      · by_cases hic : i = c
        · subst hic
          have hσc : σ c = 3 := Equiv.apply_symm_apply σ 3
          have : M (σ c) c = Polynomial.C (A 3 c) := by simp [M, hσc, hXrow]
          simp [this]
        · simp only [hi3, hic, or_self, ↓reduceIte]
          have h1 : (Polynomial.C (A (σ i) i)).natDegree ≤ 1 := by simp
          have h2 : ((Polynomial.X : Polynomial R) * Polynomial.C (X (σ i) i)).natDegree ≤ 1 :=
            (Polynomial.natDegree_mul_le).trans (by simpa using Polynomial.natDegree_X_le (R := R))
          exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
    calc (∏ i : Fin 4, M (σ i) i).natDegree
        ≤ ∑ i : Fin 4, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ i : Fin 4, (if i = 3 ∨ i = c then 0 else 1) :=
          Finset.sum_le_sum fun i _ => hdeg_entry i
      _ = 2 := by
          generalize c = c' at hc3 ⊢
          fin_cases c' <;> simp_all [Fin.sum_univ_four]

end SingleZeroN4

/-! ## Section 6: Block-Scalable 4-Cycle Orthogonality & Kronecker Quartic Decoupling (L2) -/

section BlockDecouplingL2

variable {K : Type*} [Field K]

/-- Quartic $J_n$ invariant `4 * R_4(X)` on `V_ds(J_n) ∩ {Q_2 = 0}`:
    `6 ∑ X_{ij}^4 - 3 ∑_i (XX^T)_{ii}^2 - 3 ∑_j (X^TX)_{jj}^2 + tr((XX^T)^2)`. -/
def quarticR4 {n : ℕ} (X : Matrix (Fin n) (Fin n) K) : K :=
  6 * (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 4)
  - 3 * (∑ i : Fin n, (∑ j : Fin n, (X i j) ^ 2) ^ 2)
  - 3 * (∑ j : Fin n, (∑ i : Fin n, (X i j) ^ 2) ^ 2)
  + ∑ i : Fin n, ∑ k : Fin n, (∑ j : Fin n, X i j * X k j) ^ 2

/-- 4-variable alternating finite difference over `{0, 1}^4`. -/
private def alt4 (f : K → K → K → K → K) : K :=
  f 1 1 1 1 - f 1 1 1 0 - f 1 1 0 1 - f 1 0 1 1 - f 0 1 1 1
  + f 1 1 0 0 + f 1 0 1 0 + f 1 0 0 1 + f 0 1 1 0 + f 0 1 0 1 + f 0 0 1 1
  - f 1 0 0 0 - f 0 1 0 0 - f 0 0 1 0 - f 0 0 0 1 + f 0 0 0 0

private lemma alt4_sum {α : Type*} (s : Finset α) (f : α → K → K → K → K → K) :
    alt4 (fun x y z w => ∑ a ∈ s, f a x y z w) = ∑ a ∈ s, alt4 (f a) := by
  simp only [alt4, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma alt4_const_mul (c : K) (f : K → K → K → K → K) :
    alt4 (fun x y z w => c * f x y z w) = c * alt4 f := by
  unfold alt4; ring

private lemma alt4_add (f g : K → K → K → K → K) :
    alt4 (fun x y z w => f x y z w + g x y z w) = alt4 f + alt4 g := by
  unfold alt4; ring

private lemma alt4_sub (f g : K → K → K → K → K) :
    alt4 (fun x y z w => f x y z w - g x y z w) = alt4 f - alt4 g := by
  unfold alt4; ring

/-- **Theorem (L2 Step 1 — Block-Scalable 4-Cycle Orthogonality)**:
    If `A, B, C, D ∈ M_n(K)` are supported on four disjoint grid blocks
    `R₁ × C₁, R₂ × C₁, R₁ × C₂, R₂ × C₂` (`R₁ ∩ R₂ = ∅`, `C₁ ∩ C₂ = ∅`) and
    `quarticR4 (x•A + y•B + z•C + w•D) = 0` for all `x, y, z, w ∈ {0, 1}`, then
    `4 * ∑ i ∈ R₁, ∑ k ∈ R₂, (A * Bᵀ) i k * (C * Dᵀ) i k = 0`. -/
theorem block_scalable_4cycle_orth [CharZero K] {n : ℕ}
    {R₁ R₂ C₁ C₂ : Finset (Fin n)} (hR : Disjoint R₁ R₂) (hC : Disjoint C₁ C₂)
    (A B C D : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, i ∉ R₁ ∨ j ∉ C₁ → A i j = 0)
    (hB : ∀ i j, i ∉ R₂ ∨ j ∉ C₁ → B i j = 0)
    (hC_supp : ∀ i j, i ∉ R₁ ∨ j ∉ C₂ → C i j = 0)
    (hD : ∀ i j, i ∉ R₂ ∨ j ∉ C₂ → D i j = 0)
    (hQ4 : ∀ x y z w : K, quarticR4 (x • A + y • B + z • C + w • D) = 0) :
    ∑ i ∈ R₁, ∑ k ∈ R₂, (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j) = 0 := by
  have halt0 : alt4 (fun x y z w : K => quarticR4 (x • A + y • B + z • C + w • D)) = (0 : K) := by
    unfold alt4; simp only [hQ4]; ring
  let X : K → K → K → K → Matrix (Fin n) (Fin n) K :=
    fun x y z w => x • A + y • B + z • C + w • D
  -- Term 1: disjoint supports imply `(X i j)^4` is a sum of single-variable 4th powers, so `alt4 = 0`.
  have hT1 : alt4 (fun x y z w => ∑ i : Fin n, ∑ j : Fin n, (X x y z w i j) ^ 4) = 0 := by
    rw [alt4_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [alt4_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hi1 : i ∈ R₁ <;> by_cases hj1 : j ∈ C₁
    · have hi2 : i ∉ R₂ := Finset.disjoint_left.mp hR hi1
      have hj2 : j ∉ C₂ := Finset.disjoint_left.mp hC hj1
      have hval : ∀ x y z w : K, X x y z w i j = x * A i j := fun x y z w => by
        simp [X, hB i j (Or.inl hi2), hC_supp i j (Or.inr hj2), hD i j (Or.inl hi2)]
      simp only [hval, alt4]; ring
    · have hval : ∀ x y z w : K, X x y z w i j = z * C i j := fun x y z w => by
        have hi2 : i ∉ R₂ := Finset.disjoint_left.mp hR hi1
        simp [X, hA i j (Or.inr hj1), hB i j (Or.inr hj1), hD i j (Or.inl hi2)]
      simp only [hval, alt4]; ring
    · have hval : ∀ x y z w : K, X x y z w i j = y * B i j := fun x y z w => by
        have hj2 : j ∉ C₂ := Finset.disjoint_left.mp hC hj1
        simp [X, hA i j (Or.inl hi1), hC_supp i j (Or.inl hi1), hD i j (Or.inr hj2)]
      simp only [hval, alt4]; ring
    · have hval : ∀ x y z w : K, X x y z w i j = w * D i j := fun x y z w => by
        simp [X, hA i j (Or.inl hi1), hB i j (Or.inr hj1), hC_supp i j (Or.inl hi1)]
      simp only [hval, alt4]; ring
  -- Term 2: each row `i` depends on at most 2 variables (`{x,z}` if `i ∈ R₁`, `{y,w}` otherwise).
  have hT2 : alt4 (fun x y z w => ∑ i : Fin n, (∑ j : Fin n, (X x y z w i j) ^ 2) ^ 2) = 0 := by
    rw [alt4_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi1 : i ∈ R₁
    · have hi2 : i ∉ R₂ := Finset.disjoint_left.mp hR hi1
      have hval : ∀ x y z w : K, ∑ j : Fin n, (X x y z w i j) ^ 2 =
          ∑ j : Fin n, (x * A i j + z * C i j) ^ 2 := fun x y z w =>
        Finset.sum_congr rfl fun j _ => by simp [X, hB i j (Or.inl hi2), hD i j (Or.inl hi2)]
      simp only [hval, alt4]; ring
    · have hval : ∀ x y z w : K, ∑ j : Fin n, (X x y z w i j) ^ 2 =
          ∑ j : Fin n, (y * B i j + w * D i j) ^ 2 := fun x y z w =>
        Finset.sum_congr rfl fun j _ => by simp [X, hA i j (Or.inl hi1), hC_supp i j (Or.inl hi1)]
      simp only [hval, alt4]; ring
  -- Term 3: each column `j` depends on at most 2 variables (`{x,y}` if `j ∈ C₁`, `{z,w}` otherwise).
  have hT3 : alt4 (fun x y z w => ∑ j : Fin n, (∑ i : Fin n, (X x y z w i j) ^ 2) ^ 2) = 0 := by
    rw [alt4_sum]; refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj1 : j ∈ C₁
    · have hj2 : j ∉ C₂ := Finset.disjoint_left.mp hC hj1
      have hval : ∀ x y z w : K, ∑ i : Fin n, (X x y z w i j) ^ 2 =
          ∑ i : Fin n, (x * A i j + y * B i j) ^ 2 := fun x y z w =>
        Finset.sum_congr rfl fun i _ => by simp [X, hC_supp i j (Or.inr hj2), hD i j (Or.inr hj2)]
      simp only [hval, alt4]; ring
    · have hval : ∀ x y z w : K, ∑ i : Fin n, (X x y z w i j) ^ 2 =
          ∑ i : Fin n, (z * C i j + w * D i j) ^ 2 := fun x y z w =>
        Finset.sum_congr rfl fun i _ => by simp [X, hA i j (Or.inr hj1), hB i j (Or.inr hj1)]
      simp only [hval, alt4]; ring
  -- Term 4: `alt4` extracts `2 * (ABᵀ)_{ik} * (CDᵀ)_{ik}` on `(R₁ × R₂) ∪ (R₂ × R₁)` and `0` elsewhere.
  have hT4_pair : ∀ i k : Fin n,
      alt4 (fun x y z w => (∑ j : Fin n, X x y z w i j * X x y z w k j) ^ 2) =
      if i ∈ R₁ ∧ k ∈ R₂ then
        2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j)
      else if i ∈ R₂ ∧ k ∈ R₁ then
        2 * (∑ j : Fin n, A k j * B i j) * (∑ j : Fin n, C k j * D i j)
      else 0 := by
    intro i k
    by_cases h12 : i ∈ R₁ ∧ k ∈ R₂
    · simp only [h12, and_self, ↓reduceIte]
      have hi2 : i ∉ R₂ := Finset.disjoint_left.mp hR h12.1
      have hk1 : k ∉ R₁ := Finset.disjoint_right.mp hR h12.2
      have hval : ∀ x y z w : K, ∑ j : Fin n, X x y z w i j * X x y z w k j =
          x * y * (∑ j : Fin n, A i j * B k j) + z * w * (∑ j : Fin n, C i j * D k j) := fun x y z w => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hAC : A i j * D k j = 0 := by
          by_cases hj1 : j ∈ C₁
          · rw [hD k j (Or.inr (Finset.disjoint_left.mp hC hj1)), mul_zero]
          · rw [hA i j (Or.inr hj1), zero_mul]
        have hCB : C i j * B k j = 0 := by
          by_cases hj1 : j ∈ C₁
          · rw [hC_supp i j (Or.inr (Finset.disjoint_left.mp hC hj1)), zero_mul]
          · rw [hB k j (Or.inr hj1), mul_zero]
        simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          hB i j (Or.inl hi2), hD i j (Or.inl hi2), hA k j (Or.inl hk1), hC_supp k j (Or.inl hk1)]
        linear_combination x * w * hAC + z * y * hCB
      simp only [hval, alt4]; ring
    · simp only [h12, ↓reduceIte]
      by_cases h21 : i ∈ R₂ ∧ k ∈ R₁
      · simp only [h21, and_self, ↓reduceIte]
        have hi1 : i ∉ R₁ := Finset.disjoint_right.mp hR h21.1
        have hk2 : k ∉ R₂ := Finset.disjoint_left.mp hR h21.2
        have hval : ∀ x y z w : K, ∑ j : Fin n, X x y z w i j * X x y z w k j =
            x * y * (∑ j : Fin n, A k j * B i j) + z * w * (∑ j : Fin n, C k j * D i j) := fun x y z w => by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hAD : A k j * D i j = 0 := by
            by_cases hj1 : j ∈ C₁
            · rw [hD i j (Or.inr (Finset.disjoint_left.mp hC hj1)), mul_zero]
            · rw [hA k j (Or.inr hj1), zero_mul]
          have hCB : C k j * B i j = 0 := by
            by_cases hj1 : j ∈ C₁
            · rw [hC_supp k j (Or.inr (Finset.disjoint_left.mp hC hj1)), zero_mul]
            · rw [hB i j (Or.inr hj1), mul_zero]
          simp only [X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            hA i j (Or.inl hi1), hC_supp i j (Or.inl hi1), hB k j (Or.inl hk2), hD k j (Or.inl hk2)]
          linear_combination x * w * hAD + z * y * hCB
        simp only [hval, alt4]; ring
      · simp only [h21, ↓reduceIte]
        -- Either `i ∉ R₁ ∧ k ∉ R₁` (independent of `x,z`), or `i ∉ R₂ ∧ k ∉ R₂` (independent of `y,w`),
        -- or one of `i, k` lies outside `R₁ ∪ R₂` (identically `0`).
        by_cases hi1 : i ∈ R₁
        · have hk2 : k ∉ R₂ := fun hk2 => h12 ⟨hi1, hk2⟩
          have hi2 : i ∉ R₂ := Finset.disjoint_left.mp hR hi1
          have hval : ∀ x y z w : K, ∑ j : Fin n, X x y z w i j * X x y z w k j =
              ∑ j : Fin n, (x * A i j + z * C i j) * (x * A k j + z * C k j) := fun x y z w =>
            Finset.sum_congr rfl fun j _ => by
              simp [X, hB i j (Or.inl hi2), hD i j (Or.inl hi2), hB k j (Or.inl hk2), hD k j (Or.inl hk2)]
          simp only [hval, alt4]; ring
        · by_cases hi2 : i ∈ R₂
          · have hk1 : k ∉ R₁ := fun hk1 => h21 ⟨hi2, hk1⟩
            have hval : ∀ x y z w : K, ∑ j : Fin n, X x y z w i j * X x y z w k j =
                ∑ j : Fin n, (y * B i j + w * D i j) * (y * B k j + w * D k j) := fun x y z w =>
              Finset.sum_congr rfl fun j _ => by
                simp [X, hA i j (Or.inl hi1), hC_supp i j (Or.inl hi1), hA k j (Or.inl hk1), hC_supp k j (Or.inl hk1)]
            simp only [hval, alt4]; ring
          · have hval : ∀ x y z w : K, ∑ j : Fin n, X x y z w i j * X x y z w k j = 0 := fun x y z w =>
              Finset.sum_eq_zero fun j _ => by
                simp [X, hA i j (Or.inl hi1), hB i j (Or.inl hi2), hC_supp i j (Or.inl hi1), hD i j (Or.inl hi2)]
            simp only [hval, alt4]; ring
  -- Combine `alt4 (quarticR4 ∘ X) = 0` with `hT1, hT2, hT3, hT4_pair`.
  have hexp : alt4 (fun x y z w => quarticR4 (X x y z w)) =
      ∑ i : Fin n, ∑ k : Fin n,
        alt4 (fun x y z w => (∑ j : Fin n, X x y z w i j * X x y z w k j) ^ 2) := by
    unfold quarticR4
    rw [alt4_add, alt4_sub, alt4_sub, alt4_const_mul, alt4_const_mul, alt4_const_mul,
      hT1, hT2, hT3]
    simp only [mul_zero, sub_zero, zero_add]
    rw [alt4_sum]; refine Finset.sum_congr rfl fun i _ => alt4_sum _ _
  rw [hexp] at halt0
  simp_rw [hT4_pair] at halt0
  -- Evaluate the double sum over `(R₁ × R₂) ∪ (R₂ × R₁)` = `4 * S`.
  let S : K := ∑ i ∈ R₁, ∑ k ∈ R₂, (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j)
  have hsum_eq : (∑ i : Fin n, ∑ k : Fin n,
      if i ∈ R₁ ∧ k ∈ R₂ then 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j)
      else if i ∈ R₂ ∧ k ∈ R₁ then 2 * (∑ j : Fin n, A k j * B i j) * (∑ j : Fin n, C k j * D i j)
      else 0) = 4 * S := by
    have hsplit : ∀ i k : Fin n,
        (if i ∈ R₁ ∧ k ∈ R₂ then 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j)
         else if i ∈ R₂ ∧ k ∈ R₁ then 2 * (∑ j : Fin n, A k j * B i j) * (∑ j : Fin n, C k j * D i j)
         else 0) =
        (if i ∈ R₁ ∧ k ∈ R₂ then 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j) else 0) +
        (if i ∈ R₂ ∧ k ∈ R₁ then 2 * (∑ j : Fin n, A k j * B i j) * (∑ j : Fin n, C k j * D i j) else 0) := by
      intro i k
      by_cases h12 : i ∈ R₁ ∧ k ∈ R₂
      · have hnot : ¬ (i ∈ R₂ ∧ k ∈ R₁) := fun h => Finset.disjoint_left.mp hR h12.1 h.1
        simp [h12, hnot]
      · simp [h12]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpart1 : (∑ i : Fin n, ∑ k : Fin n,
        if i ∈ R₁ ∧ k ∈ R₂ then 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j) else 0) = 2 * S := by
      trans ∑ i ∈ R₁, ∑ k ∈ R₂, 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j)
      · rw [show (∑ i : Fin n, ∑ k : Fin n,
            if i ∈ R₁ ∧ k ∈ R₂ then 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j) else 0) =
            ∑ i : Fin n, if i ∈ R₁ then ∑ k : Fin n,
              if k ∈ R₂ then 2 * (∑ j : Fin n, A i j * B k j) * (∑ j : Fin n, C i j * D k j) else 0 else 0 from
          Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ R₁ <;> simp [hi]]
        rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ R₁) = R₁ by ext; simp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ R₂) = R₂ by ext; simp]
      · dsimp only [S]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    have hpart2 : (∑ i : Fin n, ∑ k : Fin n,
        if i ∈ R₂ ∧ k ∈ R₁ then 2 * (∑ j : Fin n, A k j * B i j) * (∑ j : Fin n, C k j * D i j) else 0) = 2 * S := by
      rw [Finset.sum_comm]
      simpa [and_comm] using hpart1
    rw [hpart1, hpart2]; ring
  rw [hsum_eq] at halt0
  exact (mul_eq_zero.mp halt0).resolve_left (by norm_num)

/-- **Theorem (L2 Step 2 — Sparsity of Pairwise Orthogonal Non-Isotropic Matrices)**:
    Any indexed family `G : ι → Matrix (Fin r₁) (Fin r₂) K` of pairwise Frobenius-orthogonal
    non-isotropic matrices has cardinality at most `r₁ * r₂`. -/
theorem pairwise_orth_nonisotropic_card_le {r₁ r₂ : ℕ} {ι : Type*} [Fintype ι]
    (G : ι → Matrix (Fin r₁) (Fin r₂) K)
    (horth : ∀ a b : ι, a ≠ b → ∑ i : Fin r₁, ∑ k : Fin r₂, G a i k * G b i k = 0)
    (hni : ∀ a : ι, ∑ i : Fin r₁, ∑ k : Fin r₂, G a i k * G a i k ≠ 0) :
    Fintype.card ι ≤ r₁ * r₂ := by
  have hli : LinearIndependent K G := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a₀
    have hpair : ∑ i : Fin r₁, ∑ k : Fin r₂, (∑ a : ι, c a • G a) i k * G a₀ i k = 0 := by
      rw [hc]; simp
    have hexp : ∑ i : Fin r₁, ∑ k : Fin r₂, (∑ a : ι, c a • G a) i k * G a₀ i k =
        ∑ a : ι, c a * (∑ i : Fin r₁, ∑ k : Fin r₂, G a i k * G a₀ i k) := by
      trans ∑ i : Fin r₁, ∑ a : ι, ∑ k : Fin r₂, c a * (G a i k * G a₀ i k)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.mul_sum]
    rw [hexp, Finset.sum_eq_single a₀
      (fun a _ ha => by rw [horth a a₀ ha, mul_zero])
      (fun h => absurd (Finset.mem_univ a₀) h)] at hpair
    exact (mul_eq_zero.mp hpair).resolve_right (hni a₀)
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_matrix, Fintype.card_fin] using hle

/-- **Theorem (L2 Step 3 — Kronecker Quartic Gram-Trace Decoupling)**:
    On any Kronecker family `M_M(K) ⊗ A₀` (`M ≥ 2`, `CharZero K`), vanishing of `4 * R_4(C ⊗ A₀)`
    for all `C ∈ M_M(K)` forces all four quartic invariants of `A₀`—in particular
    `I₅ = tr((A₀ A₀ᵀ)^2)`—to vanish identically. -/
theorem kronecker_quartic_decoupling [CharZero K] (I₁ I₂ I₃ I₅ : K)
    (h1 : 6 * I₁ - 3 * I₂ - 3 * I₃ + I₅ = 0)
    (h2 : 12 * I₁ - 12 * I₂ - 6 * I₃ + 4 * I₅ = 0)
    (h3 : 12 * I₁ - 6 * I₂ - 12 * I₃ + 4 * I₅ = 0)
    (h4 : 24 * I₁ - 24 * I₂ - 24 * I₃ + 16 * I₅ = 0) :
    I₁ = 0 ∧ I₂ = 0 ∧ I₃ = 0 ∧ I₅ = 0 := by
  have hI2 : 3 * I₂ = I₅ := by linear_combination -(h2 - 2 * h1) / 2
  have hI3 : 3 * I₃ = I₅ := by linear_combination -(h3 - 2 * h1) / 2
  have hI5_eq : I₅ = I₂ + I₃ := by linear_combination (h4 - 4 * h1) / 12
  have hI5 : I₅ = 0 := by linear_combination 3 * hI5_eq + hI2 + hI3
  have hI20 : I₂ = 0 := by linear_combination (hI2 + hI5) / 3
  have hI30 : I₃ = 0 := by linear_combination (hI3 + hI5) / 3
  have hI10 : I₁ = 0 := by linear_combination (h1 + 3 * hI20 + 3 * hI30 - hI5) / 6
  exact ⟨hI10, hI20, hI30, hI5⟩

end BlockDecouplingL2

end PermSlices.StructuralObstructions
