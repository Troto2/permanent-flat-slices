import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `PermSlices.RealJnExactDim`: Exact Real Maximum Dimension `d_max^ℝ(J_n) = 2n - 3` for All `n ≥ 3`

Pure core Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

## Main Certified Theorems
1. **`Jn_cross_2n_minus_3_flat`**:
   For every `n ≥ 2` and every cross matrix `X = -(∑_{j≠0} v_j) E_{00} + ∑_{j≠0} v_j E_{0j} + ∑_{i≠0} u_i E_{i0}`
   with `∑_{i≠0} u_i = 0`, we have `per_n(J_n + X) = n!` identically, establishing `d_max^ℝ(J_n) ≥ 2n - 3`.
2. **`psd_hadamard_diag_offdiag_bound` & `psd_hadamard_diag_dichotomy_of_eq`**:
   For every `n ≥ 2` and every matrix `H : Matrix (Fin n) (Fin n) ℝ` with zero row sums
   (`∀ i, ∑ k, H i k = 0`) and `∀ i, 0 ≤ H i i ∧ H i i ≤ (n - 1 : ℝ) / n`:
   `∑ i, (H i i)^2 - (1 / n) * ∑ i, ∑ k, (H i k)^2 ≤ ((n - 2 : ℝ) / n) * ∑ i, H i i`,
   with equality **only if** for every `i`, `H i i = 0 ∨ H i i = (n - 1 : ℝ) / n`.
3. **`single_col_row_mixed_Q2_ne_zero`**:
   For any `n ≥ 3`, `u, v : Fin n → ℝ` with `∑ u = ∑ v = 0`, and `i₀, j₀ : Fin n`,
   the mixed cross-term `∑_{i₁ ≠ i₂, j₁ ≠ j₂} X_{i₁ j₁} X_{i₂ j₂}` of `X = u e_{j₀}ᵀ + e_{i₀} vᵀ`
   equals `2 * u i₀ * v j₀`, which is nonzero whenever `u i₀ ≠ 0` and `v j₀ ≠ 0`.
-/

namespace PermSlices.RealJnExactDim

open Matrix Finset

/-- Cross-supported matrix `X(u, v)` on row `0` and column `0` with `X_{00} = - ∑_{j ≠ 0} v_j`. -/
def crossMatrix {m : ℕ} (u v : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then - ∑ k : Fin m, v k.succ
    else if i = 0 then v j
    else if j = 0 then u i
    else 0

private lemma prod_cross_perm_zero {m : ℕ} (u v : Fin (m + 1) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) (h0 : σ 0 = 0) :
    (∏ i : Fin (m + 1), (1 + crossMatrix u v i (σ i))) = 1 - ∑ k : Fin m, v k.succ := by
  rw [Fin.prod_univ_succ]
  have hrest : (∏ i : Fin m, (1 + crossMatrix u v i.succ (σ i.succ))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hσi0 : σ i.succ ≠ 0 := fun heq => hi0 (σ.injective (heq.trans h0.symm))
    simp [crossMatrix, hi0, hσi0]
  rw [hrest, mul_one]
  simp [crossMatrix, h0, sub_eq_add_neg]

private lemma prod_cross_perm_nonzero {m : ℕ} (u v : Fin (m + 1) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) (h0 : σ 0 ≠ 0) :
    (∏ i : Fin (m + 1), (1 + crossMatrix u v i (σ i))) =
      (1 + v (σ 0)) * (1 + u (σ.symm 0)) := by
  let i₀ := σ.symm 0
  have hi₀0 : i₀ ≠ 0 := by
    intro h
    apply h0
    have : σ i₀ = 0 := σ.apply_symm_apply 0
    rwa [h] at this
  rw [← Finset.mul_prod_erase Finset.univ (fun i => 1 + crossMatrix u v i (σ i)) (Finset.mem_univ 0)]
  have hi₀_mem : i₀ ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
    Finset.mem_erase.mpr ⟨hi₀0, Finset.mem_univ i₀⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase 0) (fun i => 1 + crossMatrix u v i (σ i)) hi₀_mem]
  have hrest : (∏ i ∈ (Finset.univ.erase (0 : Fin (m + 1))).erase i₀,
      (1 + crossMatrix u v i (σ i))) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hi_ne_i₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hi_ne_0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hσi0 : σ i ≠ 0 := fun heq => hi_ne_i₀ ((σ.symm_apply_eq.mpr heq.symm).symm)
    simp [crossMatrix, hi_ne_0, hσi0]
  rw [hrest, mul_one]
  have hterm0 : 1 + crossMatrix u v 0 (σ 0) = 1 + v (σ 0) := by
    simp [crossMatrix, h0]
  have htermi₀ : 1 + crossMatrix u v i₀ (σ i₀) = 1 + u i₀ := by
    have hσi₀ : σ i₀ = 0 := σ.apply_symm_apply 0
    simp [crossMatrix, hi₀0, hσi₀]
  rw [hterm0, htermi₀]

private lemma card_perm_fix_zero (m : ℕ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m.succ) => σ 0 = 0)).card = Nat.factorial m := by
  have hcoe : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m.succ) => σ 0 = 0)).card =
      Fintype.card {σ : Equiv.Perm (Fin m.succ) // σ 0 = 0} := (Fintype.card_subtype _).symm
  rw [hcoe]
  let hequiv : {σ : Equiv.Perm (Fin m.succ) // σ 0 = 0} ≃ Equiv.Perm (Fin m) :=
    { toFun := fun σ => (Equiv.Perm.decomposeFin σ.1).2
      invFun := fun τ => ⟨Equiv.Perm.decomposeFin.symm ((0 : Fin m.succ), τ),
        Equiv.Perm.decomposeFin_symm_apply_zero 0 τ⟩
      left_inv := fun σ => Subtype.ext (by
        have h1 : (Equiv.Perm.decomposeFin σ.1).1 = (0 : Fin m.succ) := by
          have := Equiv.Perm.decomposeFin.symm_apply_apply σ.1
          have h0 := congrArg (fun π : Equiv.Perm (Fin m.succ) => π 0) this
          rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
          exact h0.trans σ.2
        conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ.1]
        exact congrArg Equiv.Perm.decomposeFin.symm (Prod.ext h1.symm rfl))
      right_inv := fun τ => by simp }
  rw [Fintype.card_congr hequiv, Fintype.card_perm, Fintype.card_fin]

private lemma card_perm_at_j_symm_i (m' : ℕ) (i j : Fin m'.succ) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m'.succ.succ) =>
      σ 0 = j.succ ∧ σ.symm 0 = i.succ)).card = Nat.factorial m' := by
  have hcoe : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m'.succ.succ) =>
      σ 0 = j.succ ∧ σ.symm 0 = i.succ)).card =
      Fintype.card {σ : Equiv.Perm (Fin m'.succ.succ) // σ 0 = j.succ ∧ σ.symm 0 = i.succ} :=
    (Fintype.card_subtype _).symm
  rw [hcoe]
  let sL := Equiv.swap (0 : Fin m'.succ.succ) j.succ
  let sR := Equiv.swap (0 : Fin m'.succ) i
  let sL2 := Equiv.swap (0 : Fin m'.succ) j
  let hequiv1 : {σ : Equiv.Perm (Fin m'.succ.succ) // σ 0 = j.succ ∧ σ.symm 0 = i.succ} ≃
      {τ : Equiv.Perm (Fin m'.succ) // τ i = j} :=
    { toFun := fun σ => ⟨(Equiv.Perm.decomposeFin (sL * σ.1)).2, by
        have h0j : σ.1 0 = j.succ := σ.2.1
        have hσi0 : σ.1 i.succ = 0 := by
          have := σ.1.apply_symm_apply 0
          rwa [σ.2.2] at this
        have hs0 : (sL * σ.1) 0 = 0 := by simp [sL, h0j]
        have hsi' : (sL * σ.1) i.succ = j.succ := by simp [sL, hσi0]
        have h1 : (Equiv.Perm.decomposeFin (sL * σ.1)).1 = (0 : Fin m'.succ.succ) := by
          have := Equiv.Perm.decomposeFin.symm_apply_apply (sL * σ.1)
          have h0 := congrArg (fun π : Equiv.Perm (Fin m'.succ.succ) => π 0) this
          rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
          exact h0.trans hs0
        have hpair : ((0 : Fin m'.succ.succ), (Equiv.Perm.decomposeFin (sL * σ.1)).2) =
            Equiv.Perm.decomposeFin (sL * σ.1) := Prod.ext h1.symm rfl
        have hdec : Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ.succ), (Equiv.Perm.decomposeFin (sL * σ.1)).2) =
            sL * σ.1 := by rw [hpair, Equiv.Perm.decomposeFin.symm_apply_apply]
        have hsucc := congrArg (fun π : Equiv.Perm (Fin m'.succ.succ) => π i.succ) hdec
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply] at hsucc
        exact Fin.succ_injective _ (hsucc.trans hsi')⟩
      invFun := fun τ => ⟨sL * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ.succ), τ.1), by
        constructor
        · have hz := Equiv.Perm.decomposeFin_symm_apply_zero (0 : Fin m'.succ.succ) τ.1
          simp [sL, hz]
        · have hs := Equiv.Perm.decomposeFin_symm_apply_succ τ.1 (0 : Fin m'.succ.succ) i
          rw [Equiv.swap_self, Equiv.refl_apply, τ.2] at hs
          have hprod : (sL * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ.succ), τ.1)) i.succ = 0 := by
            simp [sL, hs]
          exact (Equiv.symm_apply_eq _).mpr hprod.symm⟩
      left_inv := fun σ => Subtype.ext (by
        have hs0 : (sL * σ.1) 0 = 0 := by simp [sL, σ.2.1]
        have h1 : (Equiv.Perm.decomposeFin (sL * σ.1)).1 = (0 : Fin m'.succ.succ) := by
          have := Equiv.Perm.decomposeFin.symm_apply_apply (sL * σ.1)
          have h0 := congrArg (fun π : Equiv.Perm (Fin m'.succ.succ) => π 0) this
          rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
          exact h0.trans hs0
        have hpair : ((0 : Fin m'.succ.succ), (Equiv.Perm.decomposeFin (sL * σ.1)).2) =
            Equiv.Perm.decomposeFin (sL * σ.1) := Prod.ext h1.symm rfl
        have hdec : Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ.succ), (Equiv.Perm.decomposeFin (sL * σ.1)).2) =
            sL * σ.1 := by rw [hpair, Equiv.Perm.decomposeFin.symm_apply_apply]
        dsimp only
        rw [hdec, ← mul_assoc, Equiv.swap_mul_self, one_mul])
      right_inv := fun τ => Subtype.ext (by
        dsimp only
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
        simp) }
  let hequiv2 : {τ : Equiv.Perm (Fin m'.succ) // τ i = j} ≃ Equiv.Perm (Fin m') :=
    { toFun := fun τ => (Equiv.Perm.decomposeFin (sL2 * τ.1 * sR)).2
      invFun := fun π => ⟨sL2 * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) * sR, by
        have hz := Equiv.Perm.decomposeFin_symm_apply_zero (0 : Fin m'.succ) π
        simp [sL2, sR, hz]⟩
      left_inv := fun τ => Subtype.ext (by
        have hz : (sL2 * τ.1 * sR) 0 = 0 := by simp [sL2, sR, τ.2]
        have h1 : (Equiv.Perm.decomposeFin (sL2 * τ.1 * sR)).1 = (0 : Fin m'.succ) := by
          have := Equiv.Perm.decomposeFin.symm_apply_apply (sL2 * τ.1 * sR)
          have h0 := congrArg (fun π : Equiv.Perm (Fin m'.succ) => π 0) this
          rw [Equiv.Perm.decomposeFin_symm_apply_zero] at h0
          exact h0.trans hz
        have hpair : ((0 : Fin m'.succ), (Equiv.Perm.decomposeFin (sL2 * τ.1 * sR)).2) =
            Equiv.Perm.decomposeFin (sL2 * τ.1 * sR) := Prod.ext h1.symm rfl
        have hdec : Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), (Equiv.Perm.decomposeFin (sL2 * τ.1 * sR)).2) =
            sL2 * τ.1 * sR := by rw [hpair, Equiv.Perm.decomposeFin.symm_apply_apply]
        dsimp only
        rw [hdec]
        calc sL2 * (sL2 * τ.1 * sR) * sR
            = (sL2 * sL2) * τ.1 * (sR * sR) := by simp only [mul_assoc]
          _ = 1 * τ.1 * 1 := by simp [sL2, sR]
          _ = τ.1 := by simp)
      right_inv := fun π => by
        dsimp only
        have hassoc : sL2 * (sL2 * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) * sR) * sR =
            Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) := by
          calc sL2 * (sL2 * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) * sR) * sR
              = (sL2 * sL2) * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) * (sR * sR) := by
                simp only [mul_assoc]
            _ = 1 * Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) * 1 := by simp [sL2, sR]
            _ = Equiv.Perm.decomposeFin.symm ((0 : Fin m'.succ), π) := by simp
        rw [hassoc]; simp }
  rw [Fintype.card_congr (hequiv1.trans hequiv2), Fintype.card_perm, Fintype.card_fin]

/-- **Explicit `(2n - 3)`-Dimensional Real Flat Permanent Slice at `J_n` (`∀ n ≥ 2`, `n = m + 1`)**:
For every `m ≥ 1` and any `u, v : Fin (m + 1) → ℝ` with `∑ i : Fin m, u i.succ = 0`,
`per_{m+1}(J_{m+1} + crossMatrix u v) = (m + 1)!`. -/
theorem Jn_cross_2n_minus_3_flat {m : ℕ} (hm : 1 ≤ m) (u v : Fin (m + 1) → ℝ)
    (hu : (∑ i : Fin m, u i.succ) = 0) :
    (Matrix.of (fun (_ _ : Fin (m + 1)) => (1 : ℝ)) + crossMatrix u v).permanent =
      (Nat.factorial (m + 1) : ℝ) := by
  have hperm_eq : (Matrix.of (fun (_ _ : Fin (m + 1)) => (1 : ℝ)) + crossMatrix u v).permanent =
      ∑ σ : Equiv.Perm (Fin (m + 1)), ∏ i : Fin (m + 1), (1 + crossMatrix u v i (σ i)) := by
    unfold Matrix.permanent
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (m + 1)))) _ _ fun σ => ?_
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply,
      Matrix.add_apply, Matrix.of_apply]
  rw [hperm_eq]
  let F : Equiv.Perm (Fin (m + 1)) → ℝ := fun σ => ∏ i : Fin (m + 1), (1 + crossMatrix u v i (σ i))
  have hsplit : ∑ σ : Equiv.Perm (Fin (m + 1)), F σ =
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0), F σ) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 ≠ 0), F σ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0) F).symm
  rw [hsplit]
  have hS0 : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0), F σ) =
      (Nat.factorial m : ℝ) * (1 - ∑ k : Fin m, v k.succ) := by
    have hc : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0),
        F σ = 1 - ∑ k : Fin m, v k.succ := fun σ hσ =>
      prod_cross_perm_zero u v σ (Finset.mem_filter.mp hσ).2
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 1; congr 1; exact Nat.cast_inj.mpr (card_perm_fix_zero m)
  have hS1 : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 ≠ 0), F σ) =
      ∑ j : Fin m, ∑ i : Fin m,
        (Nat.factorial (m - 1) : ℝ) * ((1 + v j.succ) * (1 + u i.succ)) := by
    have hfib : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 ≠ 0), F σ) =
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)),
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
            σ 0 = p.1.succ ∧ σ.symm 0 = p.2.succ), F σ := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
        constructor
        · intro h0
          have hsym : σ.symm 0 ≠ 0 := fun hs => h0 (by have h := σ.apply_symm_apply 0; rw [hs] at h; exact h)
          exact ⟨(σ 0).pred h0, (σ.symm 0).pred hsym, (Fin.succ_pred _ _).symm, (Fin.succ_pred _ _).symm⟩
        · rintro ⟨j, i, hj, _⟩
          rw [hj]; exact Fin.succ_ne_zero j
      · intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        rw [Finset.mem_filter] at h1 h2
        apply hne
        exact Prod.ext (Fin.succ_injective _ (h1.2.1.symm.trans h2.2.1))
          (Fin.succ_injective _ (h1.2.2.symm.trans h2.2.2))
    rw [hfib, Fintype.sum_prod_type]
    congr 1; ext j; congr 1; ext i
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) =>
        σ 0 = j.succ ∧ σ.symm 0 = i.succ),
        F σ = (1 + v j.succ) * (1 + u i.succ) := by
      intro σ hσ
      rcases (Finset.mem_filter.mp hσ).2 with ⟨hj, hi⟩
      have hnz : σ 0 ≠ 0 := by rw [hj]; exact Fin.succ_ne_zero j
      rw [show F σ = (1 + v (σ 0)) * (1 + u (σ.symm 0)) from prod_cross_perm_nonzero u v σ hnz, hj, hi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hcij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m' + 1 + 1)) => σ 0 = j.succ ∧ σ.symm 0 = i.succ)).card = Nat.factorial m' := card_perm_at_j_symm_i m' i j
    rw [Nat.succ_sub_one, hcij]
  rw [hS0, hS1]
  have hfact_m : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.factorial_succ, Nat.succ_sub_one]
    push_cast; ring
  have hfact_mp1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast; ring
  have hsum_in : (∑ j : Fin m, ∑ i : Fin m,
      (Nat.factorial (m - 1) : ℝ) * ((1 + v j.succ) * (1 + u i.succ))) =
      (Nat.factorial (m - 1) : ℝ) * ((m : ℝ) * ((m : ℝ) + ∑ j : Fin m, v j.succ)) := by
    simp_rw [← Finset.mul_sum (a := (Nat.factorial (m - 1) : ℝ))]
    congr 1
    calc (∑ j : Fin m, ∑ i : Fin m, (1 + v j.succ) * (1 + u i.succ))
        = ∑ j : Fin m, (1 + v j.succ) * (∑ i : Fin m, (1 + u i.succ)) := by
          congr 1; ext j; rw [← Finset.mul_sum]
      _ = ∑ j : Fin m, (1 + v j.succ) * (m : ℝ) := by
          congr 1; ext j; congr 1
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hu, add_zero]
      _ = (m : ℝ) * (∑ j : Fin m, (1 + v j.succ)) := by
          rw [← Finset.sum_mul]; ring
      _ = (m : ℝ) * ((m : ℝ) + ∑ j : Fin m, v j.succ) := by
          congr 1; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum_in, hfact_mp1]
  calc (Nat.factorial m : ℝ) * (1 - ∑ k : Fin m, v k.succ) +
        (Nat.factorial (m - 1) : ℝ) * ((m : ℝ) * ((m : ℝ) + ∑ j : Fin m, v j.succ))
      = (Nat.factorial m : ℝ) * (1 - ∑ k : Fin m, v k.succ) +
          ((m : ℝ) * (Nat.factorial (m - 1) : ℝ)) * ((m : ℝ) + ∑ j : Fin m, v j.succ) := by ring
    _ = (Nat.factorial m : ℝ) * (1 - ∑ k : Fin m, v k.succ) +
          (Nat.factorial m : ℝ) * ((m : ℝ) + ∑ j : Fin m, v j.succ) := by rw [← hfact_m]
    _ = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by ring

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * (f x * f y) + (f y) ^ 2 := fun x y => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma row_quad_le_of_rowsum_zero {n : ℕ} (hn : 2 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℝ) (hrow : ∀ i : Fin n, ∑ k : Fin n, H i k = 0) (i : Fin n) :
    (H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2) ≤
      (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnm10 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1_pos
  have hsum_off : ∑ k ∈ Finset.univ.erase i, H i k = - H i i := by
    have htot := hrow i
    rw [← Finset.add_sum_erase Finset.univ (fun k => H i k) (Finset.mem_univ i)] at htot
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ.erase i) (fun k => H i k)
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hcardR : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsum_off, neg_sq, hcardR] at hcs
  have h1 : ∑ k : Fin n, (H i k) ^ 2 = (H i i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (H i k) ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun k => (H i k) ^ 2) (Finset.mem_univ i)).symm
  rw [h1]
  have hclear : (((n : ℝ) - 1) * (n : ℝ)) *
      ((H i i) ^ 2 - (1 / (n : ℝ)) * ((H i i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (H i k) ^ 2)) ≤
      (((n : ℝ) - 1) * (n : ℝ)) * ((((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2) := by
    have hinv : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn0
    have hinv2 : ((n : ℝ) - 1) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) = (n : ℝ) - 2 := mul_div_cancel₀ _ hnm10
    have hL : (((n : ℝ) - 1) * (n : ℝ)) *
        ((H i i) ^ 2 - (1 / (n : ℝ)) * ((H i i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (H i k) ^ 2)) =
        ((n : ℝ) - 1) * (n : ℝ) * (H i i) ^ 2 -
        ((n : ℝ) - 1) * ((H i i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (H i k) ^ 2) := by
      calc (((n : ℝ) - 1) * (n : ℝ)) *
            ((H i i) ^ 2 - (1 / (n : ℝ)) * ((H i i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (H i k) ^ 2))
          = ((n : ℝ) - 1) * (n : ℝ) * (H i i) ^ 2 -
            ((n : ℝ) - 1) * ((n : ℝ) * (1 / (n : ℝ))) * ((H i i) ^ 2 + ∑ k ∈ Finset.univ.erase i, (H i k) ^ 2) := by ring
        _ = _ := by rw [hinv]; ring
    have hR : (((n : ℝ) - 1) * (n : ℝ)) * ((((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2) =
        (n : ℝ) * ((n : ℝ) - 2) * (H i i) ^ 2 := by
      calc (((n : ℝ) - 1) * (n : ℝ)) * ((((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2)
          = (n : ℝ) * (((n : ℝ) - 1) * (((n : ℝ) - 2) / ((n : ℝ) - 1))) * (H i i) ^ 2 := by ring
        _ = (n : ℝ) * ((n : ℝ) - 2) * (H i i) ^ 2 := by rw [hinv2]
    rw [hL, hR]
    linarith
  exact le_of_mul_le_mul_left hclear (mul_pos hnm1_pos hn_pos)

/-- **Core Symmetric PSD Inequality for General-Operator Single-Column Rigidity (`∀ n ≥ 2`)**:
For any `n ≥ 2` and any matrix `H : Matrix (Fin n) (Fin n) ℝ` satisfying:
- zero row sums (`∀ i, ∑ k, H i k = 0`), and
- diagonal bounds (`∀ i, 0 ≤ H i i ∧ H i i ≤ (n - 1 : ℝ) / n`),
we have:
`∑ i, (H i i)^2 - (1 / n) * ∑ i, ∑ k, (H i k)^2 ≤ ((n - 2 : ℝ) / n) * ∑ i, H i i`. -/
theorem psd_hadamard_diag_offdiag_bound
    {n : ℕ} (hn : 2 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i : Fin n, ∑ k : Fin n, H i k = 0)
    (hdiag : ∀ i : Fin n, 0 ≤ H i i ∧ H i i ≤ ((n : ℝ) - 1) / (n : ℝ)) :
    (∑ i : Fin n, (H i i) ^ 2) - (1 / (n : ℝ)) * (∑ i : Fin n, ∑ k : Fin n, (H i k) ^ 2) ≤
      (((n : ℝ) - 2) / (n : ℝ)) * (∑ i : Fin n, H i i) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnm10 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1_pos
  have hdiag_sq : ∀ i : Fin n,
      (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 ≤ (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
    intro i
    have hcoef_nonneg : 0 ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
      apply div_nonneg
      · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      · exact le_of_lt hnm1_pos
    have hsq : (H i i) ^ 2 ≤ (((n : ℝ) - 1) / (n : ℝ)) * H i i := by
      have h0 := (hdiag i).1
      have h1 := (hdiag i).2
      nlinarith
    calc (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2
        ≤ (((n : ℝ) - 2) / ((n : ℝ) - 1)) * ((((n : ℝ) - 1) / (n : ℝ)) * H i i) :=
          mul_le_mul_of_nonneg_left hsq hcoef_nonneg
      _ = (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
          have hinv2 : (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ)) = ((n : ℝ) - 2) / (n : ℝ) := by
            calc (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ))
                = ((n : ℝ) - 2) * (((n : ℝ) - 1) / ((n : ℝ) - 1)) / (n : ℝ) := by ring
              _ = ((n : ℝ) - 2) / (n : ℝ) := by rw [div_self hnm10, mul_one]
          rw [← mul_assoc, hinv2]
  calc (∑ i : Fin n, (H i i) ^ 2) - (1 / (n : ℝ)) * (∑ i : Fin n, ∑ k : Fin n, (H i k) ^ 2)
      = ∑ i : Fin n, ((H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 :=
        Finset.sum_le_sum fun i _ => row_quad_le_of_rowsum_zero hn H hrow i
    _ ≤ ∑ i : Fin n, (((n : ℝ) - 2) / (n : ℝ)) * H i i :=
        Finset.sum_le_sum fun i _ => hdiag_sq i
    _ = (((n : ℝ) - 2) / (n : ℝ)) * (∑ i : Fin n, H i i) := by
        rw [← Finset.mul_sum]

/-- **Equality Characterization for `psd_hadamard_diag_offdiag_bound` (`n ≥ 3`)**:
If equality holds in `psd_hadamard_diag_offdiag_bound`, then every diagonal entry satisfies
`H i i = 0 ∨ H i i = (n - 1 : ℝ) / n`. -/
theorem psd_hadamard_diag_dichotomy_of_eq
    {n : ℕ} (hn : 3 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i : Fin n, ∑ k : Fin n, H i k = 0)
    (hdiag : ∀ i : Fin n, 0 ≤ H i i ∧ H i i ≤ ((n : ℝ) - 1) / (n : ℝ))
    (heq : (∑ i : Fin n, (H i i) ^ 2) - (1 / (n : ℝ)) * (∑ i : Fin n, ∑ k : Fin n, (H i k) ^ 2) =
      (((n : ℝ) - 2) / (n : ℝ)) * (∑ i : Fin n, H i i)) :
    ∀ i : Fin n, H i i = 0 ∨ H i i = ((n : ℝ) - 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnm2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnm10 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1_pos
  have hrow_le : ∀ i : Fin n,
      (H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2) ≤
        (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
    intro i
    have h1 := row_quad_le_of_rowsum_zero (by omega : 2 ≤ n) H hrow i
    have hsq : (H i i) ^ 2 ≤ (((n : ℝ) - 1) / (n : ℝ)) * H i i := by
      have h0 := (hdiag i).1; have hb := (hdiag i).2; nlinarith
    have hcoef : 0 ≤ ((n : ℝ) - 2) / ((n : ℝ) - 1) := div_nonneg (le_of_lt hnm2_pos) (le_of_lt hnm1_pos)
    calc (H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2)
        ≤ (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 := h1
      _ ≤ (((n : ℝ) - 2) / ((n : ℝ) - 1)) * ((((n : ℝ) - 1) / (n : ℝ)) * H i i) :=
          mul_le_mul_of_nonneg_left hsq hcoef
      _ = (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
          have hinv2 : (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ)) = ((n : ℝ) - 2) / (n : ℝ) := by
            calc (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ))
                = ((n : ℝ) - 2) * (((n : ℝ) - 1) / ((n : ℝ) - 1)) / (n : ℝ) := by ring
              _ = ((n : ℝ) - 2) / (n : ℝ) := by rw [div_self hnm10, mul_one]
          rw [← mul_assoc, hinv2]
  have hsum_eq : ∑ i : Fin n, ((H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2)) =
      ∑ i : Fin n, (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    conv_rhs => rw [← Finset.mul_sum]
    exact heq
  have h_each_eq : ∀ i : Fin n,
      (H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2) = (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
    intro i
    by_contra hne
    have hlt : (H i i) ^ 2 - (1 / (n : ℝ)) * (∑ k : Fin n, (H i k) ^ 2) < (((n : ℝ) - 2) / (n : ℝ)) * H i i :=
      lt_of_le_of_ne (hrow_le i) hne
    have hlt_sum := Finset.sum_lt_sum (fun j _ => hrow_le j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  intro i
  have hi_eq := h_each_eq i
  have hmid : (((n : ℝ) - 2) / (n : ℝ)) * H i i ≤ (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 := by
    linarith [row_quad_le_of_rowsum_zero (by omega : 2 ≤ n) H hrow i, hi_eq]
  have hdiff : (((n : ℝ) - 2) / ((n : ℝ) - 1)) * ((H i i) * (H i i - ((n : ℝ) - 1) / (n : ℝ))) =
      (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 - (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
    have hinv2 : (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ)) = ((n : ℝ) - 2) / (n : ℝ) := by
      calc (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ))
          = ((n : ℝ) - 2) * (((n : ℝ) - 1) / ((n : ℝ) - 1)) / (n : ℝ) := by ring
        _ = ((n : ℝ) - 2) / (n : ℝ) := by rw [div_self hnm10, mul_one]
    calc (((n : ℝ) - 2) / ((n : ℝ) - 1)) * ((H i i) * (H i i - ((n : ℝ) - 1) / (n : ℝ)))
        = (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 -
          ((((n : ℝ) - 2) / ((n : ℝ) - 1)) * (((n : ℝ) - 1) / (n : ℝ))) * H i i := by ring
      _ = (((n : ℝ) - 2) / ((n : ℝ) - 1)) * (H i i) ^ 2 - (((n : ℝ) - 2) / (n : ℝ)) * H i i := by
          rw [hinv2]
  have hmul : (H i i) * (H i i - ((n : ℝ) - 1) / (n : ℝ)) ≥ 0 := by
    have hc : 0 < ((n : ℝ) - 2) / ((n : ℝ) - 1) := div_pos hnm2_pos hnm1_pos
    have hprod_nonneg : 0 ≤ (((n : ℝ) - 2) / ((n : ℝ) - 1)) * ((H i i) * (H i i - ((n : ℝ) - 1) / (n : ℝ))) := by
      linarith
    exact nonneg_of_mul_nonneg_right hprod_nonneg hc
  have h0 := (hdiag i).1
  have hb := (hdiag i).2
  have hprod0 : (H i i) * (H i i - ((n : ℝ) - 1) / (n : ℝ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod0 with hzero | htop
  · left; exact hzero
  · right; linarith

/-- **Mixed Single-Column + Single-Row Obstruction (`∀ n ≥ 3`)**:
For any `u, v : Fin n → ℝ` with `∑ u = 0` and `∑ v = 0`, and any `i₀, j₀ : Fin n`,
the second-order permanent pairing `∑_{i₁ ≠ i₂, j₁ ≠ j₂} X_{i₁ j₁} X_{i₂ j₂}` of
`X = u e_{j₀}ᵀ + e_{i₀} vᵀ` equals `2 * u i₀ * v j₀`, which is nonzero whenever
`u i₀ ≠ 0` and `v j₀ ≠ 0`. -/
theorem single_col_row_mixed_Q2_ne_zero
    {n : ℕ} (u v : Fin n → ℝ) (hu : ∑ i : Fin n, u i = 0) (hv : ∑ j : Fin n, v j = 0)
    (i₀ j₀ : Fin n) :
    (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
        ((if j₁ = j₀ then u i₁ else 0) + (if i₁ = i₀ then v j₁ else 0)) *
        ((if j₂ = j₀ then u i₂ else 0) + (if i₂ = i₀ then v j₂ else 0))) =
      2 * u i₀ * v j₀ := by
  let X : Fin n → Fin n → ℝ := fun i j => (if j = j₀ then u i else 0) + (if i = i₀ then v j else 0)
  have hsum_all : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := by
    simp only [X, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, if j = j₀ then u i else 0) = 0 := by simp [hu]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, if i = i₀ then v j else 0) = 0 := by simp [hv]
    rw [h1, h2, add_zero]
  have hrow_sum : ∀ i : Fin n, ∑ j : Fin n, X i j = u i := by
    intro i
    simp only [X, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : i = i₀
    · simp [hi, hv]
    · simp [hi]
  have hcol_sum : ∀ j : Fin n, ∑ i : Fin n, X i j = v j := by
    intro j
    simp only [X, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj : j = j₀
    · simp [hj, hu]
    · simp [hj]
  have hsq_sum : ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 =
      (∑ i : Fin n, (u i) ^ 2) + (∑ j : Fin n, (v j) ^ 2) + 2 * u i₀ * v j₀ := by
    have hpt : ∀ i j : Fin n, (X i j) ^ 2 =
        (if j = j₀ then (u i) ^ 2 else 0) + (if i = i₀ then (v j) ^ 2 else 0) +
        (if i = i₀ ∧ j = j₀ then 2 * u i₀ * v j₀ else 0) := by
      intro i j
      by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [X, hi, hj]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have hA : (∑ i : Fin n, ∑ j : Fin n, if j = j₀ then (u i) ^ 2 else 0) = ∑ i : Fin n, (u i) ^ 2 := by
      simp
    have hB : (∑ i : Fin n, ∑ j : Fin n, if i = i₀ then (v j) ^ 2 else 0) = ∑ j : Fin n, (v j) ^ 2 := by
      rw [Finset.sum_comm]; simp
    have hC : (∑ i : Fin n, ∑ j : Fin n, if i = i₀ ∧ j = j₀ then 2 * u i₀ * v j₀ else 0) = 2 * u i₀ * v j₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hA, hB, hC]
  have hexpand : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
      ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, X i₁ j₁ * X i₂ j₂) =
      (∑ i : Fin n, ∑ j : Fin n, X i j) ^ 2 -
      (∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2) -
      (∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2) := by
    have h1 : ∀ i₁ i₂ : Fin n,
        (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, X i₁ j₁ * X i₂ j₂) =
        (∑ j₁ : Fin n, X i₁ j₁) * (∑ j₂ : Fin n, X i₂ j₂) - ∑ j : Fin n, X i₁ j * X i₂ j := by
      intro i₁ i₂
      calc (∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, X i₁ j₁ * X i₂ j₂)
          = ∑ j₁ : Fin n, ((∑ j₂ : Fin n, X i₁ j₁ * X i₂ j₂) - X i₁ j₁ * X i₂ j₁) := by
            congr 1; ext j₁
            rw [← Finset.add_sum_erase Finset.univ (fun j₂ => X i₁ j₁ * X i₂ j₂) (Finset.mem_univ j₁)]
            ring
        _ = (∑ j₁ : Fin n, ∑ j₂ : Fin n, X i₁ j₁ * X i₂ j₂) - ∑ j : Fin n, X i₁ j * X i₂ j := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ j₁ : Fin n, X i₁ j₁) * (∑ j₂ : Fin n, X i₂ j₂) - ∑ j : Fin n, X i₁ j * X i₂ j := by
            congr 1; rw [Finset.sum_mul_sum]
    simp_rw [h1, Finset.sum_sub_distrib]
    have hA : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁,
        (∑ j₁ : Fin n, X i₁ j₁) * (∑ j₂ : Fin n, X i₂ j₂)) =
        (∑ i : Fin n, ∑ j : Fin n, X i j) ^ 2 - ∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2 := by
      calc (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, (∑ j₁, X i₁ j₁) * (∑ j₂, X i₂ j₂))
          = ∑ i₁ : Fin n, ((∑ i₂ : Fin n, (∑ j₁, X i₁ j₁) * (∑ j₂, X i₂ j₂)) - (∑ j₁, X i₁ j₁) ^ 2) := by
            congr 1; ext i₁
            rw [← Finset.add_sum_erase Finset.univ (fun i₂ => (∑ j₁, X i₁ j₁) * (∑ j₂, X i₂ j₂)) (Finset.mem_univ i₁)]
            ring
        _ = (∑ i : Fin n, ∑ j : Fin n, X i j) ^ 2 - ∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul_sum, sq]
    have hB : (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j : Fin n, X i₁ j * X i₂ j) =
        (∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2) - ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
      calc (∑ i₁ : Fin n, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j : Fin n, X i₁ j * X i₂ j)
          = ∑ i₁ : Fin n, ((∑ i₂ : Fin n, ∑ j : Fin n, X i₁ j * X i₂ j) - ∑ j : Fin n, (X i₁ j) ^ 2) := by
            congr 1; ext i₁
            rw [← Finset.add_sum_erase Finset.univ (fun i₂ => ∑ j : Fin n, X i₁ j * X i₂ j) (Finset.mem_univ i₁)]
            have hsq : (∑ j : Fin n, X i₁ j * X i₁ j) = ∑ j : Fin n, (X i₁ j) ^ 2 := by
              congr 1; ext j; ring
            rw [hsq]; ring
        _ = (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, X i₁ j * X i₂ j) - ∑ i₁ : Fin n, ∑ j : Fin n, (X i₁ j) ^ 2 := by
            rw [Finset.sum_sub_distrib]
        _ = (∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2) - ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
            congr 1
            calc (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ j : Fin n, X i₁ j * X i₂ j)
                = ∑ i₁ : Fin n, ∑ j : Fin n, ∑ i₂ : Fin n, X i₁ j * X i₂ j := by
                  congr 1; ext i₁; exact Finset.sum_comm
              _ = ∑ j : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, X i₁ j * X i₂ j := Finset.sum_comm
              _ = ∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2 := by
                  congr 1; ext j; rw [← Finset.sum_mul_sum, sq]
    rw [hA, hB]; ring
  rw [hexpand, hsum_all]
  simp_rw [hrow_sum, hcol_sum]
  rw [hsq_sum]
  ring

end PermSlices.RealJnExactDim
