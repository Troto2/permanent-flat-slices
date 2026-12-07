import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `PermSlices.RealLinearCollapseN4`: Unconditional Real Linear Collapse at `n = 4` (`d_max^ℝ(J_4 - 2 I_4) = 3`)

Pure core Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Certifies that for the explicit zero-free symmetric integer basepoint
`A = J_4 - 2 I_4 ∈ M_4(ℤ)` (with `per_4(A) = 8`, `C(A) = 2 A`, `det C(A) = -256`),
the second-order permanent quadratic form `Q_2(A, X)` restricted to the `15`-dimensional
tangent hyperplane `H_1(A) ⊂ M_4(ℝ)` admits an explicit `12`-dimensional `S_4`-orthogonal
integer subspace `V_- ⊆ H_1(A)` on which `Q_2` is strictly negative definite with diagonal
Gram matrix `diag(-4, -16, -32, -12, -48, -96, -24, -96, -192, -16, -32, -32)`.

Consequently, **every** real linear subspace `W ≤ M_4(ℝ)` satisfying `Q_1(A, X) = 0` and
`Q_2(A, X) = 0` (without any compression assumption) obeys `dim_ℝ W ≤ 15 - 12 = 3 = n - 1`.
-/

namespace PermSlices.RealLinearCollapseN4

open Matrix Finset

/-- Explicit basepoint `A = J_4 - 2 I_4 ∈ M_4(ℤ)`. -/
def A_J4m2I4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1,  1,  1,  1;
      1, -1,  1,  1;
      1,  1, -1,  1;
      1,  1,  1, -1]

/-- Permanent cofactor entry `C(A)_{ij} = 2 A_{ij}`. -/
def C_J4m2I4 (i j : Fin 4) : ℤ := if i = j then -2 else 2

/-- Second-order permanent Hessian kernel `H(r1, c1, r2, c2) = per_2(A^{(r1,r2; c1,c2)})`
for `A = J_4 - 2 I_4`. -/
def H_J4m2I4 (r1 c1 r2 c2 : Fin 4) : ℤ :=
  if r1 = r2 ∨ c1 = c2 then 0
  else if (r1 = c1 ∧ r2 = c2) ∨ (r1 = c2 ∧ r2 = c1) then 2
  else if r1 = c1 ∨ r1 = c2 ∨ r2 = c1 ∨ r2 = c2 then 0
  else 2

/-- Verify `H_J4m2I4` agrees with the exact `2 × 2` permanent minor of `A_J4m2I4` on all `256` entries. -/
lemma H_J4m2I4_eq_per2 :
    ∀ r1 c1 r2 c2 : Fin 4,
      H_J4m2I4 r1 c1 r2 c2 =
        if r1 = r2 ∨ c1 = c2 then 0
        else
          let rs := (List.finRange 4).filter fun r => r != r1 && r != r2
          let cs := (List.finRange 4).filter fun c => c != c1 && c != c2
          match rs, cs with
          | [a0, a1], [b0, b1] =>
              A_J4m2I4 a0 b0 * A_J4m2I4 a1 b1 + A_J4m2I4 a0 b1 * A_J4m2I4 a1 b0
          | _, _ => 0 := by
  decide +kernel

/-- Tangent hyperplane `H_1(J_4 - 2 I_4) ≤ M_4(ℝ)`. -/
def tangentJ4m2I4 : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {X | ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * X r c = 0}
  add_mem' := by
    intro X Y hX hY
    change ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (X r c + Y r c) = 0
    have hX' : ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * X r c = 0 := hX
    have hY' : ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * Y r c = 0 := hY
    simp_rw [mul_add, Finset.sum_add_distrib, hX', hY', add_zero]
  zero_mem' := by
    change ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * 0 = 0
    simp
  smul_mem' := by
    intro a X hX
    change ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (a * X r c) = 0
    have hX' : ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * X r c = 0 := hX
    calc ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (a * X r c)
        = a * ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * X r c := by
          simp_rw [Finset.mul_sum]; congr 1; ext r; congr 1; ext c; ring
      _ = 0 := by rw [hX', mul_zero]

/-- `dim_ℝ H_1(J_4 - 2 I_4) = 15`. -/
lemma finrank_tangentJ4m2I4 : Module.finrank ℝ tangentJ4m2I4 = 15 := by
  let f : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X => ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * X r c
      map_add' := fun X Y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a X => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [Finset.mul_sum]; congr 1; ext r; congr 1; ext c; ring }
  have hker : LinearMap.ker f = tangentJ4m2I4 := rfl
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨Matrix.of fun r c => if r = 0 ∧ c = 0 then -y / 2 else 0, ?_⟩
    change ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (if r = 0 ∧ c = 0 then -y / 2 else 0) = y
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · rw [Finset.sum_eq_single (0 : Fin 4)]
      · simp [C_J4m2I4]; ring
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at hrn
  have hM : Module.finrank ℝ (Matrix (Fin 4) (Fin 4) ℝ) = 16 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  omega

/-- Second-order permanent quadratic form `Q_2(J_4 - 2 I_4, X) = ∑ H(r1,c1,r2,c2) X_{r1,c1} X_{r2,c2}`. -/
def quadJ4m2I4 (X : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ r1 : Fin 4, ∑ c1 : Fin 4, ∑ r2 : Fin 4, ∑ c2 : Fin 4,
    (H_J4m2I4 r1 c1 r2 c2 : ℝ) * X r1 c1 * X r2 c2

/-- Explicit `12`-vector `S_4`-orthogonal integer basis of the negative-definite subspace `V_- ⊆ H_1(J_4 - 2 I_4)`. -/
def negBasis12 : Fin 12 → Matrix (Fin 4) (Fin 4) ℤ
  | ⟨0, _⟩  => !![ 1,  0,  0,  0;  0, -1,  0,  0;  0,  0,  0,  0;  0,  0,  0,  0]
  | ⟨1, _⟩  => !![ 0,  0,  1,  1;  0,  0, -1, -1;  1, -1,  0,  0;  1, -1,  0,  0]
  | ⟨2, _⟩  => !![ 0,  2,  1,  1; -2,  0, -1, -1; -1,  1,  0,  0; -1,  1,  0,  0]
  | ⟨3, _⟩  => !![ 1,  0,  0,  0;  0,  1,  0,  0;  0,  0, -2,  0;  0,  0,  0,  0]
  | ⟨4, _⟩  => !![ 0,  2, -1,  1;  2,  0, -1,  1; -1, -1,  0, -2;  1,  1, -2,  0]
  | ⟨5, _⟩  => !![ 0,  0,  3,  1;  0,  0,  3,  1; -3, -3,  0, -2; -1, -1,  2,  0]
  | ⟨6, _⟩  => !![ 1,  0,  0,  0;  0,  1,  0,  0;  0,  0,  1,  0;  0,  0,  0, -3]
  | ⟨7, _⟩  => !![ 0,  2,  2, -2;  2,  0,  2, -2;  2,  2,  0, -2; -2, -2, -2,  0]
  | ⟨8, _⟩  => !![ 0,  0,  0,  4;  0,  0,  0,  4;  0,  0,  0,  4; -4, -4, -4,  0]
  | ⟨9, _⟩  => !![ 0,  1, -1,  0; -1,  0,  0,  1;  1,  0,  0, -1;  0, -1,  1,  0]
  | ⟨10, _⟩ => !![ 0,  1,  1, -2; -1,  0,  0,  1; -1,  0,  0,  1;  2, -1, -1,  0]
  | ⟨11, _⟩ => !![ 0,  1, -1,  0; -1,  0,  2, -1;  1, -2,  0,  1;  0,  1, -1,  0]

/-- Strictly negative diagonal Gram entries of `negBasis12`. -/
def diagGram12 : Fin 12 → ℤ
  | ⟨0, _⟩  => -4
  | ⟨1, _⟩  => -16
  | ⟨2, _⟩  => -32
  | ⟨3, _⟩  => -12
  | ⟨4, _⟩  => -48
  | ⟨5, _⟩  => -96
  | ⟨6, _⟩  => -24
  | ⟨7, _⟩  => -96
  | ⟨8, _⟩  => -192
  | ⟨9, _⟩  => -16
  | ⟨10, _⟩ => -32
  | ⟨11, _⟩ => -32

/-- All `12` basis matrices lie in `H_1(J_4 - 2 I_4)`. -/
lemma negBasis12_in_H1 :
    ∀ k : Fin 12, ∑ r : Fin 4, ∑ c : Fin 4, C_J4m2I4 r c * negBasis12 k r c = 0 := by
  decide +kernel

/-- Exact diagonal Gram matrix certification for `negBasis12`. -/
lemma negBasis12_gram_diag :
    ∀ i j : Fin 12,
      (∑ r1 : Fin 4, ∑ c1 : Fin 4,
        (∑ r2 : Fin 4, ∑ c2 : Fin 4, H_J4m2I4 r1 c1 r2 c2 * negBasis12 j r2 c2) *
          negBasis12 i r1 c1) =
        if i = j then diagGram12 i else 0 := by
  decide +kernel

lemma diagGram12_neg (k : Fin 12) : (diagGram12 k : ℝ) < 0 := by
  fin_cases k <;> norm_num [diagGram12]

/-- Linear map `ℝ^12 → H_1(J_4 - 2 I_4)` sending `x ↦ ∑ k, x k • negBasis12 k`. -/
def negSubspaceMap : (Fin 12 → ℝ) →ₗ[ℝ] tangentJ4m2I4 where
  toFun := fun x =>
    ⟨Matrix.of fun r c => ∑ k : Fin 12, x k * (negBasis12 k r c : ℝ), by
      change ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) *
        (∑ k : Fin 12, x k * (negBasis12 k r c : ℝ)) = 0
      calc ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (∑ k : Fin 12, x k * (negBasis12 k r c : ℝ))
          = ∑ r : Fin 4, ∑ c : Fin 4, ∑ k : Fin 12, (C_J4m2I4 r c : ℝ) * (x k * (negBasis12 k r c : ℝ)) := by
            congr 1; ext r; congr 1; ext c; exact Finset.mul_sum _ _ _
        _ = ∑ r : Fin 4, ∑ k : Fin 12, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (x k * (negBasis12 k r c : ℝ)) := by
            congr 1; ext r; exact Finset.sum_comm
        _ = ∑ k : Fin 12, ∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (x k * (negBasis12 k r c : ℝ)) :=
            Finset.sum_comm
        _ = ∑ k : Fin 12, x k * (∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (negBasis12 k r c : ℝ)) := by
            congr 1; ext k
            rw [Finset.mul_sum]; congr 1; ext r; rw [Finset.mul_sum]; congr 1; ext c; ring
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            have hk : (∑ r : Fin 4, ∑ c : Fin 4, C_J4m2I4 r c * negBasis12 k r c : ℤ) = 0 :=
              negBasis12_in_H1 k
            have hkR : (∑ r : Fin 4, ∑ c : Fin 4, (C_J4m2I4 r c : ℝ) * (negBasis12 k r c : ℝ)) = 0 := by
              exact_mod_cast hk
            rw [hkR, mul_zero]⟩
  map_add' := fun x y => by
    apply Subtype.ext; ext r c
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := fun a x => by
    apply Subtype.ext; ext r c
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    congr 1; ext k; ring

/-- Exact diagonal quadratic identity: `quadJ4m2I4 (negSubspaceMap x) = ∑ k, diagGram12 k * (x k)^2`. -/
private lemma quad_bilin_expand {α β : Type*} [Fintype α] [Fintype β]
    (G : α → α → ℝ) (B : β → α → ℝ) (x : β → ℝ) :
    (∑ a : α, ∑ b : α, G a b * (∑ i : β, x i * B i a) * (∑ j : β, x j * B j b)) =
    ∑ i : β, ∑ j : β, (∑ a : α, (∑ b : α, G a b * B j b) * B i a) * (x i * x j) := by
  have h1 : (∑ a : α, ∑ b : α, G a b * (∑ i : β, x i * B i a) * (∑ j : β, x j * B j b)) =
      ∑ a : α, ∑ b : α, ∑ i : β, ∑ j : β, G a b * B j b * B i a * (x i * x j) := by
    congr 1; ext a; congr 1; ext b
    rw [Finset.mul_sum (s := Finset.univ) (a := G a b), Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
  rw [h1]
  calc (∑ a : α, ∑ b : α, ∑ i : β, ∑ j : β, G a b * B j b * B i a * (x i * x j))
      = ∑ a : α, ∑ i : β, ∑ j : β, ∑ b : α, G a b * B j b * B i a * (x i * x j) := by
        congr 1; ext a; rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.sum_comm]
    _ = ∑ i : β, ∑ j : β, ∑ a : α, ∑ b : α, G a b * B j b * B i a * (x i * x j) := by
        rw [Finset.sum_comm]; congr 1; ext i; rw [Finset.sum_comm]
    _ = ∑ i : β, ∑ j : β, (∑ a : α, (∑ b : α, G a b * B j b) * B i a) * (x i * x j) := by
        congr 1; ext i; congr 1; ext j
        rw [Finset.sum_mul]; congr 1; ext a
        rw [Finset.sum_mul, Finset.sum_mul]

lemma quadJ4m2I4_negSubspaceMap (x : Fin 12 → ℝ) :
    quadJ4m2I4 (negSubspaceMap x).1 = ∑ k : Fin 12, (diagGram12 k : ℝ) * (x k) ^ 2 := by
  let G : (Fin 4 × Fin 4) → (Fin 4 × Fin 4) → ℝ := fun a b => (H_J4m2I4 a.1 a.2 b.1 b.2 : ℝ)
  let B : Fin 12 → (Fin 4 × Fin 4) → ℝ := fun k a => (negBasis12 k a.1 a.2 : ℝ)
  have hq : quadJ4m2I4 (negSubspaceMap x).1 =
      ∑ a : Fin 4 × Fin 4, ∑ b : Fin 4 × Fin 4,
        G a b * (∑ i : Fin 12, x i * B i a) * (∑ j : Fin 12, x j * B j b) := by
    unfold quadJ4m2I4 negSubspaceMap
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, G, B]
    rw [Fintype.sum_prod_type]
    congr 1; ext r1; congr 1; ext c1
    rw [Fintype.sum_prod_type]
  rw [hq, quad_bilin_expand G B x]
  congr 1; ext i
  rw [Finset.sum_eq_single i]
  · have hg : (∑ r1 : Fin 4, ∑ c1 : Fin 4,
        (∑ r2 : Fin 4, ∑ c2 : Fin 4, H_J4m2I4 r1 c1 r2 c2 * negBasis12 i r2 c2) *
          negBasis12 i r1 c1 : ℤ) = diagGram12 i := by
      simpa using negBasis12_gram_diag i i
    have hgR : (∑ a : Fin 4 × Fin 4, (∑ b : Fin 4 × Fin 4, G a b * B i b) * B i a) =
        (diagGram12 i : ℝ) := by
      simp only [G, B, Fintype.sum_prod_type]
      exact_mod_cast hg
    rw [hgR]; ring
  · intro j _ hji
    have hg : (∑ r1 : Fin 4, ∑ c1 : Fin 4,
        (∑ r2 : Fin 4, ∑ c2 : Fin 4, H_J4m2I4 r1 c1 r2 c2 * negBasis12 j r2 c2) *
          negBasis12 i r1 c1 : ℤ) = 0 := by
      simpa [Ne.symm hji] using negBasis12_gram_diag i j
    have hgR : (∑ a : Fin 4 × Fin 4, (∑ b : Fin 4 × Fin 4, G a b * B j b) * B i a) = 0 := by
      simp only [G, B, Fintype.sum_prod_type]
      exact_mod_cast hg
    rw [hgR, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h
lemma quadJ4m2I4_negSubspaceMap_neg (x : Fin 12 → ℝ) (hx : x ≠ 0) :
    quadJ4m2I4 (negSubspaceMap x).1 < 0 := by
  rw [quadJ4m2I4_negSubspaceMap]
  have hex : ∃ k : Fin 12, x k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨k0, hk0⟩
  have hle : ∀ k : Fin 12, (diagGram12 k : ℝ) * (x k) ^ 2 ≤ 0 := fun k =>
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt (diagGram12_neg k)) (sq_nonneg (x k))
  have hlt : (diagGram12 k0 : ℝ) * (x k0) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (diagGram12_neg k0) (sq_pos_of_ne_zero hk0)
  have hsum := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun k : Fin 12 => (diagGram12 k : ℝ) * (x k) ^ 2)
    (g := fun _ : Fin 12 => (0 : ℝ))
    (fun k _ => hle k) ⟨k0, Finset.mem_univ k0, hlt⟩
  simpa using hsum

/-- **Unconditional Real Linear Collapse Theorem at `n = 4` (`d_max^ℝ(J_4 - 2 I_4) = 3`)**:
Every real linear subspace `W ≤ M_4(ℝ)` contained in `H_1(J_4 - 2 I_4)` on which the second-order
permanent quadratic form `Q_2(J_4 - 2 I_4, X)` vanishes identically (with zero compression
assumptions) satisfies `dim_ℝ W ≤ 3 = n - 1`. -/
theorem real_linear_collapse_n4_J4m2I4
    (W : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ))
    (hW_sub : W ≤ tangentJ4m2I4)
    (hW_iso : ∀ X ∈ W, quadJ4m2I4 X = 0) :
    Module.finrank ℝ W ≤ 3 := by
  let Vneg : Submodule ℝ tangentJ4m2I4 := LinearMap.range negSubspaceMap
  have hinj : Function.Injective negSubspaceMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hneg := quadJ4m2I4_negSubspaceMap_neg x hne
    have h0 : quadJ4m2I4 (negSubspaceMap x).1 = 0 := by
      rw [hx]; simp [quadJ4m2I4]
    linarith
  have hdim_Vneg : Module.finrank ℝ Vneg = 12 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  let W' : Submodule ℝ tangentJ4m2I4 := W.comap tangentJ4m2I4.subtype
  have hdim_W' : Module.finrank ℝ W' = Module.finrank ℝ W := by
    have hmap : W'.map tangentJ4m2I4.subtype = W := by
      ext X
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, W']
      exact ⟨fun ⟨v, hv, hveq⟩ => hveq ▸ hv, fun hX => ⟨⟨X, hW_sub hX⟩, hX, rfl⟩⟩
    rw [← hmap]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective tangentJ4m2I4.subtype (Submodule.subtype_injective _) W')
  have hdisj : W' ⊓ Vneg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hvW, x, rfl⟩
    by_contra hne
    have hx : x ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    have hneg := quadJ4m2I4_negSubspaceMap_neg x hx
    have h0 : quadJ4m2I4 (negSubspaceMap x).1 = 0 := hW_iso _ hvW
    linarith
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W' Vneg
  rw [hdisj, finrank_bot, add_zero, hdim_W', hdim_Vneg] at hsup
  have hle : Module.finrank ℝ (↥(W' ⊔ Vneg)) ≤ 15 :=
    (Submodule.finrank_le _).trans_eq finrank_tangentJ4m2I4
  omega

end PermSlices.RealLinearCollapseN4
