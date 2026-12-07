import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# `PermSlices.RealAndRamified`: Real Second-Order Hessian Inertia Obstruction & Explicit $e = 2$ Ramified Mod-$4$ Slice

Pure core Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom macros/axioms).

## Main Certified Theorems
1. **`prop_real_hessian_allOnes`** (Proposition 5.6, Part 1):
   For every $n \ge 5$, at the all-ones matrix $J_n \in M_n(\mathbb{R})$, every real linear subspace
   $W \subseteq H_1(J_n) = \{X : \sum_{i,j} X_{ij} = 0\}$ that is totally isotropic for the
   second-order permanental quadratic form $Q_{J_n}(X) = \sum_{i_1 \neq i_2,\, j_1 \neq j_2} X_{i_1 j_1} X_{i_2 j_2}$
   satisfies $\dim_{\mathbb{R}} W \le 2(n - 1) < \binom{n}{2}$.
2. **`prop_real_hessian_A0_5`** (Proposition 5.6, Part 2):
   At the unimodular basepoint $A_0^{(5)} \in M_5(\mathbb{R})$, the $S_4$-isotypic decomposition
   exhibits an explicit $16$-dimensional $5$-block orthogonal strictly positive-definite subspace
   $V_+ \subseteq H_1(A_0^{(5)})$. Consequently, every totally isotropic real subspace
   $W \subseteq H_1(A_0^{(5)})$ for the second-order permanental quadratic form $Q_{A_0^{(5)}}$
   satisfies $\dim_{\mathbb{R}} W \le 8 < 10$.
3. **`e2_mod4_explicit_slice_permanent_eq_const`** & **`e2_mod_pi5_explicit_obstruction`** (Theorem 5.5):
   Over the $e = 2$ ramified ring $\mathbb{Z}[\sqrt{2}]/(4) \cong \mathbb{Z}[\pi]/(\pi^2 - 2, \pi^4)$,
   the explicit $18$-entry $\{0,1\}$ flat $10$-dimensional slice $M(t)$ through $A_0^{(5)}$ satisfies
   $\operatorname{per}_5(M(t)) = 1$ identically across all $5! = 120$ permutations,
   proving sharpness of unramifiedness ($e = 1$), whereas over $\mathbb{Z}[\sqrt{2}]/(4\sqrt{2})$
   it produces $74$ nonzero non-constant $\pi^4$-order monomials (75 terms total).
-/

namespace PermSlices.RealAndRamified

open Matrix Finset

/-! ## Part 1: Second-Order Hessian Inertia Obstruction over `ℝ` for `J_n` (`n ≥ 5`) -/

/-- Tangent hyperplane `H_1(J_n) = {X ∈ M_n(ℝ) : ∑ i j, X i j = 0}`. -/
def tangentAllOnes (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | ∑ i : Fin n, ∑ j : Fin n, X i j = 0}
  add_mem' {X Y} hX hY := by
    change ∑ i : Fin n, ∑ j : Fin n, (X i j + Y i j) = 0
    have hX' : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := hX
    have hY' : ∑ i : Fin n, ∑ j : Fin n, Y i j = 0 := hY
    simp_rw [Finset.sum_add_distrib]
    rw [hX', hY', add_zero]
  zero_mem' := by change ∑ i : Fin n, ∑ j : Fin n, (0 : ℝ) = 0; simp
  smul_mem' c {X} hX := by
    change ∑ i : Fin n, ∑ j : Fin n, (c * X i j) = 0
    have hX' : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := hX
    simp_rw [← Finset.mul_sum]
    rw [hX', mul_zero]

/-- Normalized second-order permanental quadratic form at `J_n`:
    `Q_{J_n}(X) = ∑_{i1 ≠ i2} ∑_{j1 ≠ j2} X i1 j1 * X i2 j2`. -/
def quadAllOnes {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i1 : Fin n, ∑ i2 ∈ Finset.univ.erase i1,
    ∑ j1 : Fin n, ∑ j2 ∈ Finset.univ.erase j1, X i1 j1 * X i2 j2

/-- Algebraic identity on `H_1(J_n)`:
    `Q_{J_n}(X) = ∑_{i,j} X_{ij}^2 - ∑_i (∑_j X_{ij})^2 - ∑_j (∑_i X_{ij})^2`. -/
lemma quadAllOnes_eq_on_tangent {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X ∈ tangentAllOnes n) :
    quadAllOnes X =
      (∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2) -
      (∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2) -
      (∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2) := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, X i j = 0 := hX
  have hrow_erase : ∀ i1 j1 : Fin n,
      ∑ j2 ∈ Finset.univ.erase j1, X i1 j2 = (∑ j2 : Fin n, X i1 j2) - X i1 j1 := by
    intro i1 j1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j1)]
  have h1 : quadAllOnes X =
      ∑ i1 : Fin n, ∑ i2 ∈ Finset.univ.erase i1,
        ((∑ j1 : Fin n, X i1 j1) * (∑ j2 : Fin n, X i2 j2) - ∑ j : Fin n, X i1 j * X i2 j) := by
    unfold quadAllOnes
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
    have : ∀ j1 : Fin n,
        ∑ j2 ∈ Finset.univ.erase j1, X i1 j1 * X i2 j2 =
        X i1 j1 * (∑ j2 : Fin n, X i2 j2) - X i1 j1 * X i2 j1 := by
      intro j1
      rw [← Finset.mul_sum, hrow_erase i2 j1, mul_sub]
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1]
  simp_rw [Finset.sum_sub_distrib]
  have hA : ∑ i1 : Fin n, ∑ i2 ∈ Finset.univ.erase i1,
      (∑ j1 : Fin n, X i1 j1) * (∑ j2 : Fin n, X i2 j2) =
      - ∑ i : Fin n, (∑ j : Fin n, X i j) ^ 2 := by
    have : ∀ i1 : Fin n,
        ∑ i2 ∈ Finset.univ.erase i1, (∑ j1 : Fin n, X i1 j1) * (∑ j2 : Fin n, X i2 j2) =
        (∑ j1 : Fin n, X i1 j1) * (0 - ∑ j : Fin n, X i1 j) := by
      intro i1
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i1), hsum]
    simp_rw [this, zero_sub, mul_neg, ← sq, Finset.sum_neg_distrib]
  have hB : ∑ i1 : Fin n, ∑ i2 ∈ Finset.univ.erase i1, ∑ j : Fin n, X i1 j * X i2 j =
      (∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2) - ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
    calc ∑ i1 : Fin n, ∑ i2 ∈ Finset.univ.erase i1, ∑ j : Fin n, X i1 j * X i2 j
        = ∑ j : Fin n, ∑ i1 : Fin n, ∑ i2 ∈ Finset.univ.erase i1, X i1 j * X i2 j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i1 : Fin n, (X i1 j * (∑ i2 : Fin n, X i2 j) - (X i1 j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i1 _ => ?_
          rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i1), mul_sub, sq]
      _ = ∑ j : Fin n, ((∑ i : Fin n, X i j) ^ 2 - ∑ i : Fin n, (X i j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      _ = (∑ j : Fin n, (∑ i : Fin n, X i j) ^ 2) - ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
  rw [hA, hB]; ring

/-- Zero-sum hyperplane `{v : Fin n → ℝ | ∑ i, v i = 0}` has dimension `n - 1` for `n ≥ 1`. -/
def zeroSumSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∑ i : Fin n, v i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin n, (u i + v i) = 0
    have hu' : ∑ i : Fin n, u i = 0 := hu
    have hv' : ∑ i : Fin n, v i = 0 := hv
    rw [Finset.sum_add_distrib, hu', hv', add_zero]
  zero_mem' := by change ∑ i : Fin n, (0 : ℝ) = 0; simp
  smul_mem' c {v} hv := by
    change ∑ i : Fin n, (c * v i) = 0
    have hv' : ∑ i : Fin n, v i = 0 := hv
    rw [← Finset.mul_sum, hv', mul_zero]

lemma finrank_zeroSumSubspace (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (zeroSumSubspace n) = n - 1 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i : Fin n, v i
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [← Finset.mul_sum] }
  have hker : LinearMap.ker f = zeroSumSubspace n := rfl
  have hsurj : Function.Surjective f := by
    intro r
    refine ⟨Pi.single ⟨0, hn⟩ r, ?_⟩
    change ∑ i : Fin n, Pi.single (⟨0, hn⟩ : Fin n) r i = r
    simp
  have hrr := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  rw [hrange, hker, Module.finrank_fin_fun] at hrr
  omega

/-- **Proposition 5.6 (Part 1)**: Over `ℝ`, every linear subspace `W ⊆ H_1(J_n)` that is
    totally isotropic for `Q_{J_n}` satisfies `dim_ℝ W ≤ 2(n - 1)`, which is strictly less
    than `C(n, 2)` for all `n ≥ 5`. -/
theorem prop_real_hessian_allOnes (n : ℕ) (hn : 5 ≤ n)
    (W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hW_sub : W ≤ tangentAllOnes n)
    (hW_iso : ∀ X ∈ W, quadAllOnes X = 0) :
    Module.finrank ℝ W ≤ 2 * (n - 1) ∧ 2 * (n - 1) < n.choose 2 := by
  let φ : W →ₗ[ℝ] (zeroSumSubspace n × zeroSumSubspace n) :=
    { toFun := fun X =>
        (⟨fun i => ∑ j : Fin n, X.1 i j, hW_sub X.2⟩,
         ⟨fun j => ∑ i : Fin n, X.1 i j, by
           have h := hW_sub X.2
           change ∑ j : Fin n, ∑ i : Fin n, X.1 i j = 0
           rw [Finset.sum_comm]; exact h⟩)
      map_add' := fun X Y => by
        ext i <;> simp [Finset.sum_add_distrib]
      map_smul' := fun c X => by
        ext i <;> simp [← Finset.mul_sum] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hrow : ∀ i : Fin n, ∑ j : Fin n, X.1 i j = 0 := fun i =>
      congrFun (congrArg Subtype.val (congrArg Prod.fst hX)) i
    have hcol : ∀ j : Fin n, ∑ i : Fin n, X.1 i j = 0 := fun j =>
      congrFun (congrArg Subtype.val (congrArg Prod.snd hX)) j
    have hq := quadAllOnes_eq_on_tangent X.1 (hW_sub X.2)
    rw [hW_iso X.1 X.2] at hq
    simp_rw [hrow, hcol, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, sub_zero] at hq
    have hsq : ∀ i : Fin n, ∀ j : Fin n, (X.1 i j) ^ 2 = 0 := by
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∑ j : Fin n, (X.1 i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp hq.symm
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg _)).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    ext i j
    exact sq_eq_zero_iff.mp (hsq i j)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, finrank_zeroSumSubspace n (by omega)] at hle
  refine ⟨by omega, ?_⟩
  rw [Nat.choose_two_right]
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  have hlt : 2 * (2 * (n - 1)) < n * (n - 1) := by
    have h4 : 4 < n := by omega
    have hpos : 0 < n - 1 := by omega
    have hmul : 4 * (n - 1) < n * (n - 1) := Nat.mul_lt_mul_of_pos_right h4 hpos
    omega
  rcases heven with ⟨m, hm⟩
  rw [hm, Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  omega

/-! ## Part 2: Second-Order Hessian Inertia Obstruction over `ℝ` for `A_0^(5)` -/

/-- The unimodular basepoint `A_0^(5)` (zeros on the first 4 diagonal entries, ones elsewhere). -/
def A0_5_int (r c : Fin 5) : ℤ :=
  if r = c ∧ r.1 < 4 then 0 else 1

/-- Exact integer permanent cofactors `C_0(A_0^(5))`. -/
def C0_A0_5 (r c : Fin 5) : ℤ :=
  if r.1 = 4 ∧ c.1 = 4 then 9
  else if r = c ∨ r.1 = 4 ∨ c.1 = 4 then 11
  else 14

/-- Exact integer second-order permanent Hessian `H(A_0^(5))` on `(Fin 5 × Fin 5)^2`. -/
def H_A0_5_val (r1 c1 r2 c2 : Fin 5) : ℤ :=
  if r1 = r2 ∨ c1 = c2 then 0
  else
    let z : ℕ :=
      (if r1.1 ≠ 0 ∧ r2.1 ≠ 0 ∧ c1.1 ≠ 0 ∧ c2.1 ≠ 0 then 1 else 0) +
      (if r1.1 ≠ 1 ∧ r2.1 ≠ 1 ∧ c1.1 ≠ 1 ∧ c2.1 ≠ 1 then 1 else 0) +
      (if r1.1 ≠ 2 ∧ r2.1 ≠ 2 ∧ c1.1 ≠ 2 ∧ c2.1 ≠ 2 then 1 else 0) +
      (if r1.1 ≠ 3 ∧ r2.1 ≠ 3 ∧ c1.1 ≠ 3 ∧ c2.1 ≠ 3 then 1 else 0)
    match z with
    | 0 => 6
    | 1 => 4
    | 2 => 3
    | _ => 2

/-- Verify `H_A0_5_val` agrees identically with the `6`-permutation `per_3` definition on all `625` entries. -/
lemma H_A0_5_val_eq_per3 :
    ∀ r1 c1 r2 c2 : Fin 5,
      H_A0_5_val r1 c1 r2 c2 =
      if r1 = r2 ∨ c1 = c2 then 0
      else
        let rs : List (Fin 5) := (List.finRange 5).filter (fun r => r ≠ r1 ∧ r ≠ r2)
        let cs : List (Fin 5) := (List.finRange 5).filter (fun c => c ≠ c1 ∧ c ≠ c2)
        match rs, cs with
        | [a0, a1, a2], [b0, b1, b2] =>
            A0_5_int a0 b0 * A0_5_int a1 b1 * A0_5_int a2 b2 +
            A0_5_int a0 b0 * A0_5_int a1 b2 * A0_5_int a2 b1 +
            A0_5_int a0 b1 * A0_5_int a1 b0 * A0_5_int a2 b2 +
            A0_5_int a0 b1 * A0_5_int a1 b2 * A0_5_int a2 b0 +
            A0_5_int a0 b2 * A0_5_int a1 b0 * A0_5_int a2 b1 +
            A0_5_int a0 b2 * A0_5_int a1 b1 * A0_5_int a2 b0
        | _, _ => 0 := by
  decide

/-- Tangent hyperplane `H_1(A_0^(5)) = {X ∈ M_5(ℝ) : ∑ r c, C_0(r,c) X(r,c) = 0}`. -/
def tangentA0_5 : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℝ) where
  carrier := {X | ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * X r c = 0}
  add_mem' {X Y} hX hY := by
    change ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (X r c + Y r c) = 0
    have hX' : ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * X r c = 0 := hX
    have hY' : ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * Y r c = 0 := hY
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hX', hY', add_zero]
  zero_mem' := by change ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * 0 = 0; simp
  smul_mem' a {X} hX := by
    change ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (a * X r c) = 0
    have hX' : ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * X r c = 0 := hX
    have hmul : ∀ r c : Fin 5, (C0_A0_5 r c : ℝ) * (a * X r c) = a * ((C0_A0_5 r c : ℝ) * X r c) :=
      fun r c => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [hX', mul_zero]

lemma finrank_tangentA0_5 : Module.finrank ℝ tangentA0_5 = 24 := by
  let f : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun X => ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * X r c
      map_add' := fun X Y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a X => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (a * X r c)
            = ∑ r : Fin 5, ∑ c : Fin 5, a * ((C0_A0_5 r c : ℝ) * X r c) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
          _ = a * ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * X r c := by
              simp [← Finset.mul_sum] }
  have hker : LinearMap.ker f = tangentA0_5 := rfl
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨Matrix.of (fun r c => if r = 4 ∧ c = 4 then y / 9 else 0), ?_⟩
    change ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (if r = 4 ∧ c = 4 then y / 9 else 0) = y
    rw [Finset.sum_eq_single (4 : Fin 5)]
    · rw [Finset.sum_eq_single (4 : Fin 5)]
      · have h9 : C0_A0_5 4 4 = 9 := by decide
        rw [h9]; simp; ring
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrr := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank ℝ (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hdom : Module.finrank ℝ (Matrix (Fin 5) (Fin 5) ℝ) = 25 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  rw [hrange, hker, hdom] at hrr
  omega

/-- Second-order permanental quadratic form `Q_{A_0^(5)}(X) = ∑ X_{r1,c1} H_{r1,c1;r2,c2} X_{r2,c2}`. -/
def quadA0_5 (X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  ∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
    (H_A0_5_val r1 c1 r2 c2 : ℝ) * X r1 c1 * X r2 c2

/-- Explicit $16$-vector $S_4$-isotypic positive-definite basis of $V_+ \subseteq H_1(A_0^{(5)})$
    (partitioned into 5 mutually $Q$-orthogonal blocks of dimensions $2 + 3 + 3 + 6 + 2 = 16$). -/
def posBasis16 (k : Fin 16) (r c : Fin 5) : ℤ :=
  match k.1 with
  | 0 => (if (r=0∧c=1)∨(r=1∧c=0)∨(r=2∧c=3)∨(r=3∧c=2) then 1 else 0) -
         (if (r=0∧c=2)∨(r=2∧c=0)∨(r=1∧c=3)∨(r=3∧c=1) then 1 else 0)
  | 1 => (if (r=0∧c=1)∨(r=1∧c=0)∨(r=2∧c=3)∨(r=3∧c=2) then 1 else 0) -
         (if (r=0∧c=3)∨(r=3∧c=0)∨(r=1∧c=2)∨(r=2∧c=1) then 1 else 0)
  | 2 => (if (r=0∧c=1)∨(r=1∧c=2)∨(r=2∧c=0) then 1 else 0) -
         (if (r=1∧c=0)∨(r=2∧c=1)∨(r=0∧c=2) then 1 else 0)
  | 3 => (if (r=0∧c=1)∨(r=1∧c=3)∨(r=3∧c=0) then 1 else 0) -
         (if (r=1∧c=0)∨(r=3∧c=1)∨(r=0∧c=3) then 1 else 0)
  | 4 => (if (r=0∧c=2)∨(r=2∧c=3)∨(r=3∧c=0) then 1 else 0) -
         (if (r=2∧c=0)∨(r=3∧c=2)∨(r=0∧c=3) then 1 else 0)
  | 5 => (if (r=0∧c=4)∨(r=4∧c=1) then 1 else 0) - (if (r=1∧c=4)∨(r=4∧c=0) then 1 else 0)
  | 6 => (if (r=0∧c=4)∨(r=4∧c=2) then 1 else 0) - (if (r=2∧c=4)∨(r=4∧c=0) then 1 else 0)
  | 7 => (if (r=0∧c=4)∨(r=4∧c=3) then 1 else 0) - (if (r=3∧c=4)∨(r=4∧c=0) then 1 else 0)
  | 8 => (if r=0∧c=0 then 2 else 0) - (if r=1∧c=1 then 2 else 0) -
         (if (r=0∧c=4)∨(r=4∧c=0) then 1 else 0) + (if (r=1∧c=4)∨(r=4∧c=1) then 1 else 0)
  | 9 => (if r=0∧c=0 then 4 else 0) - (if r=1∧c=1 then 4 else 0) -
         (if (r=0∧c=2)∨(r=2∧c=0)∨(r=0∧c=3)∨(r=3∧c=0) then 1 else 0) +
         (if (r=1∧c=2)∨(r=2∧c=1)∨(r=1∧c=3)∨(r=3∧c=1) then 1 else 0)
  | 10 => (if r=0∧c=0 then 2 else 0) - (if r=2∧c=2 then 2 else 0) -
          (if (r=0∧c=4)∨(r=4∧c=0) then 1 else 0) + (if (r=2∧c=4)∨(r=4∧c=2) then 1 else 0)
  | 11 => (if r=0∧c=0 then 4 else 0) - (if r=2∧c=2 then 4 else 0) -
          (if (r=0∧c=1)∨(r=1∧c=0)∨(r=0∧c=3)∨(r=3∧c=0) then 1 else 0) +
          (if (r=2∧c=1)∨(r=1∧c=2)∨(r=2∧c=3)∨(r=3∧c=2) then 1 else 0)
  | 12 => (if r=0∧c=0 then 2 else 0) - (if r=3∧c=3 then 2 else 0) -
          (if (r=0∧c=4)∨(r=4∧c=0) then 1 else 0) + (if (r=3∧c=4)∨(r=4∧c=3) then 1 else 0)
  | 13 => (if r=0∧c=0 then 4 else 0) - (if r=3∧c=3 then 4 else 0) -
          (if (r=0∧c=1)∨(r=1∧c=0)∨(r=0∧c=2)∨(r=2∧c=0) then 1 else 0) +
          (if (r=3∧c=1)∨(r=1∧c=3)∨(r=3∧c=2)∨(r=2∧c=3) then 1 else 0)
  | 14 => if r=4 ∧ c=4 then -4 else if r=c then -3 else if r.1 < 4 ∧ c.1 < 4 then 1 else 0
  | 15 => if r=4 ∧ c=4 then -40 else if r=c then 0 else if r.1 < 4 ∧ c.1 < 4 then -1 else 6
  | _ => 0

/-- Exact expected 5-block diagonal Gram matrix `G_16` on `posBasis16`. -/
def gram16Expected (i j : Fin 16) : ℤ :=
  match i.1, j.1 with
  | 0, 0 | 1, 1 => 56
  | 0, 1 | 1, 0 => 28
  | 2, 2 | 3, 3 | 4, 4 => 30
  | 2, 3 | 3, 2 | 3, 4 | 4, 3 => 10
  | 2, 4 | 4, 2 => -10
  | 5, 5 | 6, 6 | 7, 7 => 4
  | 5, 6 | 6, 5 | 5, 7 | 7, 5 | 6, 7 | 7, 6 => 2
  | 8, 8 | 10, 10 | 12, 12 => 20
  | 9, 9 | 11, 11 | 13, 13 => 88
  | 8, 9 | 9, 8 | 10, 11 | 11, 10 | 12, 13 | 13, 12 => 24
  | 8, 10 | 10, 8 | 8, 12 | 12, 8 | 10, 12 | 12, 10 => 10
  | 9, 11 | 11, 9 | 9, 13 | 13, 9 | 11, 13 | 13, 11 => 44
  | 8, 11 | 11, 8 | 9, 10 | 10, 9 | 8, 13 | 13, 8 | 9, 12 | 12, 9 | 10, 13 | 13, 10 | 11, 12 | 12, 11 => 12
  | 14, 14 => 24
  | 14, 15 | 15, 14 => -132
  | 15, 15 => 3252
  | _, _ => 0

lemma posBasis16_mem_tangent_int :
    ∀ k : Fin 16, ∑ r : Fin 5, ∑ c : Fin 5, C0_A0_5 r c * posBasis16 k r c = 0 := by
  decide

/-- Fast `H * v` matrix-vector product (for instant `decide` of `G_16`). -/
def Hv16 (j : Fin 16) (r1 c1 : Fin 5) : ℤ :=
  ∑ r2 : Fin 5, ∑ c2 : Fin 5, H_A0_5_val r1 c1 r2 c2 * posBasis16 j r2 c2

lemma posBasis16_gram_fast :
    ∀ i j : Fin 16, (∑ r1 : Fin 5, ∑ c1 : Fin 5, posBasis16 i r1 c1 * Hv16 j r1 c1) = gram16Expected i j := by
  decide

lemma posBasis16_gram_eq (i j : Fin 16) :
    (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
      H_A0_5_val r1 c1 r2 c2 * posBasis16 i r1 c1 * posBasis16 j r2 c2) =
    gram16Expected i j := by
  rw [← posBasis16_gram_fast i j]
  refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => ?_
  unfold Hv16
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c2 _ => by ring

/-- Helper: expand a sum over `Fin 16` into 16 terms in one step. -/
lemma sum_fin16 (f : Fin 16 → ℝ) :
    ∑ i : Fin 16, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
    (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + 0))))))))))))))) = _
  ring

/-- Explicit 5-block sum-of-squares certificate proving `gram16Expected` is strictly positive definite. -/
lemma gram16Expected_pos_def (x : Fin 16 → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : Fin 16, ∑ j : Fin 16, (gram16Expected i j : ℝ) * x i * x j := by
  have hrow : ∀ i : Fin 16,
      (∑ j : Fin 16, (gram16Expected i j : ℝ) * x i * x j) =
      match i.1 with
      | 0 => (56 * x 0 + 28 * x 1) * x 0
      | 1 => (28 * x 0 + 56 * x 1) * x 1
      | 2 => (30 * x 2 + 10 * x 3 - 10 * x 4) * x 2
      | 3 => (10 * x 2 + 30 * x 3 + 10 * x 4) * x 3
      | 4 => (-10 * x 2 + 10 * x 3 + 30 * x 4) * x 4
      | 5 => (4 * x 5 + 2 * x 6 + 2 * x 7) * x 5
      | 6 => (2 * x 5 + 4 * x 6 + 2 * x 7) * x 6
      | 7 => (2 * x 5 + 2 * x 6 + 4 * x 7) * x 7
      | 8 => (20 * x 8 + 24 * x 9 + 10 * x 10 + 12 * x 11 + 10 * x 12 + 12 * x 13) * x 8
      | 9 => (24 * x 8 + 88 * x 9 + 12 * x 10 + 44 * x 11 + 12 * x 12 + 44 * x 13) * x 9
      | 10 => (10 * x 8 + 12 * x 9 + 20 * x 10 + 24 * x 11 + 10 * x 12 + 12 * x 13) * x 10
      | 11 => (12 * x 8 + 44 * x 9 + 24 * x 10 + 88 * x 11 + 12 * x 12 + 44 * x 13) * x 11
      | 12 => (10 * x 8 + 12 * x 9 + 10 * x 10 + 12 * x 11 + 20 * x 12 + 24 * x 13) * x 12
      | 13 => (12 * x 8 + 44 * x 9 + 12 * x 10 + 44 * x 11 + 24 * x 12 + 88 * x 13) * x 13
      | 14 => (24 * x 14 - 132 * x 15) * x 14
      | _ => (-132 * x 14 + 3252 * x 15) * x 15 := by
    intro i
    rw [sum_fin16]
    fin_cases i
    · change ((56 : ℤ) : ℝ) * x 0 * x 0 + ((28 : ℤ) : ℝ) * x 0 * x 1 + ((0 : ℤ) : ℝ) * x 0 * x 2 + ((0 : ℤ) : ℝ) * x 0 * x 3 + ((0 : ℤ) : ℝ) * x 0 * x 4 + ((0 : ℤ) : ℝ) * x 0 * x 5 + ((0 : ℤ) : ℝ) * x 0 * x 6 + ((0 : ℤ) : ℝ) * x 0 * x 7 + ((0 : ℤ) : ℝ) * x 0 * x 8 + ((0 : ℤ) : ℝ) * x 0 * x 9 + ((0 : ℤ) : ℝ) * x 0 * x 10 + ((0 : ℤ) : ℝ) * x 0 * x 11 + ((0 : ℤ) : ℝ) * x 0 * x 12 + ((0 : ℤ) : ℝ) * x 0 * x 13 + ((0 : ℤ) : ℝ) * x 0 * x 14 + ((0 : ℤ) : ℝ) * x 0 * x 15 = _; norm_num; ring
    · change ((28 : ℤ) : ℝ) * x 1 * x 0 + ((56 : ℤ) : ℝ) * x 1 * x 1 + ((0 : ℤ) : ℝ) * x 1 * x 2 + ((0 : ℤ) : ℝ) * x 1 * x 3 + ((0 : ℤ) : ℝ) * x 1 * x 4 + ((0 : ℤ) : ℝ) * x 1 * x 5 + ((0 : ℤ) : ℝ) * x 1 * x 6 + ((0 : ℤ) : ℝ) * x 1 * x 7 + ((0 : ℤ) : ℝ) * x 1 * x 8 + ((0 : ℤ) : ℝ) * x 1 * x 9 + ((0 : ℤ) : ℝ) * x 1 * x 10 + ((0 : ℤ) : ℝ) * x 1 * x 11 + ((0 : ℤ) : ℝ) * x 1 * x 12 + ((0 : ℤ) : ℝ) * x 1 * x 13 + ((0 : ℤ) : ℝ) * x 1 * x 14 + ((0 : ℤ) : ℝ) * x 1 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 2 * x 0 + ((0 : ℤ) : ℝ) * x 2 * x 1 + ((30 : ℤ) : ℝ) * x 2 * x 2 + ((10 : ℤ) : ℝ) * x 2 * x 3 + ((-10 : ℤ) : ℝ) * x 2 * x 4 + ((0 : ℤ) : ℝ) * x 2 * x 5 + ((0 : ℤ) : ℝ) * x 2 * x 6 + ((0 : ℤ) : ℝ) * x 2 * x 7 + ((0 : ℤ) : ℝ) * x 2 * x 8 + ((0 : ℤ) : ℝ) * x 2 * x 9 + ((0 : ℤ) : ℝ) * x 2 * x 10 + ((0 : ℤ) : ℝ) * x 2 * x 11 + ((0 : ℤ) : ℝ) * x 2 * x 12 + ((0 : ℤ) : ℝ) * x 2 * x 13 + ((0 : ℤ) : ℝ) * x 2 * x 14 + ((0 : ℤ) : ℝ) * x 2 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 3 * x 0 + ((0 : ℤ) : ℝ) * x 3 * x 1 + ((10 : ℤ) : ℝ) * x 3 * x 2 + ((30 : ℤ) : ℝ) * x 3 * x 3 + ((10 : ℤ) : ℝ) * x 3 * x 4 + ((0 : ℤ) : ℝ) * x 3 * x 5 + ((0 : ℤ) : ℝ) * x 3 * x 6 + ((0 : ℤ) : ℝ) * x 3 * x 7 + ((0 : ℤ) : ℝ) * x 3 * x 8 + ((0 : ℤ) : ℝ) * x 3 * x 9 + ((0 : ℤ) : ℝ) * x 3 * x 10 + ((0 : ℤ) : ℝ) * x 3 * x 11 + ((0 : ℤ) : ℝ) * x 3 * x 12 + ((0 : ℤ) : ℝ) * x 3 * x 13 + ((0 : ℤ) : ℝ) * x 3 * x 14 + ((0 : ℤ) : ℝ) * x 3 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 4 * x 0 + ((0 : ℤ) : ℝ) * x 4 * x 1 + ((-10 : ℤ) : ℝ) * x 4 * x 2 + ((10 : ℤ) : ℝ) * x 4 * x 3 + ((30 : ℤ) : ℝ) * x 4 * x 4 + ((0 : ℤ) : ℝ) * x 4 * x 5 + ((0 : ℤ) : ℝ) * x 4 * x 6 + ((0 : ℤ) : ℝ) * x 4 * x 7 + ((0 : ℤ) : ℝ) * x 4 * x 8 + ((0 : ℤ) : ℝ) * x 4 * x 9 + ((0 : ℤ) : ℝ) * x 4 * x 10 + ((0 : ℤ) : ℝ) * x 4 * x 11 + ((0 : ℤ) : ℝ) * x 4 * x 12 + ((0 : ℤ) : ℝ) * x 4 * x 13 + ((0 : ℤ) : ℝ) * x 4 * x 14 + ((0 : ℤ) : ℝ) * x 4 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 5 * x 0 + ((0 : ℤ) : ℝ) * x 5 * x 1 + ((0 : ℤ) : ℝ) * x 5 * x 2 + ((0 : ℤ) : ℝ) * x 5 * x 3 + ((0 : ℤ) : ℝ) * x 5 * x 4 + ((4 : ℤ) : ℝ) * x 5 * x 5 + ((2 : ℤ) : ℝ) * x 5 * x 6 + ((2 : ℤ) : ℝ) * x 5 * x 7 + ((0 : ℤ) : ℝ) * x 5 * x 8 + ((0 : ℤ) : ℝ) * x 5 * x 9 + ((0 : ℤ) : ℝ) * x 5 * x 10 + ((0 : ℤ) : ℝ) * x 5 * x 11 + ((0 : ℤ) : ℝ) * x 5 * x 12 + ((0 : ℤ) : ℝ) * x 5 * x 13 + ((0 : ℤ) : ℝ) * x 5 * x 14 + ((0 : ℤ) : ℝ) * x 5 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 6 * x 0 + ((0 : ℤ) : ℝ) * x 6 * x 1 + ((0 : ℤ) : ℝ) * x 6 * x 2 + ((0 : ℤ) : ℝ) * x 6 * x 3 + ((0 : ℤ) : ℝ) * x 6 * x 4 + ((2 : ℤ) : ℝ) * x 6 * x 5 + ((4 : ℤ) : ℝ) * x 6 * x 6 + ((2 : ℤ) : ℝ) * x 6 * x 7 + ((0 : ℤ) : ℝ) * x 6 * x 8 + ((0 : ℤ) : ℝ) * x 6 * x 9 + ((0 : ℤ) : ℝ) * x 6 * x 10 + ((0 : ℤ) : ℝ) * x 6 * x 11 + ((0 : ℤ) : ℝ) * x 6 * x 12 + ((0 : ℤ) : ℝ) * x 6 * x 13 + ((0 : ℤ) : ℝ) * x 6 * x 14 + ((0 : ℤ) : ℝ) * x 6 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 7 * x 0 + ((0 : ℤ) : ℝ) * x 7 * x 1 + ((0 : ℤ) : ℝ) * x 7 * x 2 + ((0 : ℤ) : ℝ) * x 7 * x 3 + ((0 : ℤ) : ℝ) * x 7 * x 4 + ((2 : ℤ) : ℝ) * x 7 * x 5 + ((2 : ℤ) : ℝ) * x 7 * x 6 + ((4 : ℤ) : ℝ) * x 7 * x 7 + ((0 : ℤ) : ℝ) * x 7 * x 8 + ((0 : ℤ) : ℝ) * x 7 * x 9 + ((0 : ℤ) : ℝ) * x 7 * x 10 + ((0 : ℤ) : ℝ) * x 7 * x 11 + ((0 : ℤ) : ℝ) * x 7 * x 12 + ((0 : ℤ) : ℝ) * x 7 * x 13 + ((0 : ℤ) : ℝ) * x 7 * x 14 + ((0 : ℤ) : ℝ) * x 7 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 8 * x 0 + ((0 : ℤ) : ℝ) * x 8 * x 1 + ((0 : ℤ) : ℝ) * x 8 * x 2 + ((0 : ℤ) : ℝ) * x 8 * x 3 + ((0 : ℤ) : ℝ) * x 8 * x 4 + ((0 : ℤ) : ℝ) * x 8 * x 5 + ((0 : ℤ) : ℝ) * x 8 * x 6 + ((0 : ℤ) : ℝ) * x 8 * x 7 + ((20 : ℤ) : ℝ) * x 8 * x 8 + ((24 : ℤ) : ℝ) * x 8 * x 9 + ((10 : ℤ) : ℝ) * x 8 * x 10 + ((12 : ℤ) : ℝ) * x 8 * x 11 + ((10 : ℤ) : ℝ) * x 8 * x 12 + ((12 : ℤ) : ℝ) * x 8 * x 13 + ((0 : ℤ) : ℝ) * x 8 * x 14 + ((0 : ℤ) : ℝ) * x 8 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 9 * x 0 + ((0 : ℤ) : ℝ) * x 9 * x 1 + ((0 : ℤ) : ℝ) * x 9 * x 2 + ((0 : ℤ) : ℝ) * x 9 * x 3 + ((0 : ℤ) : ℝ) * x 9 * x 4 + ((0 : ℤ) : ℝ) * x 9 * x 5 + ((0 : ℤ) : ℝ) * x 9 * x 6 + ((0 : ℤ) : ℝ) * x 9 * x 7 + ((24 : ℤ) : ℝ) * x 9 * x 8 + ((88 : ℤ) : ℝ) * x 9 * x 9 + ((12 : ℤ) : ℝ) * x 9 * x 10 + ((44 : ℤ) : ℝ) * x 9 * x 11 + ((12 : ℤ) : ℝ) * x 9 * x 12 + ((44 : ℤ) : ℝ) * x 9 * x 13 + ((0 : ℤ) : ℝ) * x 9 * x 14 + ((0 : ℤ) : ℝ) * x 9 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 10 * x 0 + ((0 : ℤ) : ℝ) * x 10 * x 1 + ((0 : ℤ) : ℝ) * x 10 * x 2 + ((0 : ℤ) : ℝ) * x 10 * x 3 + ((0 : ℤ) : ℝ) * x 10 * x 4 + ((0 : ℤ) : ℝ) * x 10 * x 5 + ((0 : ℤ) : ℝ) * x 10 * x 6 + ((0 : ℤ) : ℝ) * x 10 * x 7 + ((10 : ℤ) : ℝ) * x 10 * x 8 + ((12 : ℤ) : ℝ) * x 10 * x 9 + ((20 : ℤ) : ℝ) * x 10 * x 10 + ((24 : ℤ) : ℝ) * x 10 * x 11 + ((10 : ℤ) : ℝ) * x 10 * x 12 + ((12 : ℤ) : ℝ) * x 10 * x 13 + ((0 : ℤ) : ℝ) * x 10 * x 14 + ((0 : ℤ) : ℝ) * x 10 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 11 * x 0 + ((0 : ℤ) : ℝ) * x 11 * x 1 + ((0 : ℤ) : ℝ) * x 11 * x 2 + ((0 : ℤ) : ℝ) * x 11 * x 3 + ((0 : ℤ) : ℝ) * x 11 * x 4 + ((0 : ℤ) : ℝ) * x 11 * x 5 + ((0 : ℤ) : ℝ) * x 11 * x 6 + ((0 : ℤ) : ℝ) * x 11 * x 7 + ((12 : ℤ) : ℝ) * x 11 * x 8 + ((44 : ℤ) : ℝ) * x 11 * x 9 + ((24 : ℤ) : ℝ) * x 11 * x 10 + ((88 : ℤ) : ℝ) * x 11 * x 11 + ((12 : ℤ) : ℝ) * x 11 * x 12 + ((44 : ℤ) : ℝ) * x 11 * x 13 + ((0 : ℤ) : ℝ) * x 11 * x 14 + ((0 : ℤ) : ℝ) * x 11 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 12 * x 0 + ((0 : ℤ) : ℝ) * x 12 * x 1 + ((0 : ℤ) : ℝ) * x 12 * x 2 + ((0 : ℤ) : ℝ) * x 12 * x 3 + ((0 : ℤ) : ℝ) * x 12 * x 4 + ((0 : ℤ) : ℝ) * x 12 * x 5 + ((0 : ℤ) : ℝ) * x 12 * x 6 + ((0 : ℤ) : ℝ) * x 12 * x 7 + ((10 : ℤ) : ℝ) * x 12 * x 8 + ((12 : ℤ) : ℝ) * x 12 * x 9 + ((10 : ℤ) : ℝ) * x 12 * x 10 + ((12 : ℤ) : ℝ) * x 12 * x 11 + ((20 : ℤ) : ℝ) * x 12 * x 12 + ((24 : ℤ) : ℝ) * x 12 * x 13 + ((0 : ℤ) : ℝ) * x 12 * x 14 + ((0 : ℤ) : ℝ) * x 12 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 13 * x 0 + ((0 : ℤ) : ℝ) * x 13 * x 1 + ((0 : ℤ) : ℝ) * x 13 * x 2 + ((0 : ℤ) : ℝ) * x 13 * x 3 + ((0 : ℤ) : ℝ) * x 13 * x 4 + ((0 : ℤ) : ℝ) * x 13 * x 5 + ((0 : ℤ) : ℝ) * x 13 * x 6 + ((0 : ℤ) : ℝ) * x 13 * x 7 + ((12 : ℤ) : ℝ) * x 13 * x 8 + ((44 : ℤ) : ℝ) * x 13 * x 9 + ((12 : ℤ) : ℝ) * x 13 * x 10 + ((44 : ℤ) : ℝ) * x 13 * x 11 + ((24 : ℤ) : ℝ) * x 13 * x 12 + ((88 : ℤ) : ℝ) * x 13 * x 13 + ((0 : ℤ) : ℝ) * x 13 * x 14 + ((0 : ℤ) : ℝ) * x 13 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 14 * x 0 + ((0 : ℤ) : ℝ) * x 14 * x 1 + ((0 : ℤ) : ℝ) * x 14 * x 2 + ((0 : ℤ) : ℝ) * x 14 * x 3 + ((0 : ℤ) : ℝ) * x 14 * x 4 + ((0 : ℤ) : ℝ) * x 14 * x 5 + ((0 : ℤ) : ℝ) * x 14 * x 6 + ((0 : ℤ) : ℝ) * x 14 * x 7 + ((0 : ℤ) : ℝ) * x 14 * x 8 + ((0 : ℤ) : ℝ) * x 14 * x 9 + ((0 : ℤ) : ℝ) * x 14 * x 10 + ((0 : ℤ) : ℝ) * x 14 * x 11 + ((0 : ℤ) : ℝ) * x 14 * x 12 + ((0 : ℤ) : ℝ) * x 14 * x 13 + ((24 : ℤ) : ℝ) * x 14 * x 14 + ((-132 : ℤ) : ℝ) * x 14 * x 15 = _; norm_num; ring
    · change ((0 : ℤ) : ℝ) * x 15 * x 0 + ((0 : ℤ) : ℝ) * x 15 * x 1 + ((0 : ℤ) : ℝ) * x 15 * x 2 + ((0 : ℤ) : ℝ) * x 15 * x 3 + ((0 : ℤ) : ℝ) * x 15 * x 4 + ((0 : ℤ) : ℝ) * x 15 * x 5 + ((0 : ℤ) : ℝ) * x 15 * x 6 + ((0 : ℤ) : ℝ) * x 15 * x 7 + ((0 : ℤ) : ℝ) * x 15 * x 8 + ((0 : ℤ) : ℝ) * x 15 * x 9 + ((0 : ℤ) : ℝ) * x 15 * x 10 + ((0 : ℤ) : ℝ) * x 15 * x 11 + ((0 : ℤ) : ℝ) * x 15 * x 12 + ((0 : ℤ) : ℝ) * x 15 * x 13 + ((-132 : ℤ) : ℝ) * x 15 * x 14 + ((3252 : ℤ) : ℝ) * x 15 * x 15 = _; norm_num; ring
  simp_rw [hrow]
  rw [sum_fin16]
  have hform :
      ((56 * x 0 + 28 * x 1) * x 0 + (28 * x 0 + 56 * x 1) * x 1 +
       (30 * x 2 + 10 * x 3 - 10 * x 4) * x 2 + (10 * x 2 + 30 * x 3 + 10 * x 4) * x 3 +
       (-10 * x 2 + 10 * x 3 + 30 * x 4) * x 4 +
       (4 * x 5 + 2 * x 6 + 2 * x 7) * x 5 + (2 * x 5 + 4 * x 6 + 2 * x 7) * x 6 +
       (2 * x 5 + 2 * x 6 + 4 * x 7) * x 7 +
       (20 * x 8 + 24 * x 9 + 10 * x 10 + 12 * x 11 + 10 * x 12 + 12 * x 13) * x 8 +
       (24 * x 8 + 88 * x 9 + 12 * x 10 + 44 * x 11 + 12 * x 12 + 44 * x 13) * x 9 +
       (10 * x 8 + 12 * x 9 + 20 * x 10 + 24 * x 11 + 10 * x 12 + 12 * x 13) * x 10 +
       (12 * x 8 + 44 * x 9 + 24 * x 10 + 88 * x 11 + 12 * x 12 + 44 * x 13) * x 11 +
       (10 * x 8 + 12 * x 9 + 10 * x 10 + 12 * x 11 + 20 * x 12 + 24 * x 13) * x 12 +
       (12 * x 8 + 44 * x 9 + 12 * x 10 + 44 * x 11 + 24 * x 12 + 88 * x 13) * x 13 +
       (24 * x 14 - 132 * x 15) * x 14 + (-132 * x 14 + 3252 * x 15) * x 15) =
      (28 * (x 0 + x 1) ^ 2 + 28 * (x 0) ^ 2 + 28 * (x 1) ^ 2) +
      (10 * (x 2 + x 3) ^ 2 + 10 * (x 3 + x 4) ^ 2 + 10 * (x 2 - x 4) ^ 2 +
       10 * (x 2) ^ 2 + 10 * (x 3) ^ 2 + 10 * (x 4) ^ 2) +
      (2 * (x 5 + x 6 + x 7) ^ 2 + 2 * (x 5) ^ 2 + 2 * (x 6) ^ 2 + 2 * (x 7) ^ 2) +
      ((2 * (2 * (x 8 + x 10 + x 12) + 3 * (x 9 + x 11 + x 13)) ^ 2 +
        2 * (x 8 + x 10 + x 12) ^ 2 + 26 * (x 9 + x 11 + x 13) ^ 2) +
       (2 * (2 * x 8 + 3 * x 9) ^ 2 + 2 * (x 8) ^ 2 + 26 * (x 9) ^ 2) +
       (2 * (2 * x 10 + 3 * x 11) ^ 2 + 2 * (x 10) ^ 2 + 26 * (x 11) ^ 2) +
       (2 * (2 * x 12 + 3 * x 13) ^ 2 + 2 * (x 12) ^ 2 + 26 * (x 13) ^ 2)) +
      (6 * (2 * x 14 - 11 * x 15) ^ 2 + 2526 * (x 15) ^ 2) := by
    ring
  change 0 <
    (56 * x 0 + 28 * x 1) * x 0 + (28 * x 0 + 56 * x 1) * x 1 +
    (30 * x 2 + 10 * x 3 - 10 * x 4) * x 2 +
    (10 * x 2 + 30 * x 3 + 10 * x 4) * x 3 +
    (-10 * x 2 + 10 * x 3 + 30 * x 4) * x 4 +
    (4 * x 5 + 2 * x 6 + 2 * x 7) * x 5 +
    (2 * x 5 + 4 * x 6 + 2 * x 7) * x 6 +
    (2 * x 5 + 2 * x 6 + 4 * x 7) * x 7 +
    (20 * x 8 + 24 * x 9 + 10 * x 10 + 12 * x 11 + 10 * x 12 + 12 * x 13) * x 8 +
    (24 * x 8 + 88 * x 9 + 12 * x 10 + 44 * x 11 + 12 * x 12 + 44 * x 13) * x 9 +
    (10 * x 8 + 12 * x 9 + 20 * x 10 + 24 * x 11 + 10 * x 12 + 12 * x 13) * x 10 +
    (12 * x 8 + 44 * x 9 + 24 * x 10 + 88 * x 11 + 12 * x 12 + 44 * x 13) * x 11 +
    (10 * x 8 + 12 * x 9 + 10 * x 10 + 12 * x 11 + 20 * x 12 + 24 * x 13) * x 12 +
    (12 * x 8 + 44 * x 9 + 12 * x 10 + 44 * x 11 + 24 * x 12 + 88 * x 13) * x 13 +
    (24 * x 14 - 132 * x 15) * x 14 +
    (-132 * x 14 + 3252 * x 15) * x 15
  rw [hform]
  by_contra hle
  push Not at hle
  have hdiag :
      28 * (x 0) ^ 2 + 28 * (x 1) ^ 2 +
      10 * (x 2) ^ 2 + 10 * (x 3) ^ 2 + 10 * (x 4) ^ 2 +
      2 * (x 5) ^ 2 + 2 * (x 6) ^ 2 + 2 * (x 7) ^ 2 +
      2 * (x 8) ^ 2 + 26 * (x 9) ^ 2 + 2 * (x 10) ^ 2 + 26 * (x 11) ^ 2 +
      2 * (x 12) ^ 2 + 26 * (x 13) ^ 2 +
      6 * (2 * x 14 - 11 * x 15) ^ 2 + 2526 * (x 15) ^ 2 ≤ 0 := by
    have hc1 : 0 ≤ 28 * (x 0 + x 1) ^ 2 := by positivity
    have hc2 : 0 ≤ 10 * (x 2 + x 3) ^ 2 + 10 * (x 3 + x 4) ^ 2 + 10 * (x 2 - x 4) ^ 2 := by positivity
    have hc3 : 0 ≤ 2 * (x 5 + x 6 + x 7) ^ 2 := by positivity
    have hc4 : 0 ≤ 2 * (2 * (x 8 + x 10 + x 12) + 3 * (x 9 + x 11 + x 13)) ^ 2 +
        2 * (x 8 + x 10 + x 12) ^ 2 + 26 * (x 9 + x 11 + x 13) ^ 2 +
        2 * (2 * x 8 + 3 * x 9) ^ 2 + 2 * (2 * x 10 + 3 * x 11) ^ 2 +
        2 * (2 * x 12 + 3 * x 13) ^ 2 := by positivity
    linarith
  have hs0 := sq_nonneg (x 0); have hs1 := sq_nonneg (x 1)
  have hs2 := sq_nonneg (x 2); have hs3 := sq_nonneg (x 3); have hs4 := sq_nonneg (x 4)
  have hs5 := sq_nonneg (x 5); have hs6 := sq_nonneg (x 6); have hs7 := sq_nonneg (x 7)
  have hs8 := sq_nonneg (x 8); have hs9 := sq_nonneg (x 9); have hs10 := sq_nonneg (x 10)
  have hs11 := sq_nonneg (x 11); have hs12 := sq_nonneg (x 12); have hs13 := sq_nonneg (x 13)
  have hs14 := sq_nonneg (2 * x 14 - 11 * x 15); have hs15 := sq_nonneg (x 15)
  have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2 : x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h4 : x 4 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h5 : x 5 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h6 : x 6 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h7 : x 7 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h8 : x 8 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h9 : x 9 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h10 : x 10 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h11 : x 11 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h12 : x 12 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h13 : x 13 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h15 : x 15 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h14' : 2 * x 14 - 11 * x 15 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h14 : x 14 = 0 := by linarith
  apply hx
  funext k
  fin_cases k <;> assumption

/-- Linear map `ℝ^16 → tangentA0_5` sending `x ↦ ∑ k, x k • posBasis16 k`. -/
def posSubspaceMap : (Fin 16 → ℝ) →ₗ[ℝ] tangentA0_5 where
  toFun x :=
    ⟨Matrix.of (fun r c => ∑ k : Fin 16, x k * (posBasis16 k r c : ℝ)), by
      change ∑ r : Fin 5, ∑ c : Fin 5,
        (C0_A0_5 r c : ℝ) * (∑ k : Fin 16, x k * (posBasis16 k r c : ℝ)) = 0
      calc ∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (∑ k : Fin 16, x k * (posBasis16 k r c : ℝ))
          = ∑ k : Fin 16, x k * (∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (posBasis16 k r c : ℝ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext c
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hk : (∑ r : Fin 5, ∑ c : Fin 5, C0_A0_5 r c * posBasis16 k r c : ℤ) = 0 :=
              posBasis16_mem_tangent_int k
            have hkR : (∑ r : Fin 5, ∑ c : Fin 5, (C0_A0_5 r c : ℝ) * (posBasis16 k r c : ℝ)) = 0 := by
              exact_mod_cast hk
            rw [hkR, mul_zero]⟩
  map_add' x y := by
    apply Subtype.ext; ext r c
    change (∑ k : Fin 16, (x k + y k) * (posBasis16 k r c : ℝ)) =
      (∑ k : Fin 16, x k * (posBasis16 k r c : ℝ)) + (∑ k : Fin 16, y k * (posBasis16 k r c : ℝ))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  map_smul' a x := by
    apply Subtype.ext; ext r c
    change (∑ k : Fin 16, (a * x k) * (posBasis16 k r c : ℝ)) =
      a * (∑ k : Fin 16, x k * (posBasis16 k r c : ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

lemma quadA0_5_posSubspaceMap (x : Fin 16 → ℝ) :
    quadA0_5 (posSubspaceMap x).1 =
      ∑ i : Fin 16, ∑ j : Fin 16, (gram16Expected i j : ℝ) * x i * x j := by
  unfold quadA0_5
  have hstep :
      (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
        (H_A0_5_val r1 c1 r2 c2 : ℝ) *
          (∑ i : Fin 16, x i * (posBasis16 i r1 c1 : ℝ)) *
          (∑ j : Fin 16, x j * (posBasis16 j r2 c2 : ℝ))) =
      ∑ i : Fin 16, ∑ j : Fin 16,
        (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
          (H_A0_5_val r1 c1 r2 c2 : ℝ) * (posBasis16 i r1 c1 : ℝ) * (posBasis16 j r2 c2 : ℝ)) *
        x i * x j := by
    have hinner : ∀ r1 c1 r2 c2 : Fin 5,
        (H_A0_5_val r1 c1 r2 c2 : ℝ) *
          (∑ i : Fin 16, x i * (posBasis16 i r1 c1 : ℝ)) *
          (∑ j : Fin 16, x j * (posBasis16 j r2 c2 : ℝ)) =
        ∑ i : Fin 16, ∑ j : Fin 16,
          (H_A0_5_val r1 c1 r2 c2 : ℝ) * (posBasis16 i r1 c1 : ℝ) * (posBasis16 j r2 c2 : ℝ) * x i * x j := by
      intro r1 c1 r2 c2
      rw [Finset.mul_sum]
      have h1 : ∀ j : Fin 16,
          (H_A0_5_val r1 c1 r2 c2 : ℝ) * (∑ i : Fin 16, x i * (posBasis16 i r1 c1 : ℝ)) *
            (x j * (posBasis16 j r2 c2 : ℝ)) =
          ∑ i : Fin 16, (H_A0_5_val r1 c1 r2 c2 : ℝ) * (posBasis16 i r1 c1 : ℝ) *
            (posBasis16 j r2 c2 : ℝ) * x i * x j := by
        intro j
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
    simp_rw [hinner]
    have hre : ∀ (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 16 → Fin 16 → ℝ),
        (∑ r1, ∑ c1, ∑ r2, ∑ c2, ∑ i, ∑ j, f r1 c1 r2 c2 i j) =
        ∑ i, ∑ j, ∑ r1, ∑ c1, ∑ r2, ∑ c2, f r1 c1 r2 c2 i j := by
      intro f
      trans (∑ r1, ∑ c1, ∑ r2, ∑ i, ∑ j, ∑ c2, f r1 c1 r2 c2 i j)
      · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ =>
          Finset.sum_congr rfl fun r2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      trans (∑ r1, ∑ c1, ∑ i, ∑ j, ∑ r2, ∑ c2, f r1 c1 r2 c2 i j)
      · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun c1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      trans (∑ r1, ∑ i, ∑ j, ∑ c1, ∑ r2, ∑ c2, f r1 c1 r2 c2 i j)
      · refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hre]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_mul]
  change (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
    (H_A0_5_val r1 c1 r2 c2 : ℝ) *
      (∑ i : Fin 16, x i * (posBasis16 i r1 c1 : ℝ)) *
      (∑ j : Fin 16, x j * (posBasis16 j r2 c2 : ℝ))) = _
  rw [hstep]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
      H_A0_5_val r1 c1 r2 c2 * posBasis16 i r1 c1 * posBasis16 j r2 c2 : ℤ) = gram16Expected i j :=
    posBasis16_gram_eq i j
  have hijR : (∑ r1 : Fin 5, ∑ c1 : Fin 5, ∑ r2 : Fin 5, ∑ c2 : Fin 5,
      (H_A0_5_val r1 c1 r2 c2 : ℝ) * (posBasis16 i r1 c1 : ℝ) * (posBasis16 j r2 c2 : ℝ)) =
      (gram16Expected i j : ℝ) := by
    exact_mod_cast hij
  rw [hijR]

/-- **Proposition 5.6 (Part 2)**: Over `ℝ`, every linear subspace `W ⊆ H_1(A_0^(5))` that is
    totally isotropic for `Q_{A_0^(5)}` satisfies `dim_ℝ W ≤ 8` (and hence `< 10`). -/
theorem prop_real_hessian_A0_5
    (W : Submodule ℝ (Matrix (Fin 5) (Fin 5) ℝ))
    (hW_sub : W ≤ tangentA0_5)
    (hW_iso : ∀ X ∈ W, quadA0_5 X = 0) :
    Module.finrank ℝ W ≤ 8 := by
  let Vpos : Submodule ℝ tangentA0_5 := LinearMap.range posSubspaceMap
  have hinj : Function.Injective posSubspaceMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hpos : 0 < quadA0_5 (posSubspaceMap x).1 := by
      rw [quadA0_5_posSubspaceMap]
      exact gram16Expected_pos_def x hne
    have hzero : quadA0_5 (posSubspaceMap x).1 = 0 := by
      rw [hx]; simp [quadA0_5]
    linarith
  have hdimV : Module.finrank ℝ Vpos = 16 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  let W' : Submodule ℝ tangentA0_5 := W.comap tangentA0_5.subtype
  have hdimW' : Module.finrank ℝ W' = Module.finrank ℝ W := by
    have hmap : W'.map tangentA0_5.subtype = W := by
      rw [Submodule.map_comap_eq_of_le]
      simpa [Submodule.range_subtype] using hW_sub
    rw [← hmap]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective tangentA0_5.subtype (Submodule.subtype_injective _) W')
  have hdisj : W' ⊓ Vpos = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hvW, x, rfl⟩
    change posSubspaceMap x = 0
    by_cases hx : x = 0
    · simp [hx]
    · exfalso
      have hpos : 0 < quadA0_5 (posSubspaceMap x).1 := by
        rw [quadA0_5_posSubspaceMap]
        exact gram16Expected_pos_def x hx
      have hzero : quadA0_5 (posSubspaceMap x).1 = 0 := hW_iso _ hvW
      linarith
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq W' Vpos
  rw [hdisj, finrank_bot, add_zero, hdimW', hdimV] at hadd
  have hle : Module.finrank ℝ (↥(W' ⊔ Vpos)) ≤ 24 := by
    calc Module.finrank ℝ (↥(W' ⊔ Vpos)) ≤ Module.finrank ℝ tangentA0_5 := Submodule.finrank_le _
      _ = 24 := finrank_tangentA0_5
  omega

/-! ## Part 3: Explicit 18-Entry `ℤ[√2]/(4)` Flat 10-Dim Slice & Mod-`4√2` Obstruction -/

/-- Pure computable representation of `ℤ[√2]/(4)` as `(a, b) ∈ Fin 4 × Fin 4` (`a + b√2 mod 4`). -/
abbrev ZSqrt2Mod4 := Nat × Nat
/-- Pure computable representation of `ℤ[√2]/(4√2)` as `(a, b) ∈ Fin 8 × Fin 4` (`a + b√2 mod 4√2`). -/
abbrev ZSqrt2ModPi5 := Nat × Nat

def addMod4 (x y : ZSqrt2Mod4) : ZSqrt2Mod4 :=
  ((x.1 + y.1) % 4, (x.2 + y.2) % 4)
def mulMod4 (x y : ZSqrt2Mod4) : ZSqrt2Mod4 :=
  ((x.1 * y.1 + 2 * x.2 * y.2) % 4, (x.1 * y.2 + x.2 * y.1) % 4)
def isZeroMod4 (x : ZSqrt2Mod4) : Bool := x.1 == 0 && x.2 == 0

def addPi5 (x y : ZSqrt2ModPi5) : ZSqrt2ModPi5 :=
  ((x.1 + y.1) % 8, (x.2 + y.2) % 4)
def mulPi5 (x y : ZSqrt2ModPi5) : ZSqrt2ModPi5 :=
  ((x.1 * y.1 + 2 * x.2 * y.2) % 8, (x.1 * y.2 + x.2 * y.1) % 4)

/-- Compact exact monomial encoding in 10 variables (`0..9`) via base-8 exponents (`8^e`).
    Since every matrix product here has total degree `≤ 5 < 8`, exponent addition never carries
    between digits, so `Nat` addition is strictly isomorphic to monomial multiplication. -/
abbrev Mon10 := Nat

def monVar (e : Nat) : Mon10 := 1 <<< (3 * e)

/-- Pure structural-recursion sorted-list insertion for `ℤ[√2]/(4)` polynomials. -/
def spInsert4 (m : Mon10) (c : ZSqrt2Mod4) :
    List (Mon10 × ZSqrt2Mod4) → List (Mon10 × ZSqrt2Mod4)
  | [] => match isZeroMod4 c with | true => [] | false => [(m, c)]
  | (m2, c2) :: r2 =>
      match Nat.beq m m2 with
      | true =>
          let s := addMod4 c c2
          match isZeroMod4 s with | true => r2 | false => (m2, s) :: r2
      | false =>
          match Nat.blt m m2 with
          | true => match isZeroMod4 c with | true => (m2, c2) :: r2 | false => (m, c) :: (m2, c2) :: r2
          | false => (m2, c2) :: spInsert4 m c r2

def spAdd4 (p1 p2 : List (Mon10 × ZSqrt2Mod4)) : List (Mon10 × ZSqrt2Mod4) :=
  p1.foldl (fun acc x => spInsert4 x.1 x.2 acc) p2

def spMul4 (p1 p2 : List (Mon10 × ZSqrt2Mod4)) : List (Mon10 × ZSqrt2Mod4) :=
  p1.foldl (fun acc (m1, c1) =>
    p2.foldl (fun acc2 (m2, c2) =>
      let c := mulMod4 c1 c2
      if isZeroMod4 c then acc2 else spInsert4 (m1 + m2) c acc2) acc) []

/-- Pure structural-recursion sorted-list XOR insertion for `𝔽_2` polynomials. -/
def spInsertF2 (m : Mon10) : List Mon10 → List Mon10
  | [] => [m]
  | m2 :: r2 =>
      match Nat.beq m m2 with
      | true => r2
      | false =>
          match Nat.blt m m2 with
          | true => m :: m2 :: r2
          | false => m2 :: spInsertF2 m r2

def spXorF2 (p1 p2 : List Mon10) : List Mon10 :=
  p1.foldl (fun acc m => spInsertF2 m acc) p2

def spMulF2 (p1 p2 : List Mon10) : List Mon10 :=
  p1.foldl (fun acc m1 =>
    p2.foldl (fun acc2 m2 => spInsertF2 (m1 + m2) acc2) acc) []

/-- The explicit flag matrix `P ∈ GL_5(ℤ)` (`det P = -1`) and its exact inverse `P⁻¹`. -/
def P_e2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     1, 0, 0, 0, 1;
     0, 0, 0, 1, 0]

def Pinv_e2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![ 1,  0, 0, 0, 0;
      0,  1, 0, 0, 0;
      0, -1, 1, 0, 0;
      0,  0, 0, 0, 1;
     -1,  0, 0, 1, 0]

lemma P_e2_mul_Pinv_e2 : P_e2 * Pinv_e2 = 1 := by decide

def A0_5_nat (r c : Nat) : Nat := if r == c && r < 4 then 0 else 1

def P_e2_mod8 (r c : Nat) : Nat :=
  match r, c with
  | 0, 0 | 1, 1 | 2, 1 | 2, 2 | 3, 0 | 3, 4 | 4, 3 => 1
  | _, _ => 0

def Pinv_e2_mod8 (r c : Nat) : Nat :=
  match r, c with
  | 0, 0 | 1, 1 | 2, 2 | 3, 4 | 4, 3 => 1
  | 2, 1 | 4, 0 => 7
  | _, _ => 0

def edgeOfNat (e : Nat) : Nat × Nat :=
  match e with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)

def innerSlicePi5 (e r c : Nat) : ZSqrt2ModPi5 :=
  let u := if edgeOfNat e == (r, c) then 1 else 0
  let y1 :=
    if ((e == 3 || e == 8) && ((r == 0 && c == 0) || (r == 4 && c == 4))) ||
       (e == 9 && ((r == 2 && c == 2) || (r == 3 && c == 3))) then 1 else 0
  let y2 :=
    if (e == 4 && ((r == 2 && c == 1) || (r == 3 && c == 1) || (r == 3 && c == 2))) ||
       (e == 5 && r == 2 && c == 1) || (e == 7 && r == 0 && c == 0) then 2 else 0
  let y3 :=
    if ((e == 3 || e == 8) && ((r == 0 && c == 0) || (r == 3 && c == 2))) ||
       ((e == 4 || e == 5 || e == 7) && r == 4 && c == 3) then 2 else 0
  ((u + y2) % 8, (y1 + y3) % 4)

def AP_e2_mod8 (i j : Nat) : Nat :=
  ([0, 1, 2, 3, 4].foldl (fun acc k => acc + A0_5_nat i k * P_e2_mod8 k j) 0) % 8

/-- Pure structural-recursion permutation generator (with parity flag `isOdd`). -/
def insertWithParity {α : Type*} (x : α) : List α → Bool → List (List α × Bool)
  | [], b => [([x], b)]
  | y :: ys, b =>
      (x :: y :: ys, b) :: (insertWithParity x ys (!b)).map fun (l, b') => (y :: l, b')

def permsWithParity {α : Type*} : List α → List (List α × Bool)
  | [] => [([], false)]
  | x :: xs => (permsWithParity xs).flatMap fun (l, b) => insertWithParity x l b

/-- Sparse inner matrix `K(t) = I_5 + U(t) + π Y_1(t) + π^2 Y_2(t) + π^3 Y_3(t)` over `ℤ[√2]/(4)`. -/
def K_slice_mod4 (r c : Nat) : List (Mon10 × ZSqrt2Mod4) :=
  let constTerm : List (Mon10 × ZSqrt2Mod4) := if r == c then [(0, (1, 0))] else []
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].foldl (fun acc e =>
    let v := innerSlicePi5 e r c
    let v4 : ZSqrt2Mod4 := (v.1 % 4, v.2 % 4)
    if isZeroMod4 v4 then acc else spInsert4 (monVar e) v4 acc) constTerm

/-- Mod-2 base matrix `M_0(t) = A_0^(5) + A_0^(5) P U(t) P⁻¹ (mod 2)` and first-order
    perturbation `M_1(t) = A_0^(5) P Y_1(t) P⁻¹ (mod 2)`. -/
def M0_mod2 (r c : Nat) : List Mon10 :=
  let c0 : List Mon10 := if A0_5_nat r c == 1 then [0] else []
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].foldl (fun acc e =>
    let (ei, ej) := edgeOfNat e
    if (AP_e2_mod8 r ei * Pinv_e2_mod8 ej c) % 2 == 1 then spInsertF2 (monVar e) acc else acc) c0

def M1_mod2 (r c : Nat) : List Mon10 :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].foldl (fun acc e =>
    let coeff :=
      ([0, 1, 2, 3, 4].foldl (fun a1 k1 =>
        [0, 1, 2, 3, 4].foldl (fun a2 k2 =>
          let y1 := (innerSlicePi5 e k1 k2).2 % 2
          a2 + (AP_e2_mod8 r k1 % 2) * y1 * (Pinv_e2_mod8 k2 c % 2)) a1) 0) % 2
    if coeff == 1 then spInsertF2 (monVar e) acc else acc) []

/-- Exact coefficient of `t_0 = t_{01}` in `per_5(M(t))` over `ℤ[√2]/(4√2)` across all `120` permutations. -/
def M5_coeff_t0 (r c : Nat) : ZSqrt2ModPi5 :=
  [0, 1, 2, 3, 4].foldl (fun a1 k1 =>
    [0, 1, 2, 3, 4].foldl (fun a2 k2 =>
      addPi5 a2 (mulPi5 (mulPi5 (AP_e2_mod8 r k1, 0) (innerSlicePi5 0 k1 k2)) (Pinv_e2_mod8 k2 c, 0))) a1) (0, 0)

def K_slice_mod4_fast (r c : Nat) : List (Mon10 × ZSqrt2Mod4) :=
  match r, c with
  | 0, 0 => [(0, (1, 0)), (512, (0, 3)), (2097152, (2, 0)), (16777216, (0, 3))]
  | 0, 1 => [(1, (1, 0))]
  | 0, 2 => [(8, (1, 0))]
  | 0, 3 => [(64, (1, 0))]
  | 0, 4 => [(512, (1, 0))]
  | 1, 1 => [(0, (1, 0))]
  | 1, 2 => [(4096, (1, 0))]
  | 1, 3 => [(32768, (1, 0))]
  | 1, 4 => [(262144, (1, 0))]
  | 2, 1 => [(4096, (2, 0)), (32768, (2, 0))]
  | 2, 2 => [(0, (1, 0)), (134217728, (0, 1))]
  | 2, 3 => [(2097152, (1, 0))]
  | 2, 4 => [(16777216, (1, 0))]
  | 3, 1 => [(4096, (2, 0))]
  | 3, 2 => [(512, (0, 2)), (4096, (2, 0)), (16777216, (0, 2))]
  | 3, 3 => [(0, (1, 0)), (134217728, (0, 1))]
  | 3, 4 => [(134217728, (1, 0))]
  | 4, 3 => [(4096, (0, 2)), (32768, (0, 2)), (2097152, (0, 2))]
  | 4, 4 => [(0, (1, 0)), (512, (0, 1)), (16777216, (0, 1))]
  | _, _ => []

lemma K_slice_mod4_fast_eq : ∀ r ∈ [0,1,2,3,4], ∀ c ∈ [0,1,2,3,4], K_slice_mod4_fast r c = K_slice_mod4 r c := by decide

def M0_mod2_fast (r c : Nat) : List Mon10 :=
  match r, c with
  | 0, 0 => [512, 16777216, 134217728]
  | 0, 1 => [0, 1, 8]
  | 0, 2 => [0, 8]
  | 0, 3 => [0, 512, 16777216, 134217728]
  | 0, 4 => [0, 64, 2097152]
  | 1, 0 => [0, 262144, 16777216, 134217728]
  | 1, 1 => [4096]
  | 1, 2 => [0, 4096]
  | 1, 3 => [0, 262144, 16777216, 134217728]
  | 1, 4 => [0, 32768, 2097152]
  | 2, 0 => [0, 262144, 134217728]
  | 2, 1 => [0, 4096]
  | 2, 2 => [4096]
  | 2, 3 => [0, 262144, 134217728]
  | 2, 4 => [0, 32768]
  | 3, 0 => [0, 512, 16777216, 134217728]
  | 3, 1 => [0, 1, 8]
  | 3, 2 => [0, 8]
  | 3, 3 => [512, 16777216, 134217728]
  | 3, 4 => [0, 64, 2097152]
  | 4, 0 => [0, 16777216, 134217728]
  | 4, 1 => [0]
  | 4, 2 => [0]
  | 4, 3 => [0, 16777216, 134217728]
  | 4, 4 => [0, 2097152]
  | _, _ => []

lemma M0_mod2_fast_eq : ∀ r ∈ [0,1,2,3,4], ∀ c ∈ [0,1,2,3,4], M0_mod2_fast r c = M0_mod2 r c := by decide

def M1_mod2_fast (r c : Nat) : List Mon10 :=
  match r, c with
  | 0, 1 => [134217728]
  | 0, 2 => [134217728]
  | 0, 3 => [512, 16777216]
  | 0, 4 => [134217728]
  | 1, 0 => [512, 16777216]
  | 1, 1 => [134217728]
  | 1, 2 => [134217728]
  | 1, 3 => [512, 16777216]
  | 1, 4 => [134217728]
  | 2, 0 => [512, 16777216]
  | 2, 3 => [512, 16777216]
  | 2, 4 => [134217728]
  | 3, 0 => [512, 16777216]
  | 3, 1 => [134217728]
  | 3, 2 => [134217728]
  | 3, 4 => [134217728]
  | 4, 0 => [512, 16777216]
  | 4, 1 => [134217728]
  | 4, 2 => [134217728]
  | 4, 3 => [512, 16777216]
  | 4, 4 => [134217728]
  | _, _ => []

lemma M1_mod2_fast_eq : ∀ r ∈ [0,1,2,3,4], ∀ c ∈ [0,1,2,3,4], M1_mod2_fast r c = M1_mod2 r c := by decide

def M5_coeff_t0_fast (r c : Nat) : ZSqrt2ModPi5 :=
  match r, c with
  | 0, 1 => (1, 0)
  | 1, 1 => (2, 0)
  | 2, 1 => (2, 0)
  | 3, 1 => (1, 0)
  | 4, 1 => (2, 0)
  | _, _ => (0, 0)

lemma M5_coeff_t0_fast_eq : ∀ r ∈ [0,1,2,3,4], ∀ c ∈ [0,1,2,3,4], M5_coeff_t0_fast r c = M5_coeff_t0 r c := by decide

/-- `det_5(K(t))` over `ℤ[√2]/(4)` (`det(A_0^(5)) = -3 ≡ 1 (mod 4)`). -/
def detK_mod4 : List (Mon10 × ZSqrt2Mod4) :=
  (permsWithParity [0, 1, 2, 3, 4]).foldl (fun acc (p, isOdd) =>
    match p with
    | [p0, p1, p2, p3, p4] =>
        let sgn : ZSqrt2Mod4 := if isOdd then (3, 0) else (1, 0)
        let prod := spMul4 [(0, sgn)]
                   (spMul4 (K_slice_mod4_fast p0 0)
                   (spMul4 (K_slice_mod4_fast p1 1)
                   (spMul4 (K_slice_mod4_fast p2 2)
                   (spMul4 (K_slice_mod4_fast p3 3) (K_slice_mod4_fast p4 4)))))
        spAdd4 acc prod
    | _ => acc) []

/-- The `60` odd permutations of `S_5`, extracted from `permsWithParity`. -/
def oddPerms5 : List (List Nat) :=
  ((permsWithParity [0, 1, 2, 3, 4]).filter (fun x => x.2)).map (fun x => x.1)

def oddM0Step (acc : List Mon10) (p : List Nat) : List Mon10 :=
  match p with
  | [p0, p1, p2, p3, p4] =>
      let prod := spMulF2 (M0_mod2_fast p0 0)
                 (spMulF2 (M0_mod2_fast p1 1)
                 (spMulF2 (M0_mod2_fast p2 2)
                 (spMulF2 (M0_mod2_fast p3 3) (M0_mod2_fast p4 4))))
      spXorF2 acc prod
  | _ => acc

def oddD1Step (acc : List Mon10) (p : List Nat) : List Mon10 :=
  match p with
  | [p0, p1, p2, p3, p4] =>
      let t0 := spMulF2 (M1_mod2_fast p0 0) (spMulF2 (M0_mod2_fast p1 1) (spMulF2 (M0_mod2_fast p2 2) (spMulF2 (M0_mod2_fast p3 3) (M0_mod2_fast p4 4))))
      let t1 := spMulF2 (M0_mod2_fast p0 0) (spMulF2 (M1_mod2_fast p1 1) (spMulF2 (M0_mod2_fast p2 2) (spMulF2 (M0_mod2_fast p3 3) (M0_mod2_fast p4 4))))
      let t2 := spMulF2 (M0_mod2_fast p0 0) (spMulF2 (M0_mod2_fast p1 1) (spMulF2 (M1_mod2_fast p2 2) (spMulF2 (M0_mod2_fast p3 3) (M0_mod2_fast p4 4))))
      let t3 := spMulF2 (M0_mod2_fast p0 0) (spMulF2 (M0_mod2_fast p1 1) (spMulF2 (M0_mod2_fast p2 2) (spMulF2 (M1_mod2_fast p3 3) (M0_mod2_fast p4 4))))
      let t4 := spMulF2 (M0_mod2_fast p0 0) (spMulF2 (M0_mod2_fast p1 1) (spMulF2 (M0_mod2_fast p2 2) (spMulF2 (M0_mod2_fast p3 3) (M1_mod2_fast p4 4))))
      spXorF2 acc (spXorF2 t0 (spXorF2 t1 (spXorF2 t2 (spXorF2 t3 t4))))
  | _ => acc

/-- `oddperm_5(M_0(t)) (mod 2)` and directional derivative `D^1 oddperm_5(M_0)(M_1) (mod 2)`. -/
def oddpermM0_mod2 : List Mon10 := oddPerms5.foldl oddM0Step []
def oddpermD1_M1_mod2 : List Mon10 := oddPerms5.foldl oddD1Step []

private def oddChunk0 : List (List Nat) := [[1, 0, 2, 3, 4], [1, 2, 3, 0, 4], [0, 2, 1, 3, 4], [2, 1, 0, 3, 4], [2, 1, 3, 4, 0], [2, 0, 3, 1, 4]]
private def oddChunk1 : List (List Nat) := [[2, 3, 1, 0, 4], [0, 2, 3, 4, 1], [2, 3, 0, 4, 1], [2, 3, 4, 1, 0], [0, 1, 3, 2, 4], [1, 3, 0, 2, 4]]
private def oddChunk2 : List (List Nat) := [[1, 3, 2, 4, 0], [3, 0, 1, 2, 4], [3, 1, 2, 0, 4], [0, 3, 2, 1, 4], [3, 2, 0, 1, 4], [3, 2, 1, 4, 0]]
private def oddChunk3 : List (List Nat) := [[3, 0, 2, 4, 1], [3, 2, 4, 0, 1], [1, 0, 3, 4, 2], [1, 3, 4, 0, 2], [0, 3, 1, 4, 2], [3, 1, 0, 4, 2]]
private def oddChunk4 : List (List Nat) := [[3, 1, 4, 2, 0], [3, 0, 4, 1, 2], [3, 4, 1, 0, 2], [0, 3, 4, 2, 1], [3, 4, 0, 2, 1], [3, 4, 2, 1, 0]]
private def oddChunk5 : List (List Nat) := [[0, 1, 2, 4, 3], [1, 2, 0, 4, 3], [1, 2, 4, 3, 0], [2, 0, 1, 4, 3], [2, 1, 4, 0, 3], [0, 2, 4, 1, 3]]
private def oddChunk6 : List (List Nat) := [[2, 4, 0, 1, 3], [2, 4, 1, 3, 0], [2, 0, 4, 3, 1], [2, 4, 3, 0, 1], [1, 0, 4, 2, 3], [1, 4, 2, 0, 3]]
private def oddChunk7 : List (List Nat) := [[0, 4, 1, 2, 3], [4, 1, 0, 2, 3], [4, 1, 2, 3, 0], [4, 0, 2, 1, 3], [4, 2, 1, 0, 3], [0, 4, 2, 3, 1]]
private def oddChunk8 : List (List Nat) := [[4, 2, 0, 3, 1], [4, 2, 3, 1, 0], [0, 1, 4, 3, 2], [1, 4, 0, 3, 2], [1, 4, 3, 2, 0], [4, 0, 1, 3, 2]]
private def oddChunk9 : List (List Nat) := [[4, 1, 3, 0, 2], [0, 4, 3, 1, 2], [4, 3, 0, 1, 2], [4, 3, 1, 2, 0], [4, 0, 3, 2, 1], [4, 3, 2, 0, 1]]

private lemma oddPerms5_eq_chunks :
    oddPerms5 = oddChunk0 ++ oddChunk1 ++ oddChunk2 ++ oddChunk3 ++ oddChunk4 ++
                oddChunk5 ++ oddChunk6 ++ oddChunk7 ++ oddChunk8 ++ oddChunk9 := by
  decide

private lemma detK_mod4_val :
    detK_mod4 = [(0, (1, 0)), (1024, (2, 0)), (8192, (2, 0)), (2097152, (2, 0)),
                 (2101248, (2, 0)), (2105344, (2, 0)), (33554432, (2, 0)),
                 (134217728, (0, 2)), (134221824, (0, 2)), (134225920, (0, 2)),
                 (134250496, (0, 2)), (136314880, (0, 2)), (268435456, (2, 0))] := by
  decide +kernel

private def m0Acc1 : List Mon10 := [1, 8, 9, 16, 512, 520, 1024, 4160, 4168, 4608, 4609, 4616, 9216, 262144, 262152, 262656, 262664, 266304, 266312, 266752, 266753, 266760, 524288, 524289, 524297, 524304, 2097153, 2097160, 2097161, 2097168, 2097664, 2097672, 2098176, 2101760, 2101761, 2101768, 2106368, 2359296, 2359304, 2359808, 2359816, 2363904, 2363905, 2363912, 2621440, 2621441, 2621449, 2621456, 16777216, 16777217, 16777225, 16777232, 16777728, 16777736, 16781312, 16781313, 16781320, 16781376, 16781384, 16781825, 17039361, 17039368, 17039369, 17039376, 17043457, 17043520, 17043528, 18874368, 18874369, 18874377, 18874384, 18874880, 18874888, 18878464, 18878465, 18878472, 18878977, 19136513, 19136520, 19136521, 19136528, 19140609, 33554440, 33558529, 33562624, 35651592, 35655681, 35659776, 134218240, 134218248, 134221825, 134222336, 134222337, 134222344, 134479872, 134479880, 134483969, 134484032, 134484040, 136315392, 136315400, 136318977, 136319488, 136319489, 136319496, 136577024, 136577032, 136581121, 150994944, 150994945, 150994953, 150994960, 150999104, 150999112, 153092096, 153092097, 153092105, 153092112, 268435456, 268435457, 268435464, 268435465, 268435472, 268439553, 268439616, 268439624, 268443648, 270532608, 270532609, 270532616, 270532617, 270532624, 270536705, 270540800]
private def m0Acc2 : List Mon10 := [1, 8, 9, 16, 64, 65, 72, 512, 513, 520, 1024, 4096, 4097, 4104, 4160, 4168, 9216, 32768, 32769, 32777, 32784, 33280, 33288, 37376, 37384, 262144, 262153, 262160, 262657, 266240, 266241, 266248, 266304, 266312, 266752, 266760, 294912, 294913, 294921, 294928, 524288, 524289, 524296, 524352, 524353, 524360, 2097153, 2097160, 2097161, 2097168, 2097664, 2097665, 2097672, 2098176, 2101248, 2101249, 2101256, 2106368, 2359296, 2359305, 2359312, 2359809, 2363392, 2363393, 2363400, 2363904, 2363912, 2621440, 2621441, 2621448, 16777217, 16777224, 16777225, 16777232, 16777280, 16777281, 16777288, 16781376, 16781384, 16781824, 16781825, 16781832, 16809985, 16809992, 16809993, 16810000, 16810496, 16810504, 16814080, 16814088, 16814592, 16814600, 17039361, 17039368, 17039369, 17039376, 17039424, 17039425, 17039432, 17043520, 17043528, 17072128, 17072129, 17072137, 17072144, 18874369, 18874376, 18874377, 18874384, 18878976, 18878977, 18878984, 19136513, 19136520, 19136521, 19136528, 33554432, 33558528, 33558529, 33558536, 33562624, 33587200, 33587208, 33591296, 33591304, 35651584, 35655680, 35655681, 35655688, 35659776, 134217728, 134217736, 134218240, 134218241, 134218248, 134221825, 134250496, 134250504, 134251008, 134251016, 134254592, 134254600, 134255104, 134255112, 134479872, 134479881, 134479888, 134484032, 134484040, 134512640, 134512641, 134512649, 134512656, 136314880, 136314888, 136315392, 136315393, 136315400, 136318977, 136577024, 136577033, 136577040, 150994944, 150994945, 150994953, 150994960, 150995008, 150995009, 150995016, 150999041, 150999104, 150999112, 151027712, 151027713, 151027721, 151027728, 153092096, 153092097, 153092105, 153092112, 153096193, 268435457, 268435465, 268435472, 268435520, 268435521, 268435528, 268439552, 268439560, 268439616, 268439624, 268443648, 268468225, 268468232, 268468233, 268468240, 268472320, 268472328, 270532609, 270532617, 270532624, 270536704, 270536712, 270540800]
private def m0Acc3 : List Mon10 := [0, 8, 9, 16, 65, 72, 520, 576, 1024, 4097, 4161, 4608, 4616, 8256, 8704, 8768, 32768, 32769, 32777, 32784, 33280, 33288, 37376, 37384, 262144, 262145, 262153, 262160, 266241, 266305, 294912, 294913, 294921, 294928, 524288, 524289, 524296, 524352, 524353, 524360, 2097152, 2097160, 2097161, 2097168, 2097672, 2098176, 2101249, 2101760, 2101768, 2105856, 2359296, 2359297, 2359305, 2359312, 2363393, 2621440, 2621441, 2621448, 16777216, 16777225, 16777232, 16777280, 16777281, 16777288, 16777736, 16777792, 16781376, 16781384, 16781824, 16781832, 16785920, 16785984, 16809985, 16809992, 16809993, 16810000, 16810496, 16810504, 16814080, 16814088, 16814592, 16814600, 17039368, 17039369, 17039376, 17039424, 17039425, 17039432, 17043457, 17043521, 17072128, 17072129, 17072137, 17072144, 18874368, 18874377, 18874384, 18874888, 18878976, 18878984, 18883072, 19136520, 19136521, 19136528, 19140609, 33554432, 33554440, 33554496, 33558529, 33558592, 33558593, 33558600, 33562624, 33562688, 33587200, 33587208, 33591296, 33591304, 35651584, 35651592, 35655681, 35659776, 134217728, 134217736, 134218248, 134218304, 134221824, 134221832, 134222336, 134222344, 134226432, 134226496, 134250496, 134250504, 134251008, 134251016, 134254592, 134254600, 134255104, 134255112, 134479872, 134479873, 134479881, 134479888, 134483969, 134484033, 134512640, 134512641, 134512649, 134512656, 136314880, 136314888, 136315400, 136318976, 136318984, 136319488, 136319496, 136323584, 136577024, 136577025, 136577033, 136577040, 136581121, 150994952, 150994953, 150994960, 150995008, 150995009, 150995016, 150999040, 150999048, 150999104, 150999112, 151027712, 151027713, 151027721, 151027728, 153092104, 153092105, 153092112, 153096192, 153096200, 268435456, 268435465, 268435472, 268435521, 268435528, 268439552, 268439553, 268439560, 268439617, 268443648, 268443712, 268468225, 268468232, 268468233, 268468240, 268472320, 268472328, 270532608, 270532617, 270532624, 270536704, 270536705, 270536712, 270540800]
private def m0Acc4 : List Mon10 := [65, 72, 520, 576, 4096, 4161, 5120, 8256, 8704, 8768, 32769, 32776, 33280, 33288, 33792, 36864, 36865, 37888, 262144, 262145, 262152, 262656, 262657, 262664, 266241, 266305, 294912, 294913, 294920, 295424, 295425, 295432, 524288, 524289, 524296, 524352, 524353, 524360, 2097160, 2097161, 2097168, 2097672, 2101256, 2101761, 2102272, 2105856, 2359296, 2359297, 2359305, 2359312, 2363393, 2621440, 2621441, 2621448, 16777217, 16777224, 16777225, 16777232, 16777280, 16777281, 16777288, 16777736, 16777792, 16781312, 16781313, 16781320, 16781376, 16781384, 16785920, 16785984, 16809984, 16809993, 16810000, 16810496, 16810504, 16814081, 17039424, 17039425, 17039432, 17043457, 17043521, 17072128, 17072129, 17072136, 18874368, 18874377, 18874384, 18874888, 18878977, 18883072, 19136520, 19136521, 19136528, 19140609, 33554432, 33554433, 33554440, 33554441, 33554448, 33554496, 33558529, 33558536, 33558592, 33558593, 33558600, 33562624, 33562688, 33587200, 33587201, 33587208, 33587209, 33587216, 33591296, 35651592, 35655688, 35659776, 134217729, 134218248, 134218304, 134221825, 134226432, 134226496, 134250497, 134251008, 134251016, 134254593, 134479872, 134479873, 134479880, 134483969, 134484033, 134512640, 134512641, 134512648, 136314880, 136314888, 136315400, 136318976, 136318984, 136319489, 136323584, 136577024, 136577025, 136577033, 136577040, 136581121, 150994952, 150994953, 150994960, 150995008, 150995009, 150995016, 150999040, 150999048, 150999104, 150999112, 151027712, 151027713, 151027721, 151027728, 153092104, 153092105, 153092112, 153096192, 153096200, 268435456, 268435457, 268435521, 268435528, 268439552, 268439553, 268439617, 268443648, 268443712, 268468232, 268472320, 270532617, 270532624, 270536704, 270540800]
private def m0Acc5 : List Mon10 := [0, 1, 65, 72, 512, 576, 1024, 4161, 8256, 8704, 8768, 32768, 32776, 36865, 262144, 262152, 262657, 266241, 266305, 294912, 294920, 295425, 524288, 524289, 524296, 524352, 524353, 524360, 2097152, 2097161, 2097168, 2097665, 2097672, 2101256, 2101761, 2102272, 2105856, 2359297, 2359304, 2359305, 2359312, 2359809, 2363393, 2621440, 2621441, 2621448, 16777224, 16777225, 16777232, 16777280, 16777281, 16777288, 16777728, 16777729, 16777792, 16781313, 16781320, 16781384, 16781824, 16781888, 16785920, 16785984, 16809984, 16809985, 16809993, 16810000, 16810497, 16814081, 17039360, 17039368, 17039424, 17039425, 17039432, 17043457, 17043521, 17072129, 18874368, 18874369, 18874377, 18874384, 18874888, 18878464, 18878976, 18878977, 18883072, 19136513, 19136520, 19136521, 19136528, 19140609, 33554432, 33554441, 33554448, 33554496, 33558529, 33558536, 33558593, 33558600, 33562624, 33562688, 33587200, 33587209, 33587216, 35651592, 35655680, 35655688, 35659776, 134217728, 134217736, 134218240, 134218304, 134221825, 134226432, 134226496, 134250496, 134250504, 134254593, 134479873, 134483969, 134484033, 134512641, 136314881, 136315393, 136315400, 136318976, 136318984, 136319489, 136323584, 136577024, 136577033, 136577040, 136581121, 150994945, 150994952, 150994953, 150994960, 150995008, 150995009, 150995016, 150999048, 150999112, 151027712, 151027721, 151027728, 153092097, 153092104, 153092105, 153092112, 153096200, 268435456, 268435457, 268435464, 268435521, 268435528, 268439553, 268439617, 268443648, 268443712, 270532609, 270532617, 270532624, 270536704, 270540800]
private def m0Acc6 : List Mon10 := [0, 72, 512, 576, 1024, 4096, 4097, 4160, 4608, 4672, 8256, 32768, 32776, 36865, 262144, 262145, 262152, 262209, 262657, 266240, 266304, 266752, 266816, 294912, 294920, 295425, 524288, 524289, 524296, 524352, 524353, 524360, 2097152, 2097153, 2097161, 2097168, 2097665, 2097672, 2101248, 2101249, 2101256, 2101760, 2101761, 2102272, 2359304, 2359305, 2359312, 2359809, 2363392, 2363904, 2621440, 2621441, 2621448, 16777216, 16777217, 16777225, 16777232, 16777728, 16777729, 16777792, 16781377, 16781824, 16781888, 16785408, 16785472, 16809984, 16809985, 16809993, 16810000, 16810497, 16814081, 17039360, 17039361, 17039368, 17039424, 17039432, 17043456, 17043520, 17072129, 18874376, 18874377, 18874384, 18874888, 18878464, 18878465, 18878472, 18878976, 18878977, 18882560, 19136520, 19136521, 19136528, 19140608, 33554440, 33554441, 33554448, 33554504, 33558528, 33558529, 33558592, 33558593, 33587200, 33587209, 33587216, 35651584, 134217728, 134217736, 134218240, 134218304, 134221825, 134222336, 134222400, 134225920, 134225984, 134250496, 134250504, 134254593, 134479937, 134483968, 134484032, 134512641, 136314881, 136315393, 136315400, 136318976, 136318984, 136319488, 136319489, 136323072, 136577024, 136577025, 136577033, 136577040, 136581120, 150994944, 150994953, 150994960, 150999041, 150999105, 151027712, 151027721, 151027728, 153092096, 153092105, 153092112, 153096193, 268435456, 268435464, 268435528, 268439552, 268439616, 270532617, 270532624, 270536705]
private def m0Acc7 : List Mon10 := [1, 8, 65, 72, 513, 1024, 4097, 4608, 4672, 8256, 33281, 36865, 262145, 262209, 262656, 262720, 266752, 266816, 524288, 524296, 524352, 524360, 2097160, 2097161, 2097168, 2097664, 2097672, 2101249, 2101256, 2101760, 2101761, 2102272, 2359296, 2359305, 2359312, 2359808, 2363904, 2621440, 2621448, 16777217, 16777225, 16777232, 16777280, 16777281, 16777728, 16777729, 16777792, 16781312, 16781376, 16781377, 16785408, 16785472, 16809984, 16809993, 16810000, 16810497, 16814081, 17039361, 17039368, 17039425, 17039432, 17043456, 17043520, 18874368, 18874376, 18874377, 18874384, 18874888, 18878465, 18878472, 18878977, 18882560, 19136512, 19136520, 19136521, 19136528, 19140608, 33554440, 33554441, 33554448, 33554504, 33558529, 33558593, 33587200, 33587209, 33587216, 35651584, 35655680, 134217728, 134217729, 134217792, 134218241, 134221824, 134221825, 134221888, 134222336, 134222400, 134225920, 134225984, 134250497, 134251009, 134254593, 134479872, 134479873, 134479936, 134479937, 134483968, 134484032, 136314888, 136315392, 136315400, 136318984, 136319488, 136319489, 136323072, 136577033, 136577040, 136581120, 150994953, 150994960, 150995008, 150995009, 150999040, 150999041, 150999104, 150999105, 151027712, 151027713, 151027721, 151027728, 153092105, 153092112, 153096192, 153096193, 268435464, 268435520, 268435521, 268435528, 268439552, 268439616, 268468225, 270532608, 270532617, 270532624, 270536705]
private def m0Acc8 : List Mon10 := [0, 1, 8, 64, 65, 72, 513, 1024, 4161, 5120, 8192, 33281, 36865, 37888, 262145, 262209, 266241, 266305, 524288, 524296, 524352, 524360, 2097152, 2097160, 2097161, 2097168, 2097664, 2097672, 2101256, 2101761, 2105344, 2359296, 2359305, 2359312, 2363393, 2621440, 2621448, 16777216, 16777217, 16777225, 16777232, 16777281, 16777729, 16781312, 16781320, 16781376, 16781377, 16781384, 16809984, 16809993, 16810000, 16810497, 16814081, 17039360, 17039361, 17039368, 17039424, 17039425, 17039432, 17043457, 17043521, 18874376, 18874377, 18874384, 18874880, 18874888, 18878465, 18878977, 19136520, 19136521, 19136528, 19140609, 33554432, 33554440, 33554441, 33554448, 33554496, 33554504, 33558536, 33558592, 33558600, 33587200, 33587209, 33587216, 33591296, 35655680, 35655681, 35655688, 134217729, 134218241, 134221825, 134250497, 134251009, 134254593, 134479873, 134479937, 134483969, 134484033, 136314880, 136314888, 136315392, 136315400, 136318976, 136318984, 136319489, 136577024, 136577033, 136577040, 136581121, 150994944, 150994953, 150994960, 150995009, 150999040, 150999041, 150999048, 150999104, 150999105, 150999112, 151027712, 151027713, 151027721, 151027728, 153092096, 153092105, 153092112, 153096192, 153096193, 153096200, 268435464, 268435520, 268435521, 268435528, 268439552, 268439553, 268439617, 268468225, 268472320, 270532608, 270532617, 270532624]
private def m0Acc9 : List Mon10 := [0, 1, 8, 64, 65, 72, 512, 520, 1024, 4096, 4104, 4160, 4161, 4168, 4609, 8192, 33280, 33288, 36865, 37377, 262144, 262145, 262152, 262208, 262209, 262216, 262656, 262664, 266240, 266241, 266248, 266304, 266305, 266312, 295424, 295432, 2097152, 2097160, 2097161, 2097168, 2101248, 2101760, 2101761, 2101768, 2105344, 2359304, 2359305, 2359312, 2363392, 2363393, 2363400, 16777216, 16777225, 16777232, 16777280, 16777281, 16777288, 16777728, 16777736, 16781312, 16781313, 16781320, 16781376, 16781377, 16781384, 16781825, 16809985, 16809992, 16809993, 16810000, 16810496, 16810504, 16814593, 17039361, 17039424, 17039425, 17039432, 17043456, 17043457, 17043464, 17043520, 17043521, 17043528, 17072128, 17072136, 18874376, 18874377, 18874384, 18878464, 18878465, 18878472, 18878976, 18878977, 18878984, 19136520, 19136521, 19136528, 19140608, 19140609, 19140616, 33554432, 33554433, 33554440, 33554441, 33554448, 33558529, 33587201, 33587208, 33587209, 33587216, 33591297, 35655680, 35655681, 35655688, 134217728, 134217736, 134218240, 134218248, 134222337, 134250496, 134250504, 134251008, 134251016, 134255105, 134479873, 134479936, 134479937, 134479944, 134483968, 134483969, 134483976, 134484032, 134484033, 134484040, 134512640, 134512648, 136319488, 136319489, 136319496, 136577032, 136577033, 136577040, 136581120, 136581121, 136581128, 150994952, 150994953, 150994960, 150995008, 150995009, 150995016, 150999040, 150999041, 150999048, 150999104, 150999105, 150999112, 151027712, 151027713, 151027721, 151027728, 153092104, 153092105, 153092112, 153096192, 153096193, 153096200, 268435456, 268435457, 268435520, 268435521, 268435528, 268439552, 268439560, 268439616, 268439617, 268439624, 268468224, 268468232, 268472321, 270532616, 270532617, 270532624]
private def m0Acc10 : List Mon10 := [1024, 8192, 2097152, 2101248, 2105344, 33554432, 268435456]

private lemma m0_step_0 : oddChunk0.foldl oddM0Step [] = m0Acc1 := by decide +kernel
private lemma m0_step_1 : oddChunk1.foldl oddM0Step m0Acc1 = m0Acc2 := by decide +kernel
private lemma m0_step_2 : oddChunk2.foldl oddM0Step m0Acc2 = m0Acc3 := by decide +kernel
private lemma m0_step_3 : oddChunk3.foldl oddM0Step m0Acc3 = m0Acc4 := by decide +kernel
private lemma m0_step_4 : oddChunk4.foldl oddM0Step m0Acc4 = m0Acc5 := by decide +kernel
private lemma m0_step_5 : oddChunk5.foldl oddM0Step m0Acc5 = m0Acc6 := by decide +kernel
private lemma m0_step_6 : oddChunk6.foldl oddM0Step m0Acc6 = m0Acc7 := by decide +kernel
private lemma m0_step_7 : oddChunk7.foldl oddM0Step m0Acc7 = m0Acc8 := by decide +kernel
private lemma m0_step_8 : oddChunk8.foldl oddM0Step m0Acc8 = m0Acc9 := by decide +kernel
private lemma m0_step_9 : oddChunk9.foldl oddM0Step m0Acc9 = m0Acc10 := by decide +kernel

private lemma oddpermM0_mod2_val : oddpermM0_mod2 = m0Acc10 := by
  unfold oddpermM0_mod2
  rw [oddPerms5_eq_chunks]
  simp only [List.foldl_append, m0_step_0, m0_step_1, m0_step_2, m0_step_3, m0_step_4,
             m0_step_5, m0_step_6, m0_step_7, m0_step_8, m0_step_9]

private def d1Acc1 : List Mon10 := [1024, 1032, 5120, 5121, 5128, 262656, 262664, 266816, 266824, 2098176, 2098184, 2102272, 2102273, 2102280, 2359808, 2359816, 16777729, 16777736, 16777737, 16777744, 16781888, 16781896, 17039360, 17039368, 17043520, 17043528, 18874881, 18874888, 18874889, 18874896, 19136512, 19136520, 33554432, 33554433, 33554441, 33554448, 33558528, 33558529, 33558536, 33558592, 33558600, 35651584, 35651585, 35651593, 35651600, 35655680, 35655681, 35655688, 134217737, 134217744, 134217792, 134217800, 134218240, 134221888, 134222344, 134222848, 134226944, 134479872, 134479936, 134479944, 134480384, 134484032, 134484481, 134484488, 134742016, 134742025, 134742032, 136314881, 136314888, 136315400, 136315904, 136319488, 136319489, 136320000, 136577032, 136577544, 136581632, 136839169, 150994944, 150994953, 150994960, 150995008, 150995016, 150995464, 150999048, 150999104, 150999553, 151257088, 151257096, 151257097, 151257104, 151257152, 151257160, 151261185, 151261248, 153092097, 153092608, 153096192, 153096193, 153354240, 153354241, 167772168, 167776256, 167776257, 167780352, 169873408, 268435456, 268435464, 268435968, 268439553, 268440065, 268440072, 268697608, 268697664, 268697672, 268701697, 268701760, 270532608, 270532616, 270533128, 270537216, 270794752, 285212672, 285212681, 285212688, 285212736, 285212744, 285216832, 287309825, 402653184, 402653192, 402653193, 402653200, 402653248, 402653256, 402657280, 402657281, 402657344, 402661376, 404750337, 404754432]
private def d1Acc2 : List Mon10 := [1024, 1025, 1032, 33792, 33800, 37888, 37896, 262656, 262665, 262672, 266752, 266753, 266760, 266816, 266824, 295424, 295425, 295433, 295440, 2098176, 2098177, 2098184, 2359808, 2359817, 2359824, 2363904, 2363905, 2363912, 16777728, 16777737, 16777744, 16777792, 16777793, 16777800, 16781888, 16781896, 16810496, 16810497, 16810505, 16810512, 17039360, 17039369, 17039376, 17043456, 17043457, 17043464, 17043520, 17043528, 17072128, 17072129, 17072137, 17072144, 18874880, 18874889, 18874896, 19136512, 19136521, 19136528, 19140608, 19140609, 19140616, 33554433, 33554440, 33554441, 33554448, 33554496, 33554497, 33554504, 33558592, 33558600, 33587201, 33587208, 33587209, 33587216, 33591296, 33591304, 35651585, 35651592, 35651593, 35651600, 134217737, 134217744, 134217792, 134217793, 134218248, 134221825, 134221832, 134221888, 134222337, 134222848, 134226944, 134250497, 134251016, 134255112, 134479872, 134479881, 134479888, 134479936, 134479944, 134480384, 134480392, 134483969, 134483976, 134484032, 134484488, 134512641, 134742016, 134742081, 134742088, 136314881, 136314888, 136315392, 136315393, 136315904, 136318976, 136319489, 136320000, 136577536, 136577537, 136577544, 136581120, 136581632, 136839169, 136839176, 150994944, 150994952, 150994953, 150994960, 150995008, 150995009, 150999041, 150999104, 150999553, 150999560, 151027713, 151027720, 151028224, 151031816, 151032320, 151257097, 151257104, 151257152, 151257153, 151261248, 151289857, 153092096, 153092097, 153096193, 153096704, 153354241, 153354248, 167776256, 167776257, 167776264, 167780352, 167804928, 167809024, 169869312, 268435464, 268435968, 268439553, 268468224, 268468736, 268472320, 268472832, 268697600, 268697609, 268697616, 268697664, 268697672, 268701760, 268730369, 270532608, 270533121, 270533128, 285212680, 285212681, 285212688, 285212736, 285212737, 285216769, 285216832, 285245441, 287309824, 287309825, 287309832, 402653192, 402653193, 402653200, 402653248, 402653249, 402657280, 402657288, 402657344, 402661376, 402685952, 402685953, 402690048, 404750337, 404750344]
private def d1Acc3 : List Mon10 := [1032, 1088, 5120, 5128, 9216, 9280, 33792, 33800, 37888, 37896, 262656, 262657, 262665, 262672, 266753, 266817, 295424, 295425, 295433, 295440, 2098184, 2102272, 2102280, 2106368, 2359808, 2359809, 2359817, 2359824, 2363905, 16777728, 16777736, 16777737, 16777744, 16777793, 16777800, 16781824, 16781832, 16781888, 16781896, 16785920, 16785984, 16810496, 16810497, 16810505, 16810512, 17039360, 17039361, 17039369, 17039376, 17043457, 17043521, 17072128, 17072129, 17072137, 17072144, 18874880, 18874888, 18874889, 18874896, 18878976, 18878984, 18883072, 19136512, 19136513, 19136521, 19136528, 19140609, 33554432, 33554441, 33554448, 33554496, 33554497, 33554504, 33558592, 33558600, 33587201, 33587208, 33587209, 33587216, 33591296, 33591304, 35651584, 35651593, 35651600, 134217728, 134217736, 134217737, 134217744, 134217793, 134218240, 134218304, 134221825, 134221888, 134222400, 134226432, 134250497, 134251016, 134255112, 134479880, 134479881, 134479888, 134479936, 134479944, 134483969, 134512641, 134742016, 134742081, 134742088, 136315392, 136315400, 136315904, 136319488, 136319496, 136577024, 136577025, 136577032, 136839169, 136839176, 150994952, 150994953, 150994960, 150995008, 150995009, 150995464, 150995520, 150999040, 150999048, 150999104, 150999552, 150999560, 150999616, 151003648, 151027713, 151027720, 151028224, 151031816, 151032320, 151257088, 151257096, 151257097, 151257104, 151257152, 151257153, 151261185, 151289857, 153092096, 153092104, 153096192, 153096200, 153354240, 167772168, 167772224, 167776256, 167776257, 167780352, 167804928, 167809024, 169869312, 169873408, 268435464, 268435976, 268436032, 268439560, 268440064, 268440072, 268440128, 268444160, 268468224, 268468736, 268472320, 268472832, 268697608, 268697609, 268697616, 268697664, 268697672, 268701697, 268730369, 270532608, 270536704, 270794752, 270794753, 270794760, 285212672, 285212680, 285212681, 285212688, 285212736, 285212737, 285216776, 285216832, 285245441, 287309824, 287313920, 402653184, 402653193, 402653200, 402653249, 402657280, 402657281, 402657288, 402657344, 402661376, 402685952, 402685953, 402690048]
private def d1Acc4 : List Mon10 := [1032, 1088, 9216, 9280, 33792, 33800, 262656, 262657, 262664, 266753, 266817, 295424, 295425, 295432, 2098184, 2102273, 2106368, 2359808, 2359809, 2359817, 2359824, 2363905, 16777729, 16777737, 16777744, 16777793, 16777800, 16781824, 16781825, 16781832, 16781888, 16781896, 16785920, 16785984, 16810504, 16810505, 16810512, 16814593, 17039360, 17039361, 17039368, 17043457, 17043521, 17072128, 17072129, 17072136, 18874880, 18874888, 18874889, 18874896, 18878977, 18883072, 19136512, 19136513, 19136521, 19136528, 19140609, 33554433, 33554440, 33554441, 33554448, 33554496, 33554497, 33554504, 33558528, 33558529, 33558536, 33558592, 33558600, 33587200, 33587209, 33587216, 33591297, 35651584, 35651593, 35651600, 134217793, 134218240, 134218241, 134218304, 134221888, 134222336, 134222337, 134222400, 134226432, 134250497, 134251009, 134251016, 134251520, 134254592, 134255105, 134255616, 134479880, 134479936, 134479944, 134480384, 134483969, 134512641, 134512648, 134513153, 134513160, 134742016, 134742081, 134742088, 136314880, 136315392, 136315400, 136319496, 136320000, 136577024, 136577025, 136577032, 136839169, 136839176, 150994945, 150994953, 150994960, 150995008, 150995009, 150995456, 150995520, 150999048, 150999104, 150999552, 150999616, 151003648, 151027712, 151027713, 151027720, 151028232, 151031809, 151257088, 151257096, 151257152, 151257153, 151261185, 151289857, 151289864, 153092096, 153092104, 153096192, 153096200, 153096704, 153354240, 167772169, 167772176, 167772224, 167776256, 167776257, 167776264, 167780352, 167804928, 167804929, 167804936, 167809024, 169873408, 268435456, 268435464, 268435968, 268436032, 268439553, 268440064, 268440128, 268444160, 268468224, 268468225, 268468232, 268468744, 268697608, 268697664, 268697672, 268701697, 268730369, 268730376, 270532608, 270536704, 270537216, 270794752, 270794753, 270794760, 285212672, 285212680, 285212681, 285212688, 285212736, 285212737, 285216776, 285216832, 285245441, 287309824, 287313920, 402653184, 402653192, 402653249, 402657280, 402657281, 402657344, 402661376, 402685952, 402685960, 402690048, 404750336]
private def d1Acc5 : List Mon10 := [1024, 1088, 9216, 9280, 262656, 262664, 266753, 266817, 295424, 295432, 2098177, 2098184, 2102273, 2106368, 2359809, 2359816, 2359817, 2359824, 2363905, 16777728, 16777736, 16777737, 16777744, 16777793, 16777800, 16781825, 16781832, 16781896, 16785920, 16785984, 16810496, 16810497, 16810505, 16810512, 16814593, 17039360, 17039368, 17043457, 17043521, 17072128, 17072136, 18874880, 18874888, 18874889, 18874896, 18878976, 18878977, 18883072, 19136513, 19136520, 19136521, 19136528, 19140609, 33554440, 33554441, 33554448, 33554496, 33554497, 33554504, 33558529, 33558536, 33558600, 33587200, 33587201, 33587209, 33587216, 33591297, 35651584, 35651585, 35651593, 35651600, 35655680, 134217792, 134217793, 134218248, 134218752, 134221888, 134222336, 134222337, 134222400, 134226432, 134251008, 134251016, 134251520, 134255105, 134479872, 134479880, 134479944, 134480384, 134480448, 134483969, 134512648, 134513153, 134742016, 134742081, 134742088, 136314888, 136315392, 136319496, 136320000, 136577025, 136577536, 136577537, 136839169, 136839176, 150994952, 150994953, 150994960, 150995009, 150995520, 150999048, 150999552, 151003648, 151027713, 151028225, 151031809, 151257088, 151257096, 151257153, 151261185, 151289857, 153092096, 153096200, 153354241, 167772169, 167772176, 167772224, 167776256, 167776257, 167776264, 167776320, 167780352, 167804928, 268435464, 268435968, 268439553, 268440064, 268440128, 268444160, 268468224, 268697608, 268697672, 268701697, 268730369, 270532608, 270532609, 270532616, 270533120, 270533121, 270536704, 270537216, 270794760, 285212680, 285212681, 285212688, 285212737, 285216776, 287309825, 402653192, 402653248, 402653249, 402657280, 402657281, 402657344, 402661376, 402685952, 404750337]
private def d1Acc6 : List Mon10 := [1024, 1088, 5120, 5184, 262656, 262657, 262664, 262721, 266752, 266816, 295424, 295432, 2098177, 2098184, 2102272, 2102273, 2359816, 2359817, 2359824, 2363904, 16777729, 16777737, 16777744, 16777792, 16781824, 16781888, 16781889, 16785920, 16785984, 16810496, 16810497, 16810505, 16810512, 16814593, 17039360, 17039361, 17039368, 17039425, 17043456, 17043520, 17072128, 17072136, 18874881, 18874889, 18874896, 18878984, 18883072, 19136520, 19136521, 19136528, 19140608, 33554432, 33554433, 33554441, 33554448, 33558593, 33562624, 33562688, 33587200, 33587201, 33587209, 33587216, 33591297, 35651592, 35651593, 35651600, 35655680, 35655681, 35655688, 35659776, 134217736, 134217792, 134217800, 134218240, 134218248, 134218304, 134218752, 134221825, 134222337, 134222400, 134226432, 134226496, 134251008, 134251016, 134251520, 134255105, 134479872, 134479937, 134484032, 134484544, 134512648, 134513153, 134742016, 134742081, 134742088, 136314881, 136318976, 136319496, 136320000, 136323584, 136577032, 136577537, 136581120, 136581632, 136839169, 136839176, 150994952, 150994953, 150994960, 150995008, 150995016, 150995520, 150999040, 150999041, 150999104, 150999616, 151003200, 151027713, 151028225, 151031809, 151257088, 151257160, 151261248, 151289857, 153092097, 153092104, 153096192, 153096200, 153096704, 153100288, 153354248, 153358336, 167772168, 167772169, 167772176, 167776257, 167776320, 167804928, 169869312, 268435464, 268436032, 268439552, 268439553, 268439616, 268440128, 268443648, 268468224, 268697665, 268701760, 268730369, 270532608, 270532609, 270532616, 270533121, 270537216, 270794753, 270798848, 285212680, 285212681, 285212688, 285212736, 285212744, 285216769, 287309824, 287309832, 402653248, 402653256, 402657344, 402685952, 404750344]
private def d1Acc7 : List Mon10 := [1025, 5120, 5184, 33793, 262657, 262721, 2098176, 2098184, 2102272, 2102273, 2359808, 2359817, 2359824, 16777737, 16777744, 16777792, 16777793, 16781889, 16785920, 16785984, 16810496, 16810497, 16810505, 16810512, 16814593, 17039361, 17039425, 18874889, 18874896, 18878976, 18878984, 18883072, 19136512, 19136521, 19136528, 33554433, 33554441, 33554448, 33554496, 33554497, 33558528, 33558592, 33558593, 33562624, 33562688, 33587200, 33587209, 33587216, 33591297, 35651584, 35651592, 35651593, 35651600, 35655681, 35655688, 35659776, 134217728, 134217736, 134217792, 134217793, 134217800, 134218241, 134218752, 134221825, 134221888, 134222336, 134222337, 134226432, 134226496, 134250504, 134251520, 134255105, 134479937, 134480384, 134484544, 134742016, 134742088, 136314888, 136315400, 136319488, 136319496, 136320000, 136323584, 136581632, 136839176, 150994944, 150994945, 150994953, 150994960, 150995009, 150995016, 150995520, 150999041, 150999104, 151003200, 151027712, 151027713, 151027720, 151028225, 151031809, 151257153, 151257160, 151261248, 153096192, 153096200, 153100288, 153354248, 153358336, 167772168, 167772169, 167772176, 167776257, 167804928, 169869312, 169873408, 268435464, 268435968, 268436032, 268439552, 268439553, 268440128, 268443648, 268468224, 268468225, 268468232, 268468737, 268697600, 268697665, 268701760, 270532608, 270536704, 270537216, 270798848, 285212672, 285212680, 285212681, 285212688, 285212736, 285212737, 285212744, 285216769, 285216832, 285245441, 287309824, 287309832, 287313920, 402653184, 402653248, 402653249, 402653256, 402657344, 402685952, 402685953, 404750344]
private def d1Acc8 : List Mon10 := [1025, 33793, 262657, 262721, 266753, 266817, 2098176, 2098184, 2102273, 2359808, 2359817, 2359824, 2363905, 16777728, 16777737, 16777744, 16777793, 16781824, 16781832, 16781888, 16781889, 16781896, 16810496, 16810497, 16810505, 16810512, 16814593, 17039361, 17039425, 17043457, 17043521, 18874880, 18874889, 18874896, 19136512, 19136521, 19136528, 19140609, 33554432, 33554433, 33554441, 33554448, 33554497, 33558528, 33558536, 33558592, 33558593, 33558600, 33587200, 33587209, 33587216, 33591297, 35651592, 35651593, 35651600, 35655681, 134217792, 134217793, 134218241, 134218752, 134221824, 134222337, 134225920, 134250504, 134251520, 134255105, 134255616, 134479872, 134479880, 134479936, 134479937, 134479944, 134483969, 134742016, 134742088, 136315400, 136318976, 136319488, 136319496, 136577024, 136577032, 136839176, 150994945, 150994952, 150994953, 150994960, 150995009, 150999041, 150999048, 150999104, 151027712, 151027713, 151027720, 151028225, 151031809, 151257096, 151257152, 151257153, 151261185, 153092104, 153092608, 153096192, 153096200, 153354240, 167772168, 167772169, 167772176, 167772224, 167776264, 167776320, 167804928, 167809024, 169873408, 268435456, 268435464, 268439553, 268468224, 268468225, 268468232, 268468737, 268697600, 268697608, 268697664, 268697665, 268697672, 268701697, 270532608, 270533120, 270536704, 270794752, 270794760, 285212672, 285212681, 285212688, 285212737, 285216769, 285216776, 285216832, 285245441, 287313920, 402653184, 402653192, 402653248, 402653249, 402657281, 402685952, 402685953, 402690048]
private def d1Acc9 : List Mon10 := [1024, 1032, 5121, 33792, 33800, 37889, 262656, 262657, 262664, 262720, 262721, 262728, 266752, 266753, 266760, 266816, 266817, 266824, 2102272, 2102273, 2102280, 2359816, 2359817, 2359824, 2363904, 2363905, 2363912, 16777736, 16777737, 16777744, 16777792, 16777793, 16777800, 16781824, 16781832, 16781888, 16781889, 16781896, 16810496, 16810497, 16810505, 16810512, 16814593, 17039360, 17039361, 17039368, 17039424, 17039425, 17039432, 17043456, 17043457, 17043464, 17043520, 17043521, 17043528, 18874888, 18874889, 18874896, 19136520, 19136521, 19136528, 19140608, 19140609, 19140616, 33554432, 33554441, 33554448, 33554496, 33554497, 33554504, 33558528, 33558529, 33558536, 33558592, 33558593, 33558600, 33587201, 33587208, 33587209, 33587216, 35651592, 35651593, 35651600, 35655680, 35655681, 35655688, 134217728, 134217736, 134217793, 134217800, 134218240, 134221824, 134221832, 134221888, 134222337, 134225920, 134250504, 134251016, 134479872, 134479937, 134479944, 134480384, 134483969, 134483976, 134484032, 134513160, 136314880, 136314888, 136319488, 136577032, 136581120, 150994952, 150994953, 150994960, 150995009, 150995016, 150995464, 150999041, 150999048, 150999104, 150999553, 151027712, 151027713, 151028224, 151257153, 151257160, 151261185, 151261192, 151261248, 151289864, 153092104, 153096192, 153096704, 153354248, 153358336, 167772160, 167772168, 167772169, 167772176, 167776257, 167804928, 167804929, 169873408, 268435456, 268435976, 268440065, 268468232, 268468736, 268697665, 268697672, 268701697, 268701704, 268701760, 268730376, 270537216, 270794760, 270798848, 285212681, 285212688, 285212737, 285212744, 285216769, 285216776, 285216832, 285245441, 287309832, 287313920, 402653184, 402653192, 402653249, 402653256, 402657288, 402657344, 402685952, 404750344]
private def d1Acc10 : List Mon10 := [134217728, 134221824, 134225920, 134250496, 136314880]

private lemma d1_step_0 : oddChunk0.foldl oddD1Step [] = d1Acc1 := by decide +kernel
private lemma d1_step_1 : oddChunk1.foldl oddD1Step d1Acc1 = d1Acc2 := by decide +kernel
private lemma d1_step_2 : oddChunk2.foldl oddD1Step d1Acc2 = d1Acc3 := by decide +kernel
private lemma d1_step_3 : oddChunk3.foldl oddD1Step d1Acc3 = d1Acc4 := by decide +kernel
private lemma d1_step_4 : oddChunk4.foldl oddD1Step d1Acc4 = d1Acc5 := by decide +kernel
private lemma d1_step_5 : oddChunk5.foldl oddD1Step d1Acc5 = d1Acc6 := by decide +kernel
private lemma d1_step_6 : oddChunk6.foldl oddD1Step d1Acc6 = d1Acc7 := by decide +kernel
private lemma d1_step_7 : oddChunk7.foldl oddD1Step d1Acc7 = d1Acc8 := by decide +kernel
private lemma d1_step_8 : oddChunk8.foldl oddD1Step d1Acc8 = d1Acc9 := by decide +kernel
private lemma d1_step_9 : oddChunk9.foldl oddD1Step d1Acc9 = d1Acc10 := by decide +kernel

private lemma oddpermD1_M1_mod2_val : oddpermD1_M1_mod2 = d1Acc10 := by
  unfold oddpermD1_M1_mod2
  rw [oddPerms5_eq_chunks]
  simp only [List.foldl_append, d1_step_0, d1_step_1, d1_step_2, d1_step_3, d1_step_4,
             d1_step_5, d1_step_6, d1_step_7, d1_step_8, d1_step_9]

/-- Exact permanent `per_5(M(t)) = det_5(K(t)) + 2 * oddperm_5(M_0(t)) + 2π * D^1 oddperm_5(M_0)(M_1)`
    in `(ℤ[√2]/(4))[t_0,...,t_9]`. -/
def per5_slice_mod4 : List (Mon10 × ZSqrt2Mod4) :=
  let twoOdd0 := oddpermM0_mod2.map fun m => (m, (2, 0))
  let twoPiOdd1 := oddpermD1_M1_mod2.map fun m => (m, (0, 2))
  spAdd4 detK_mod4 (spAdd4 twoOdd0 twoPiOdd1)

def perm5LinearCoeff_t0_pi5 : ZSqrt2ModPi5 :=
  (permsWithParity [0, 1, 2, 3, 4]).foldl (fun acc (p, _) =>
    match p with
    | [p0, p1, p2, p3, p4] =>
        let ps := [p0, p1, p2, p3, p4]
        [0, 1, 2, 3, 4].foldl (fun acc2 k =>
          let ok := [0, 1, 2, 3, 4].all (fun c => c == k || A0_5_nat (ps.getD c 0) c == 1)
          if ok then addPi5 acc2 (M5_coeff_t0_fast (ps.getD k 0) k) else acc2) acc
    | _ => acc) (0, 0)

/-- **Theorem 5.5 (Sharpness of Unramifiedness, Part 1)**:
    Over `ℤ[√2]/(4)`, the explicit 18-entry 10-dimensional slice `M(t)` has constant permanent
    `per_5(M(t)) = det_5(K(t)) + 2 * oddperm_5(M(t)) = 1` identically in `(ℤ[√2]/(4))[t_0,...,t_9]`. -/
theorem e2_mod4_explicit_slice_permanent_eq_const :
    per5_slice_mod4 = [(0, (1, 0))] := by
  unfold per5_slice_mod4
  rw [detK_mod4_val, oddpermM0_mod2_val, oddpermD1_M1_mod2_val]
  decide

/-- **Theorem 5.5 (Order-`π^4` Obstruction, Part 2)**:
    Over `ℤ[√2]/(4√2) = ℤ[π]/(π^2 - 2, π^5)`, the exact same slice `M(t)` is NOT constant:
    the linear coefficient of `t_{01}` in `per_5(M(t))` is `(4, 0) = 4 = π^4 ≠ 0`. -/
theorem e2_mod_pi5_explicit_obstruction :
    perm5LinearCoeff_t0_pi5 = (4, 0) ∧ perm5LinearCoeff_t0_pi5 ≠ (0, 0) := by
  decide +kernel

end PermSlices.RealAndRamified
