import PermSlices.Core

/-!
# `PermSlices.FanoTangent`: Characteristic-Free Affine Determinant Fano Tangent Space Dimension Theorem

Standalone file importing `PermSlices.Core` (pure core Lean 4 + Mathlib,
zero `macro`/`syntax`/`notation`/`elab`, zero `sorry`, zero `native_decide`).

## Main Results (for ANY field `k` of arbitrary characteristic and any `n ≥ 2`)
1. **`one_add_U_mul_pathMatSigned`** & **`pathMatSigned_mul_one_add_U`**:
   `P^{(k)}(t) := ∑ r ∈ range n, (-1)^r • U(t)^r` is the exact two-sided inverse of `I_n + U(t)`
   in `M_n(k[t_{ij}])`.
2. **`prop_3_kernel_basis`** & **`prop_3_kernel_finrank`**:
   Over ANY field `k` (characteristic `0` or any prime `p`) and `n ≥ 2`, the effective linearization
   operator `ℒ_eff^{(k)}(Y) = tr(P^{(k)}(t) Y(t))` has exact kernel dimension
   `dim_k ker(ℒ_eff^{(k)}) = (n^3 + 8 - 7*n) / 2`, with an explicit basis given by the three
   signed syzygy families:
   - Diagonal redundancy (`C(n, 2) * (n - 1)` elements): `t_{ij} P^{(k)}_{aa} - t_{ij} P^{(k)}_{00} = 0`;
   - Adjacent-edge swap (`C(n - 1, 2)` elements): `t_{i,i+1} P^{(k)}_{l,l+1} - t_{l,l+1} P^{(k)}_{i,i+1} = 0` (`i < l`);
   - Long-path syzygy (`C(n - 2, 2)` elements): `∑_{a < b < c} (t_{ab} P^{(k)}_{bc} - t_{bc} P^{(k)}_{ab}) = 0` (`a + 3 ≤ c`).
3. **`prop_3_fano_tangent_finrank`** & **`prop_3_fano_nonreduced_for_ge_three`**:
   Using Jacobi's first-order determinant identity over the dual numbers `k[ε]/(ε^2)`
   (`TrivSqZeroExt k k`), the Zariski tangent space `T_{[u_n]} F_{C(n,2)}(Z_n)` of the
   `C(n, 2)`-plane Fano scheme of the affine determinant hypersurface `Z_n = {X : det(I_n + X) = 1}`
   at `[u_n]` is `k`-linearly isomorphic to `ker(ℒ_eff^{(k)})`, has dimension `(n^3 + 8 - 7*n) / 2`,
   and strictly exceeds `dim(GL_n / B_n) = C(n, 2)` for every `n ≥ 3` (hence `F_{C(n,2)}(Z_n)` is
   non-reduced / singular at `[u_n]` for all `n ≥ 3` over every field `k`).
-/

namespace PermSlices.FanoTangent

open Matrix Finset PermSlices.Core

/-! ## Section 1: Characteristic-Free Inverse `P^{(k)}(t) = (I_n + U(t))⁻¹` and Variable-Negation Equivalence -/

/-- Characteristic-free formal inverse `P^{(k)}(t) := ∑_{r=0}^{n-1} (-1)^r U(t)^r = (I_n + U(t))⁻¹`. -/
noncomputable def pathMatSigned (k : Type*) [CommRing k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
  ∑ r ∈ Finset.range n, ((-1 : MvPolynomial (Fin n × Fin n) k) ^ r) • (strictUpperU k n) ^ r

lemma neg_strictUpperU_pow (k : Type*) [CommRing k] (n r : ℕ) :
    (-strictUpperU k n) ^ r =
      ((-1 : MvPolynomial (Fin n × Fin n) k) ^ r) • (strictUpperU k n) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, pow_succ, Matrix.smul_mul, Matrix.mul_neg, smul_neg,
        ← neg_one_smul (MvPolynomial (Fin n × Fin n) k) (((-1 : MvPolynomial (Fin n × Fin n) k) ^ r) • ((strictUpperU k n) ^ r * strictUpperU k n)),
        smul_smul, mul_comm (-1 : MvPolynomial (Fin n × Fin n) k), ← pow_succ, ← pow_succ]

lemma one_add_U_mul_pathMatSigned (k : Type*) [CommRing k] (n : ℕ) :
    (1 + strictUpperU k n) * pathMatSigned k n = 1 := by
  have hgeom : (1 + strictUpperU k n) * pathMatSigned k n =
      1 - (-strictUpperU k n) ^ n := by
    have hrewrite : pathMatSigned k n = ∑ r ∈ Finset.range n, (-strictUpperU k n) ^ r := by
      simp only [pathMatSigned]
      exact Finset.sum_congr rfl fun r _ => (neg_strictUpperU_pow k n r).symm
    rw [hrewrite, show (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k)) + strictUpperU k n =
        1 - (-strictUpperU k n) from by rw [sub_neg_eq_add]]
    simp only [sub_mul, one_mul, Matrix.mul_sum]
    have htele : ∀ m : ℕ,
        (∑ r ∈ Finset.range m, (-strictUpperU k n) ^ r) -
          ∑ r ∈ Finset.range m, (-strictUpperU k n) * (-strictUpperU k n) ^ r =
        1 - (-strictUpperU k n) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
            show (-strictUpperU k n) * (-strictUpperU k n) ^ m = (-strictUpperU k n) ^ (m + 1) from (pow_succ' _ _).symm]
        have hsub : (∑ x ∈ Finset.range m, (-strictUpperU k n) ^ x + (-strictUpperU k n) ^ m) -
            (∑ x ∈ Finset.range m, (-strictUpperU k n) * (-strictUpperU k n) ^ x + (-strictUpperU k n) ^ (m + 1)) =
            ((∑ x ∈ Finset.range m, (-strictUpperU k n) ^ x) -
              ∑ x ∈ Finset.range m, (-strictUpperU k n) * (-strictUpperU k n) ^ x) +
            (-strictUpperU k n) ^ m - (-strictUpperU k n) ^ (m + 1) := by abel
        rw [hsub, ih]; abel
    exact htele n
  have hpow0 : (-strictUpperU k n) ^ n = 0 := by
    rw [neg_strictUpperU_pow, strictUpperU_pow_n_eq_zero, smul_zero]
  rw [hgeom, hpow0, sub_zero]

lemma pathMatSigned_mul_one_add_U (k : Type*) [CommRing k] (n : ℕ) :
    pathMatSigned k n * (1 + strictUpperU k n) = 1 := by
  have hcomm : strictUpperU k n * pathMatSigned k n = pathMatSigned k n * strictUpperU k n := by
    simp only [pathMatSigned, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact (Commute.pow_right (Commute.refl (strictUpperU k n)) r).eq
  calc pathMatSigned k n * (1 + strictUpperU k n)
      = pathMatSigned k n + pathMatSigned k n * strictUpperU k n := by rw [Matrix.mul_add, Matrix.mul_one]
    _ = pathMatSigned k n + strictUpperU k n * pathMatSigned k n := by rw [hcomm]
    _ = (1 + strictUpperU k n) * pathMatSigned k n := by rw [Matrix.add_mul, Matrix.one_mul]
    _ = 1 := one_add_U_mul_pathMatSigned k n

/-- Characteristic-free effective linearization operator `ℒ_eff^{(k)}(c) = ∑ c_{e,(a,b)} t_e P^{(k)}_{ab}`. -/
noncomputable def linMapEffSigned (k : Type*) [CommRing k] (n : ℕ) :
    (Edge n × PairLE n → k) →ₗ[k] MvPolynomial (Fin n × Fin n) k where
  toFun c := ∑ x : Edge n × PairLE n,
    MvPolynomial.C (c x) * (MvPolynomial.X x.1.1 * pathMatSigned k n x.2.1.1 x.2.1.2)
  map_add' c1 c2 := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, MvPolynomial.smul_eq_C_mul,
      Finset.mul_sum, mul_assoc]

/-- The `k`-algebra involution `t_{ij} ↦ -t_{ij}` on `k[t_{ij}]`. -/
noncomputable def negVars (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin n) k :=
  MvPolynomial.aeval (fun p : Fin n × Fin n => -MvPolynomial.X p)

lemma negVars_X (k : Type*) [CommRing k] (n : ℕ) (p : Fin n × Fin n) :
    negVars k n (MvPolynomial.X p) = -MvPolynomial.X p := by
  simp [negVars]

lemma negVars_C (k : Type*) [CommRing k] (n : ℕ) (a : k) :
    negVars k n (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [negVars]

lemma negVars_comp_negVars (k : Type*) [CommRing k] (n : ℕ)
    (f : MvPolynomial (Fin n × Fin n) k) :
    negVars k n (negVars k n f) = f := by
  have h : (negVars k n).comp (negVars k n) = AlgHom.id k (MvPolynomial (Fin n × Fin n) k) := by
    ext p; simp [negVars]
  exact AlgHom.congr_fun h f

lemma negVars_injective (k : Type*) [CommRing k] (n : ℕ) :
    Function.Injective (negVars k n) :=
  Function.LeftInverse.injective (negVars_comp_negVars k n)

lemma strictUpperU_map_negVars (k : Type*) [CommRing k] (n : ℕ) :
    (strictUpperU k n).map (negVars k n) = -strictUpperU k n := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.neg_apply, strictUpperU, Matrix.of_apply]
  split_ifs
  · exact negVars_X k n (i, j)
  · simp

lemma pathMat_map_negVars (k : Type*) [CommRing k] (n : ℕ) :
    (pathMat k n).map (negVars k n) = pathMatSigned k n := by
  have hpow : ∀ r : ℕ, ((strictUpperU k n) ^ r).map (negVars k n) =
      ((-1 : MvPolynomial (Fin n × Fin n) k) ^ r) • (strictUpperU k n) ^ r := by
    intro r
    induction r with
    | zero =>
      refine Matrix.ext fun i j => ?_
      simp only [pow_zero, Matrix.map_apply, Matrix.one_apply, one_smul]
      split_ifs <;> simp
    | succ r ih =>
      rw [pow_succ, Matrix.map_mul, ih, strictUpperU_map_negVars, pow_succ]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
  refine Matrix.ext fun i j => ?_
  simp only [pathMat, pathMatSigned, Matrix.map_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr := congrFun (congrFun (hpow r) i) j
  simpa only [Matrix.map_apply] using hr

lemma negVars_linMapEff (k : Type*) [CommRing k] (n : ℕ) (c : Edge n × PairLE n → k) :
    negVars k n (linMapEff k n c) = -linMapEffSigned k n c := by
  simp only [linMapEff, linMapEffSigned, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_mul, negVars_C, negVars_X, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hp : negVars k n (pathMat k n x.2.1.1 x.2.1.2) = pathMatSigned k n x.2.1.1 x.2.1.2 := by
    have h := congrFun (congrFun (pathMat_map_negVars k n) x.2.1.1) x.2.1.2
    simpa only [Matrix.map_apply] using h
  rw [hp]; ring

/-- **Exact kernel equality**: `ker(ℒ_eff^{(k)}) = ker(linMapEff k n)` over ANY commutative ring `k`. -/
theorem ker_linMapEffSigned_eq (k : Type*) [CommRing k] (n : ℕ) :
    LinearMap.ker (linMapEffSigned k n) = LinearMap.ker (linMapEff k n) := by
  ext c
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    apply negVars_injective k n
    rw [negVars_linMapEff, h, neg_zero, map_zero]
  · intro h
    have h1 := congrArg (negVars k n) h
    rw [negVars_linMapEff, map_zero] at h1
    exact neg_eq_zero.mp h1

/-! ## Section 2: Characteristic-Free Signed Syzygy Identities & Explicit 3-Family Basis Vectors -/

lemma pathMatSigned_diag (k : Type*) [CommRing k] {n : ℕ} (a : Fin n) :
    pathMatSigned k n a a = 1 := by
  have h := congrFun (congrFun (pathMat_map_negVars k n) a) a
  simp only [Matrix.map_apply, pathMat_diag, map_one] at h
  exact h.symm

lemma pathMatSigned_adj (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    pathMatSigned k n i ⟨i.val + 1, hi⟩ = -MvPolynomial.X (i, ⟨i.val + 1, hi⟩) := by
  have h := congrFun (congrFun (pathMat_map_negVars k n) i) ⟨i.val + 1, hi⟩
  simp only [Matrix.map_apply, pathMat_adj k i hi, negVars_X] at h
  exact h.symm

/-- ① Characteristic-free diagonal redundancy syzygy: `t_{ij} P^{(k)}_{aa} - t_{ij} P^{(k)}_{bb} = 0`. -/
theorem prop_3_syzygy_diag (k : Type*) [CommRing k] {n : ℕ}
    (i j a b : Fin n) :
    MvPolynomial.X (i, j) * pathMatSigned k n a a -
      MvPolynomial.X (i, j) * pathMatSigned k n b b = 0 := by
  rw [pathMatSigned_diag, pathMatSigned_diag, sub_self]

/-- ② Characteristic-free adjacent-edge swap syzygy:
`t_{i,i+1} P^{(k)}_{l,l+1} - t_{l,l+1} P^{(k)}_{i,i+1} = 0`. -/
theorem prop_3_syzygy_adj (k : Type*) [CommRing k] {n : ℕ}
    (i l : Fin n) (hi : i.val + 1 < n) (hl : l.val + 1 < n) :
    MvPolynomial.X (i, ⟨i.val + 1, hi⟩) * pathMatSigned k n l ⟨l.val + 1, hl⟩ -
      MvPolynomial.X (l, ⟨l.val + 1, hl⟩) * pathMatSigned k n i ⟨i.val + 1, hi⟩ = 0 := by
  rw [pathMatSigned_adj k l hl, pathMatSigned_adj k i hi]; ring

/-- ③ Characteristic-free long-path syzygy: for every `a < c`,
`∑_{a < b < c} (t_{ab} P^{(k)}_{bc} - t_{bc} P^{(k)}_{ab}) = 0`. -/
theorem prop_3_syzygy_long (k : Type*) [CommRing k] {n : ℕ}
    (a c : Fin n) (hac : a < c) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c),
      (MvPolynomial.X (a, b) * pathMatSigned k n b c -
        MvPolynomial.X (b, c) * pathMatSigned k n a b) = 0 := by
  have hL : ∑ b : Fin n, strictUpperU k n a b * pathMatSigned k n b c = -pathMatSigned k n a c := by
    have h0 : pathMatSigned k n + strictUpperU k n * pathMatSigned k n = 1 := by
      simpa only [Matrix.add_mul, Matrix.one_mul] using one_add_U_mul_pathMatSigned k n
    have h1 := congrFun (congrFun h0 a) c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, ne_of_lt hac, ite_false] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hR : ∑ b : Fin n, pathMatSigned k n a b * strictUpperU k n b c = -pathMatSigned k n a c := by
    have h0 : pathMatSigned k n + pathMatSigned k n * strictUpperU k n = 1 := by
      simpa only [Matrix.mul_add, Matrix.mul_one] using pathMatSigned_mul_one_add_U k n
    have h1 := congrFun (congrFun h0 a) c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, ne_of_lt hac, ite_false] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hP0 : ∀ x y : Fin n, y < x → pathMatSigned k n x y = 0 := fun x y hxy => by
    have h := congrFun (congrFun (pathMat_map_negVars k n) x) y
    simp only [Matrix.map_apply] at h
    rw [← h]
    have h0 : pathMat k n x y = 0 := by
      simp only [pathMat, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hxy' : y.val < x.val := hxy
      exact strictUpperU_pow_apply_eq_zero k n r x y (by omega)
    rw [h0, map_zero]
  have hL_split : ∑ b : Fin n, strictUpperU k n a b * pathMatSigned k n b c =
      MvPolynomial.X (a, c) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c),
          MvPolynomial.X (a, b) * pathMatSigned k n b c := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have hc_term : strictUpperU k n a c * pathMatSigned k n c c = MvPolynomial.X (a, c) := by
      simp [strictUpperU, hac, pathMatSigned_diag]
    rw [hc_term]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun b : Fin n => a < b ∧ b < c))
        (s₂ := Finset.univ.erase c)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp [strictUpperU, hb.1]
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_erase.mpr ⟨ne_of_lt hb.2, Finset.mem_univ b⟩
    · intro b hb hnot
      rw [Finset.mem_erase] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
      rcases hnot with hle | hge
      · simp [strictUpperU, not_lt.mpr hle]
      · have hgt : c < b := lt_of_le_of_ne hge (Ne.symm hb.1)
        rw [hP0 b c hgt, mul_zero]
  have hR_split : ∑ b : Fin n, pathMatSigned k n a b * strictUpperU k n b c =
      MvPolynomial.X (a, c) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c),
          MvPolynomial.X (b, c) * pathMatSigned k n a b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have ha_term : pathMatSigned k n a a * strictUpperU k n a c = MvPolynomial.X (a, c) := by
      simp [strictUpperU, hac, pathMatSigned_diag]
    rw [ha_term]
    congr 1
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun b : Fin n => a < b ∧ b < c))
        (s₂ := Finset.univ.erase a)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp [strictUpperU, hb.2, mul_comm]
    · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_erase.mpr ⟨ne_of_gt hb.1, Finset.mem_univ b⟩
    · intro b hb hnot
      rw [Finset.mem_erase] at hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hnot
      rcases hnot with hle | hge
      · have hlt : b < a := lt_of_le_of_ne hle hb.1
        rw [hP0 a b hlt, zero_mul]
      · simp [strictUpperU, not_lt.mpr hge]
  rw [Finset.sum_sub_distrib]
  have heq : MvPolynomial.X (a, c) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c), MvPolynomial.X (a, b) * pathMatSigned k n b c =
      MvPolynomial.X (a, c) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b < c), MvPolynomial.X (b, c) * pathMatSigned k n a b := by
    rw [← hL_split, ← hR_split, hL, hR]
  exact sub_eq_zero.mpr (add_left_cancel heq)

/-- Explicit 3-family signed syzygy basis vectors in `Edge n × PairLE n → k`. -/
noncomputable def syzBasisVec (k : Type*) [CommRing k] {n : ℕ} (hn : 2 ≤ n) :
    DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n → (Edge n × PairLE n → k)
  | Sum.inl (e, ⟨a, _⟩) => fun x =>
      if x = (e, ⟨(a, a), le_refl _⟩) then 1
      else if x = (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩) then -1
      else 0
  | Sum.inr (Sum.inl ⟨(i, l), _⟩) => fun x =>
      let ei : Edge n := ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩
      let el : Edge n := ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val < l.val + 1; omega⟩
      if x = (ei, ⟨el.1, le_of_lt el.2⟩) then 1
      else if x = (el, ⟨ei.1, le_of_lt ei.2⟩) then -1
      else 0
  | Sum.inr (Sum.inr ⟨(a, c'), _⟩) => fun x =>
      if x.1.1.1 = a ∧ x.1.1.2 = x.2.1.1 ∧ x.2.1.2 = c' ∧ a < x.1.1.2 ∧ x.1.1.2 < c' then 1
      else if x.2.1.1 = a ∧ x.2.1.2 = x.1.1.1 ∧ x.1.1.2 = c' ∧ a < x.1.1.1 ∧ x.1.1.1 < c' then -1
      else 0

lemma syzBasisVec_mem_ker (k : Type*) [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    (idx : DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n) :
    syzBasisVec k hn idx ∈ LinearMap.ker (linMapEffSigned k n) := by
  classical
  rw [LinearMap.mem_ker]
  rcases idx with ⟨e, ⟨a, ha⟩⟩ | ⟨⟨i, l⟩, hil⟩ | ⟨⟨a, c'⟩, hspan⟩
  · -- ① Diagonal redundancy
    let x1 : Edge n × PairLE n := (e, ⟨(a, a), le_refl _⟩)
    let x0 : Edge n × PairLE n := (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩)
    have hx10 : x1 ≠ x0 := fun h => ha (congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h)
    simp only [linMapEffSigned, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx10.symm, Finset.mem_univ x0⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase x1).erase x0,
        MvPolynomial.C (syzBasisVec k hn (Sum.inl (e, ⟨a, ha⟩)) x) *
          (MvPolynomial.X x.1.1 * pathMatSigned k n x.2.1.1 x.2.1.2) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp [syzBasisVec, x1, x0, hx.1, hx.2.1]
    rw [hrest, add_zero]
    have hv1 : syzBasisVec k hn (Sum.inl (e, ⟨a, ha⟩)) x1 = 1 := by simp [syzBasisVec, x1]
    have hv0 : syzBasisVec k hn (Sum.inl (e, ⟨a, ha⟩)) x0 = -1 := by simp [syzBasisVec, x1, x0, hx10.symm]
    rw [hv1, hv0, map_one, map_neg, map_one, one_mul, neg_mul, one_mul, ← sub_eq_add_neg]
    exact prop_3_syzygy_diag k e.1.1 e.1.2 a ⟨0, by omega⟩
  · -- ② Adjacent-edge swap
    let ei : Edge n := ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩
    let el : Edge n := ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val < l.val + 1; omega⟩
    let x1 : Edge n × PairLE n := (ei, ⟨el.1, le_of_lt el.2⟩)
    let x2 : Edge n × PairLE n := (el, ⟨ei.1, le_of_lt ei.2⟩)
    have hx12 : x1 ≠ x2 := fun h => ne_of_lt hil (Fin.ext (congrArg (fun x : Edge n × PairLE n => x.1.1.1.val) h))
    simp only [linMapEffSigned, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx12.symm, Finset.mem_univ x2⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase x1).erase x2,
        MvPolynomial.C (syzBasisVec k hn (Sum.inr (Sum.inl ⟨(i, l), hil⟩)) x) *
          (MvPolynomial.X x.1.1 * pathMatSigned k n x.2.1.1 x.2.1.2) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp [syzBasisVec, x1, x2, ei, el, hx.1, hx.2.1]
    rw [hrest, add_zero]
    have hv1 : syzBasisVec k hn (Sum.inr (Sum.inl ⟨(i, l), hil⟩)) x1 = 1 := by simp [syzBasisVec, x1, ei, el]
    have hv2 : syzBasisVec k hn (Sum.inr (Sum.inl ⟨(i, l), hil⟩)) x2 = -1 := by
      simp [syzBasisVec, x1, x2, ei, el, hx12.symm]
    rw [hv1, hv2, map_one, map_neg, map_one, one_mul, neg_mul, one_mul, ← sub_eq_add_neg]
    exact prop_3_syzygy_adj k ⟨i.val, by omega⟩ ⟨l.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  · -- ③ Long-path syzygy
    dsimp at hspan
    have hL := prop_3_syzygy_long k a c' (by change a.val < c'.val; omega)
    rw [← hL, Finset.sum_sub_distrib]
    simp only [linMapEffSigned, LinearMap.coe_mk, AddHom.coe_mk]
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
      obtain ⟨b2, hb2, hEq⟩ := hx2
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      simp only [g1, g2, hb1, hb2, and_self, dite_true] at hEq
      have ha1 := congrArg (fun x : Edge n × PairLE n => x.1.1.1) hEq
      dsimp at ha1; exact ne_of_lt hb2.1 ha1.symm
    have hsub : S1.image g1 ∪ S1.image g2 ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hv : syzBasisVec k hn (Sum.inr (Sum.inr ⟨(a, c'), hspan⟩)) (g1 b) = 1 := by
            simp [g1, hb, syzBasisVec]
          rw [hv, map_one, one_mul]
          simp [g1, hb]
        · intro b1 hb1 b2 hb2 hEq
          rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
          have hb1' : a < b1 ∧ b1 < c' := hb1.2
          have hb2' : a < b2 ∧ b2 < c' := hb2.2
          simp only [g1, hb1', hb2'] at hEq
          exact congrArg (fun x : Edge n × PairLE n => x.1.1.2) hEq
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun b hb => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnot1 : ¬ (b = a ∧ c' = a ∧ b = c' ∧ a < c' ∧ c' < c') := fun h => ne_of_lt hb.1 h.1.symm
          have hv : syzBasisVec k hn (Sum.inr (Sum.inr ⟨(a, c'), hspan⟩)) (g2 b) = -1 := by
            simp [g2, hb, syzBasisVec]
          rw [hv, map_neg, map_one, neg_mul, one_mul]
          simp [g2, hb]
        · intro b1 hb1 b2 hb2 hEq
          rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
          have hb1' : a < b1 ∧ b1 < c' := hb1.2
          have hb2' : a < b2 ∧ b2 < c' := hb2.2
          simp only [g2, hb1', hb2'] at hEq
          exact congrArg (fun x : Edge n × PairLE n => x.1.1.1) hEq
    · intro x _ hx
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
      have hnot1 : ¬ (x.1.1.1 = a ∧ x.1.1.2 = x.2.1.1 ∧ x.2.1.2 = c' ∧ a < x.1.1.2 ∧ x.1.1.2 < c') := by
        rintro ⟨h1, h2, h3, h4, h5⟩
        apply hx.1 x.1.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h5⟩)
        simp only [g1, h4, h5, and_self, dite_true]
        exact Prod.ext (Subtype.ext (Prod.ext h1.symm rfl)) (Subtype.ext (Prod.ext h2 h3.symm))
      have hnot2 : ¬ (x.2.1.1 = a ∧ x.2.1.2 = x.1.1.1 ∧ x.1.1.2 = c' ∧ a < x.1.1.1 ∧ x.1.1.1 < c') := by
        rintro ⟨h1, h2, h3, h4, h5⟩
        apply hx.2 x.1.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, h5⟩)
        simp only [g2, h4, h5, and_self, dite_true]
        exact Prod.ext (Subtype.ext (Prod.ext rfl h3.symm)) (Subtype.ext (Prod.ext h1.symm h2.symm))
      have hv : syzBasisVec k hn (Sum.inr (Sum.inr ⟨(a, c'), hspan⟩)) x = 0 := by
        simp [syzBasisVec, hnot1, hnot2]
      rw [hv, map_zero, zero_mul]

/-! ## Section 3: Characteristic-Free Bijectivity, Explicit Basis & Exact Kernel Dimension -/

/-- Characteristic-free coordinate projection from `ker(linMapEffSigned k n)` onto the
3-family index space `DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n`. -/
noncomputable def kerProjSigned (k : Type*) [CommRing k] (n : ℕ) :
    LinearMap.ker (linMapEffSigned k n) →ₗ[k] (DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n → k) where
  toFun c := fun
    | Sum.inl (e, ⟨a, _⟩) => c.1 (e, ⟨(a, a), le_refl _⟩)
    | Sum.inr (Sum.inl ⟨(i, l), _⟩) =>
        c.1 (⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩,
             ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val ≤ l.val + 1; omega⟩)
    | Sum.inr (Sum.inr ⟨(a, c'), h⟩) =>
        c.1 (⟨(a, ⟨a.val + 1, by dsimp at h; omega⟩), by change a.val < a.val + 1; omega⟩,
             ⟨(⟨a.val + 1, by dsimp at h; omega⟩, c'), by change a.val + 1 ≤ c'.val; dsimp at h; omega⟩)
  map_add' _ _ := by ext x; rcases x with ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl
  map_smul' _ _ := by ext x; rcases x with ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

lemma kerProj_injective_charFree (k : Type*) [CommRing k] (n : ℕ) (hn : 2 ≤ n) :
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
  -- Step 1: All diagonal entries vanish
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
  -- Step 2: Degree-2 coefficients give `c (e, e) = 0` and skew-symmetry `c (e1, e2) = -c (e2, e1)`
  have hskew : ∀ (e1 e2 : Edge n),
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = if e1 = e2 then 0 else -c (e2, ⟨e1.1, le_of_lt e1.2⟩) := by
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
        · have hmem : e1.1 ∈ (Finsupp.single e1.1 2).support := by rw [Finsupp.mem_support_iff]; simp
          have hsub : Finsupp.single e1.1 2 - Finsupp.single e1.1 1 = Finsupp.single e1.1 1 := by
            ext p; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
          simp [hsub, pathMat_coeff_single k e1.1.1 e1.1.2 e1.2]
        · rintro ⟨e', ⟨⟨u, v⟩, huv⟩⟩ _ hne
          by_cases he : e' = e1
          · subst e'
            by_cases huv_eq : u = v
            · subst huv_eq; rw [hdiag0 e1 u, zero_mul]
            · have hlt : u < v := lt_of_le_of_ne huv huv_eq
              have hmem : e1.1 ∈ (Finsupp.single e1.1 2).support := by rw [Finsupp.mem_support_iff]; simp
              have hsub : Finsupp.single e1.1 2 - Finsupp.single e1.1 1 = Finsupp.single e1.1 1 := by
                ext p; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
              have hne_uv : e1.1 ≠ (u, v) := fun h => hne (Prod.ext rfl (Subtype.ext h.symm))
              simp only [hmem, ite_true, hsub, pathMat_coeff_single k u v hlt, hne_uv, ite_false, mul_zero]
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
      have hmem1 : e1.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support := by
        rw [Finsupp.mem_support_iff]; simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true]; omega
      have hmem2 : e2.1 ∈ (Finsupp.single e1.1 1 + Finsupp.single e2.1 1).support := by
        rw [Finsupp.mem_support_iff]; simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true]; omega
      have hsub1 : Finsupp.single e1.1 1 + Finsupp.single e2.1 1 - Finsupp.single e1.1 1 = Finsupp.single e2.1 1 := by
        ext p; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases h1p : e1.1 = p <;> by_cases h2p : e2.1 = p <;> simp [h1p, h2p]
      have hsub2 : Finsupp.single e1.1 1 + Finsupp.single e2.1 1 - Finsupp.single e2.1 1 = Finsupp.single e1.1 1 := by
        ext p; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases h1p : e1.1 = p <;> by_cases h2p : e2.1 = p <;> simp [h1p, h2p]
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
        rw [ht1, ht2, hrest, add_zero]
      rw [hsum] at h1
      exact eq_neg_of_add_eq_zero_left h1
  -- All adjacent-adjacent entries vanish
  have hadj_adj : ∀ (e1 e2 : Edge n), e1.1.2.val = e1.1.1.val + 1 → e2.1.2.val = e2.1.1.val + 1 →
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = 0 := by
    intro e1 e2 h1 h2
    by_cases heq : e1 = e2
    · rw [hskew e1 e2]; simp [heq]
    · have hne : e1.1.1.val ≠ e2.1.1.val := fun h => heq (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext (by omega))))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpair : (e1, (⟨e2.1, le_of_lt e2.2⟩ : PairLE n)) =
            (⟨(⟨e1.1.1.val, by omega⟩, ⟨e1.1.1.val + 1, by omega⟩), by change e1.1.1.val < e1.1.1.val + 1; omega⟩,
             ⟨(⟨e2.1.1.val, by omega⟩, ⟨e2.1.1.val + 1, by omega⟩), by change e2.1.1.val ≤ e2.1.1.val + 1; omega⟩) :=
          Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext h1))) (Subtype.ext (Prod.ext rfl (Fin.ext h2)))
        rw [hpair]; exact hproj_adj ⟨e1.1.1.val, by omega⟩ ⟨e2.1.1.val, by omega⟩ hlt
      · rw [hskew e1 e2]; simp only [heq, ite_false]
        have hpair : (e2, (⟨e1.1, le_of_lt e1.2⟩ : PairLE n)) =
            (⟨(⟨e2.1.1.val, by omega⟩, ⟨e2.1.1.val + 1, by omega⟩), by change e2.1.1.val < e2.1.1.val + 1; omega⟩,
             ⟨(⟨e1.1.1.val, by omega⟩, ⟨e1.1.1.val + 1, by omega⟩), by change e1.1.1.val ≤ e1.1.1.val + 1; omega⟩) :=
          Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext h2))) (Subtype.ext (Prod.ext rfl (Fin.ext h1)))
        rw [hpair, hproj_adj ⟨e2.1.1.val, by omega⟩ ⟨e1.1.1.val, by omega⟩ hgt, neg_zero]
  -- Step 3: All adjacent × non-adjacent entries vanish
  have hadj_nonadj : ∀ (e1 e2 : Edge n), e1.1.2.val = e1.1.1.val + 1 → e2.1.1.val + 2 ≤ e2.1.2.val →
      c (e1, ⟨e2.1, le_of_lt e2.2⟩) = 0 := by
    intro e1 e2 h1 h2
    by_cases hleft : e1.1.1.val + 1 = e2.1.1.val
    · have hspan : e1.1.1.val + 3 ≤ e2.1.2.val := by omega
      have hpair : (e1, (⟨e2.1, le_of_lt e2.2⟩ : PairLE n)) =
          (⟨(e1.1.1, ⟨e1.1.1.val + 1, by omega⟩), by change e1.1.1.val < e1.1.1.val + 1; omega⟩,
           ⟨(⟨e1.1.1.val + 1, by omega⟩, e2.1.2), by change e1.1.1.val + 1 ≤ e2.1.2.val; omega⟩) :=
        Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext h1))) (Subtype.ext (Prod.ext (Fin.ext hleft.symm) rfl))
      rw [hpair]; exact hproj_long e1.1.1 e2.1.2 hspan
    · let m : (Fin n × Fin n) →₀ ℕ := Finsupp.single e1.1 1 + chainMon e2.1.1 e2.1.2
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
      · rw [hskew e1 e2]; simp [heq]
      · rw [hskew e1 e2]; simp only [heq, ite_false]
        by_cases h1' : e1.1.2.val = e1.1.1.val + 1
        · rw [hadj_adj e2 e1 h2 h1', neg_zero]
        · rw [hadj_nonadj e2 e1 h2 (by have : e1.1.1.val < e1.1.2.val := e1.2; omega), neg_zero]
  -- Step 4: Non-adjacent × non-adjacent entries vanish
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

lemma kerProjSigned_syzBasisVec (k : Type*) [CommRing k] {n : ℕ} (hn : 2 ≤ n)
    (idx : DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n) :
    kerProjSigned k n ⟨syzBasisVec k hn idx, syzBasisVec_mem_ker k hn idx⟩ =
      Pi.single idx (1 : k) := by
  classical
  ext idx2
  rcases idx with ⟨e, ⟨a, ha⟩⟩ | ⟨⟨i, l⟩, hil⟩ | ⟨⟨a, c'⟩, hspan⟩
  · -- ① Diagonal redundancy
    rcases idx2 with ⟨e', ⟨a', ha'⟩⟩ | ⟨⟨i', l'⟩, hil'⟩ | ⟨⟨a', c''⟩, hspan'⟩
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, syzBasisVec]
      by_cases h : (e', (⟨a', ha'⟩ : { a : Fin n // a.val ≠ 0 })) = (e, ⟨a, ha⟩)
      · rcases Prod.ext_iff.mp h with ⟨rfl, ha_eq⟩
        have : a' = a := congrArg Subtype.val ha_eq
        subst this; simp
      · have hne1 : (e', (⟨(a', a'), le_refl _⟩ : PairLE n)) ≠ (e, ⟨(a, a), le_refl _⟩) := fun heq =>
          h (Prod.ext (congrArg (fun x : Edge n × PairLE n => x.1) heq)
            (Subtype.ext (congrArg (fun x : Edge n × PairLE n => x.2.1.1) heq)))
        have hne0 : (e', (⟨(a', a'), le_refl _⟩ : PairLE n)) ≠ (e, ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_refl _⟩) := fun heq =>
          ha' (congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) heq)
        simp [h, hne1, hne0]
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        syzBasisVec, reduceCtorEq, ite_false]
      have hne1 : ∀ p : Fin n, (⟨(⟨l'.val, by omega⟩, ⟨l'.val + 1, by omega⟩), by change l'.val ≤ l'.val + 1; omega⟩ : PairLE n) ≠ ⟨(p, p), le_refl _⟩ := fun p heq => by
        have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
        have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
        dsimp at h1 h2; omega
      simp [Prod.ext_iff, hne1]
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        syzBasisVec, reduceCtorEq, ite_false]
      dsimp at hspan'
      have hne1 : ∀ p : Fin n, (⟨(⟨a'.val + 1, by omega⟩, c''), by change a'.val + 1 ≤ c''.val; omega⟩ : PairLE n) ≠ ⟨(p, p), le_refl _⟩ := fun p heq => by
        have h1 := congrArg (fun q : PairLE n => q.1.1.val) heq
        have h2 := congrArg (fun q : PairLE n => q.1.2.val) heq
        dsimp at h1 h2; omega
      simp [Prod.ext_iff, hne1]
  · -- ② Adjacent-edge swap
    let ei : Edge n := ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val < i.val + 1; omega⟩
    let el : Edge n := ⟨(⟨l.val, by omega⟩, ⟨l.val + 1, by omega⟩), by change l.val < l.val + 1; omega⟩
    rcases idx2 with ⟨e', ⟨a', ha'⟩⟩ | ⟨⟨i', l'⟩, hil'⟩ | ⟨⟨a', c''⟩, hspan'⟩
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        syzBasisVec, reduceCtorEq, ite_false]
      split_ifs with h1 h2
      · exfalso
        have ha1 := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h1
        have ha2 := congrArg (fun x : Edge n × PairLE n => x.2.1.2.val) h1
        dsimp [el] at ha1 ha2; omega
      · exfalso
        have ha1 := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h2
        have ha2 := congrArg (fun x : Edge n × PairLE n => x.2.1.2.val) h2
        dsimp [ei] at ha1 ha2; omega
      · rfl
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, syzBasisVec]
      by_cases h : (⟨(i', l'), hil'⟩ : AdjPairIdx n) = ⟨(i, l), hil⟩
      · have hi' : i' = i := congrArg (fun p : AdjPairIdx n => p.1.1) h
        have hl' : l' = l := congrArg (fun p : AdjPairIdx n => p.1.2) h
        subst hi'; subst hl'; simp
      · simp only [Sum.inr.injEq, Sum.inl.injEq, h, ite_false]
        split_ifs with h1 h2
        · exfalso
          have h1' : i'.val = i.val := congrArg (fun x : Edge n × PairLE n => x.1.1.1.val) h1
          have h2' : l'.val = l.val := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h1
          exact h (Subtype.ext (Prod.ext (Fin.ext h1') (Fin.ext h2')))
        · exfalso
          have h1' : i'.val = l.val := congrArg (fun x : Edge n × PairLE n => x.1.1.1.val) h2
          have h2' : l'.val = i.val := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h2
          have : i.val < l.val := hil; have : i'.val < l'.val := hil'; omega
        · rfl
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        syzBasisVec, Sum.inr.injEq, reduceCtorEq, ite_false]
      dsimp at hspan'
      split_ifs with h1 h2
      · exfalso
        have ha1 := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h1
        have ha2 := congrArg (fun x : Edge n × PairLE n => x.2.1.2.val) h1
        dsimp [el] at ha1 ha2; omega
      · exfalso
        have ha1 := congrArg (fun x : Edge n × PairLE n => x.2.1.1.val) h2
        have ha2 := congrArg (fun x : Edge n × PairLE n => x.2.1.2.val) h2
        dsimp [ei] at ha1 ha2; omega
      · rfl
  · -- ③ Long-path syzygy
    dsimp at hspan
    rcases idx2 with ⟨e', ⟨a', ha'⟩⟩ | ⟨⟨i', l'⟩, hil'⟩ | ⟨⟨a', c''⟩, hspan'⟩
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        syzBasisVec, reduceCtorEq, ite_false]
      have hnot1 : ¬ (e'.1.1 = a ∧ e'.1.2 = a' ∧ a' = c' ∧ a < e'.1.2 ∧ e'.1.2 < c') := fun h => by
        have : e'.1.2.val < c'.val := h.2.2.2.2; rw [h.2.1, h.2.2.1] at this; omega
      have hnot2 : ¬ (a' = a ∧ a' = e'.1.1 ∧ e'.1.2 = c' ∧ a < e'.1.1 ∧ e'.1.1 < c') := fun h => by
        have : a.val < e'.1.1.val := h.2.2.2.1; rw [← h.2.1, h.1] at this; omega
      simp [hnot1, hnot2]
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        syzBasisVec, Sum.inr.injEq, reduceCtorEq, ite_false]
      split_ifs with h1 h2
      · exfalso
        rcases h1 with ⟨ha1, ha2, ha3, _, _⟩
        have h1' := congrArg Fin.val ha1; have h2' := congrArg Fin.val ha2; have h3' := congrArg Fin.val ha3
        dsimp at h1' h2' h3'; omega
      · exfalso
        rcases h2 with ⟨_, ha2, _, _, _⟩
        have h2' := congrArg Fin.val ha2; have : i'.val < l'.val := hil'; dsimp at h2'; omega
      · rfl
    · simp only [kerProjSigned, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, syzBasisVec]
      dsimp at hspan'
      by_cases h : (⟨(a', c''), hspan'⟩ : LongSpanIdx n) = ⟨(a, c'), hspan⟩
      · have ha' : a' = a := congrArg (fun p : LongSpanIdx n => p.1.1) h
        have hc'' : c'' = c' := congrArg (fun p : LongSpanIdx n => p.1.2) h
        subst a'; subst c''
        have hlt1 : a < ⟨a.val + 1, by omega⟩ := by change a.val < a.val + 1; omega
        have hlt2 : (⟨a.val + 1, by omega⟩ : Fin n) < c' := by change a.val + 1 < c'.val; omega
        simp [hlt1, hlt2]
      · simp only [Sum.inr.injEq, h, ite_false]
        split_ifs with h1 h2
        · exfalso
          rcases h1 with ⟨ha1, _, ha3, _, _⟩
          exact h (Subtype.ext (Prod.ext ha1 ha3))
        · exfalso
          rcases h2 with ⟨_, ha2, _, _, _⟩
          have := congrArg Fin.val ha2; omega
        · rfl

lemma kerProjSigned_eq_kerProj (k : Type*) [CommRing k] (n : ℕ)
    (x : LinearMap.ker (linMapEffSigned k n)) :
    kerProjSigned k n x = kerProj k n ⟨x.1, (ker_linMapEffSigned_eq k n) ▸ x.2⟩ := by
  ext idx
  rcases idx with ⟨_, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

lemma kerProjSigned_bijective (k : Type*) [CommRing k] (n : ℕ) (hn : 2 ≤ n) :
    Function.Bijective (kerProjSigned k n) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [kerProjSigned_eq_kerProj, kerProjSigned_eq_kerProj] at hxy
    have h1 := kerProj_injective_charFree k n hn hxy
    exact Subtype.ext (congrArg (fun z : LinearMap.ker (linMapEff k n) => z.1) h1)
  · intro y
    refine ⟨∑ idx : DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n,
      y idx • ⟨syzBasisVec k hn idx, syzBasisVec_mem_ker k hn idx⟩, ?_⟩
    rw [map_sum]
    ext idx0
    simp only [map_smul, kerProjSigned_syzBasisVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq]

/-- Characteristic-free linear equivalence between `ker(ℒ_eff^{(k)})` and the 3-family index space. -/
noncomputable def kerEquivSigned (k : Type*) [CommRing k] (n : ℕ) (hn : 2 ≤ n) :
    LinearMap.ker (linMapEffSigned k n) ≃ₗ[k] (DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n → k) :=
  LinearEquiv.ofBijective (kerProjSigned k n) (kerProjSigned_bijective k n hn)

/-- **Proposition 3 (Explicit Signed Syzygy Basis of `ker(ℒ_eff^{(k)})`)**:
The three signed syzygy families form an explicit `k`-basis of `ker(ℒ_eff^{(k)})` over ANY field `k`. -/
noncomputable def prop_3_kernel_basis (k : Type*) [Field k] (n : ℕ) (hn : 2 ≤ n) :
    Module.Basis (DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n) k (LinearMap.ker (linMapEffSigned k n)) :=
  (Pi.basisFun k (DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n)).map (kerEquivSigned k n hn).symm

/-- Every basis vector of `prop_3_kernel_basis` is literally the corresponding signed syzygy vector. -/
theorem prop_3_kernel_basis_apply (k : Type*) [Field k] (n : ℕ) (hn : 2 ≤ n)
    (idx : DiagIdx n ⊕ AdjPairIdx n ⊕ LongSpanIdx n) :
    (prop_3_kernel_basis k n hn idx : Edge n × PairLE n → k) = syzBasisVec k hn idx := by
  classical
  have h : prop_3_kernel_basis k n hn idx = ⟨syzBasisVec k hn idx, syzBasisVec_mem_ker k hn idx⟩ := by
    apply (kerEquivSigned k n hn).injective
    simp only [prop_3_kernel_basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
      Pi.basisFun_apply]
    change Pi.single idx 1 = kerProjSigned k n ⟨syzBasisVec k hn idx, syzBasisVec_mem_ker k hn idx⟩
    exact (kerProjSigned_syzBasisVec k hn idx).symm
  exact congrArg Subtype.val h

/-- **Proposition 3 (Part 1 — Characteristic-Free Exact Kernel Dimension)**:
For ANY field `k` (arbitrary characteristic) and any `n ≥ 2`:
`dim_k ker(ℒ_eff^{(k)}) = (n^3 + 8 - 7*n) / 2`. -/
theorem prop_3_kernel_finrank (k : Type*) [Field k] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank k (LinearMap.ker (linMapEffSigned k n)) = (n ^ 3 + 8 - 7 * n) / 2 := by
  rw [(kerEquivSigned k n hn).finrank_eq, Module.finrank_pi,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
      card_Edge n, card_Edge (n - 1), card_LongSpanIdx n]
  have hcard_nz : Fintype.card { a : Fin n // a.val ≠ 0 } = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card { a : Fin n // a.val = 0 } = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨⟨0, by omega⟩, rfl⟩, fun ⟨a, ha⟩ => Subtype.ext (Fin.ext ha)⟩
    rw [h1]
  rw [hcard_nz]
  have harith := prop_4_kernel_decomp_arith n hn
  omega

/-! ## Section 4: Geometric Corollary — Affine Determinant Fano Tangent Space & Non-Reducedness -/

/-- Jacobi's first-order determinant identity over the dual numbers `TrivSqZeroExt R R`:
`det(I_n + ε M) = inl 1 + inr (tr M)` for ANY commutative ring `R` and ANY `n × n` matrix `M`. -/
lemma det_one_add_inr {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (1 + M.map (TrivSqZeroExt.inr (R := R) (M := R))).det =
      TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr M.trace := by
  rw [Matrix.det_apply]
  have hoff : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 →
      ∏ i : Fin n, (1 + M.map (TrivSqZeroExt.inr (R := R) (M := R))) (σ i) i = 0 := by
    intro σ hσ
    have hex1 : ∃ i1 : Fin n, σ i1 ≠ i1 := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    rcases hex1 with ⟨i1, hi1⟩
    let i2 : Fin n := σ i1
    have hi12 : i1 ≠ i2 := hi1.symm
    have hi2 : σ i2 ≠ i2 := fun h => hi1 (σ.injective h)
    have hmem1 : i1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hmem2 : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem1, ← Finset.mul_prod_erase _ _ hmem2, ← mul_assoc]
    have hf1 : (1 + M.map (TrivSqZeroExt.inr (R := R) (M := R))) (σ i1) i1 = TrivSqZeroExt.inr (M (σ i1) i1) := by
      simp [hi1]
    have hf2 : (1 + M.map (TrivSqZeroExt.inr (R := R) (M := R))) (σ i2) i2 = TrivSqZeroExt.inr (M (σ i2) i2) := by
      simp [hi2]
    rw [hf1, hf2, TrivSqZeroExt.inr_mul_inr, zero_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq]
    have hprod : ∀ s : Finset (Fin n),
        ∏ i ∈ s, (TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (M i i)) =
          TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (∑ i ∈ s, M i i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [TrivSqZeroExt.inl_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
        simp only [add_mul, mul_add, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr,
          TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr, one_mul, add_zero,
          MulOpposite.op_one, one_smul, ← TrivSqZeroExt.inr_add, add_assoc]
    have heq_f : ∀ i : Fin n,
        (1 + M.map (TrivSqZeroExt.inr (R := R) (M := R))) i i =
          TrivSqZeroExt.inl (1 : R) + TrivSqZeroExt.inr (M i i) := fun i => by
      simp [TrivSqZeroExt.inl_one]
    simp only [heq_f, hprod, Matrix.trace, Matrix.diag]
  · intro σ _ hσ; rw [hoff σ hσ, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lower-triangular `n × n` matrices over `k` as a `k`-submodule `M_n^≤(k) ≅ M_n(k) / u_n`. -/
def LowerTriSubmodule (k : Type*) [CommRing k] (n : ℕ) :
    Submodule k (Matrix (Fin n) (Fin n) k) where
  carrier := { D | ∀ i j : Fin n, i < j → D i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' r {A} hA i j hij := by simp [hA i j hij]

/-- Linear matrix function `Y(t) = ∑_{e ∈ Edge n} t_e D_e ∈ M_n(k[t_{ij}])`. -/
noncomputable def linearMatFn (k : Type*) [CommRing k] (n : ℕ)
    (D : Edge n → LowerTriSubmodule k n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
  ∑ e : Edge n, (MvPolynomial.X e.1 : MvPolynomial (Fin n × Fin n) k) • (D e).1.map MvPolynomial.C

/-- Canonical `k`-linear equivalence `(Edge n → M_n^≤(k)) ≃ₗ[k] (Edge n × PairLE n → k)`
mapping `D ↦ ((e, (a, b)) ↦ (D e)_{b, a})`. -/
noncomputable def lowerTriHomEquiv (k : Type*) [CommRing k] (n : ℕ) :
    (Edge n → LowerTriSubmodule k n) ≃ₗ[k] (Edge n × PairLE n → k) where
  toFun D x := (D x.1).1 x.2.1.2 x.2.1.1
  invFun c e :=
    ⟨Matrix.of fun i j => if h : j ≤ i then c (e, ⟨(j, i), h⟩) else 0, by
      intro i j hij; simp [not_le.mpr hij]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := by
    ext e i j
    by_cases h : j ≤ i
    · simp [h]
    · simp [h, (D e).2 i j (lt_of_not_ge h)]
  right_inv c := by
    ext ⟨e, ⟨⟨a, b⟩, hab⟩⟩; simp [hab]

lemma trace_pathMatSigned_mul_linearMatFn (k : Type*) [CommRing k] (n : ℕ)
    (D : Edge n → LowerTriSubmodule k n) :
    (pathMatSigned k n * linearMatFn k n D).trace =
      linMapEffSigned k n (lowerTriHomEquiv k n D) := by
  simp only [linearMatFn, linMapEffSigned, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_sum, Matrix.trace, Matrix.diag, Matrix.sum_apply,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  change _ = ∑ x : Edge n × PairLE n, MvPolynomial.C ((D x.1).1 x.2.1.2 x.2.1.1) *
    (MvPolynomial.X x.1.1 * pathMatSigned k n x.2.1.1 x.2.1.2)
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  symm
  let ι : PairLE n → Fin n × Fin n := Subtype.val
  have hImg : ∑ p : PairLE n, MvPolynomial.C ((D e).1 p.1.2 p.1.1) *
        (MvPolynomial.X e.1 * pathMatSigned k n p.1.1 p.1.2) =
      ∑ p ∈ Finset.univ.image ι,
        MvPolynomial.X e.1 * (pathMatSigned k n p.1 p.2 * MvPolynomial.C ((D e).1 p.2 p.1)) := by
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hImg]
  refine Finset.sum_subset (Finset.subset_univ _) fun ⟨a, b⟩ _ hnot => ?_
  have hlt : b < a := by
    by_contra hle; apply hnot
    exact Finset.mem_image.mpr ⟨⟨(a, b), not_lt.mp hle⟩, Finset.mem_univ _, rfl⟩
  rw [(D e).2 b a hlt, map_zero, mul_zero, mul_zero]

/-- First-order determinant expansion of `I_n + U(t) + ε Y(t)` over the dual numbers
`TrivSqZeroExt (MvPolynomial (Fin n × Fin n) k) (MvPolynomial (Fin n × Fin n) k)`. -/
theorem det_I_add_U_add_eps_Y (k : Type*) [CommRing k] (n : ℕ) (D : Edge n → LowerTriSubmodule k n) :
    ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n D).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))).det =
      TrivSqZeroExt.inl (1 : MvPolynomial (Fin n × Fin n) k) +
      TrivSqZeroExt.inr (linMapEffSigned k n (lowerTriHomEquiv k n D)) := by
  let R := MvPolynomial (Fin n × Fin n) k
  let inlH : R →+* TrivSqZeroExt R R := TrivSqZeroExt.inlHom R R
  have hU_det : (1 + strictUpperU k n).det = 1 := by
    have hup : (1 + strictUpperU k n).BlockTriangular id := by
      intro i j hij
      have hij' : j < i := hij
      simp [strictUpperU, ne_of_gt hij', not_lt.mpr (le_of_lt hij')]
    rw [Matrix.det_of_isUpperTriangular hup]
    refine Finset.prod_eq_one fun i _ => by simp [strictUpperU]
  have hfact : (1 + strictUpperU k n).map TrivSqZeroExt.inl +
        (linearMatFn k n D).map (TrivSqZeroExt.inr (R := R) (M := R)) =
      (1 + strictUpperU k n).map inlH *
        (1 + (pathMatSigned k n * linearMatFn k n D).map (TrivSqZeroExt.inr (R := R) (M := R))) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, inlH, TrivSqZeroExt.inlHom_apply,
      TrivSqZeroExt.inl_mul_inr, smul_eq_mul, ← TrivSqZeroExt.inr_sum]
    apply congrArg TrivSqZeroExt.inr
    have hmul := congrFun (congrFun (by
      calc (1 + strictUpperU k n) * (pathMatSigned k n * linearMatFn k n D)
          = ((1 + strictUpperU k n) * pathMatSigned k n) * linearMatFn k n D := (Matrix.mul_assoc _ _ _).symm
        _ = linearMatFn k n D := by rw [one_add_U_mul_pathMatSigned, Matrix.one_mul] :
      (1 + strictUpperU k n) * (pathMatSigned k n * linearMatFn k n D) = linearMatFn k n D) i) j
    simpa only [Matrix.mul_apply] using hmul.symm
  rw [hfact, Matrix.det_mul, det_one_add_inr]
  have hdet_inl : ((1 + strictUpperU k n).map inlH).det = 1 := by
    have h1 : ((1 + strictUpperU k n).map inlH).det = inlH (1 + strictUpperU k n).det := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [h1, hU_det, map_one]
  rw [hdet_inl, one_mul, trace_pathMatSigned_mul_linearMatFn]

/-- Zariski tangent space `T_{[u_n]} F_{C(n, 2)}(Z_n)` of the `C(n, 2)`-plane Fano scheme of
`Z_n = {X ∈ M_n(k) : det(I_n + X) = 1}` at `[u_n]`, realized as the `k`-submodule of
`Y ∈ Hom_k(u_n, M_n^≤(k))` satisfying `det(I_n + U(t) + ε Y(t)) = 1` over `k[ε]/(ε^2)`. -/
noncomputable def fanoDetTangentSpace (k : Type*) [CommRing k] (n : ℕ) :
    Submodule k (Edge n → LowerTriSubmodule k n) where
  carrier := { D |
    ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n D).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))).det =
      (1 : TrivSqZeroExt (MvPolynomial (Fin n × Fin n) k) (MvPolynomial (Fin n × Fin n) k)) }
  zero_mem' := by
    show Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n 0).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1
    rw [det_I_add_U_add_eps_Y, map_zero, map_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
  add_mem' {D1 D2} h1 h2 := by
    change Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n D1).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1 at h1
    change Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n D2).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1 at h2
    show Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n (D1 + D2)).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1
    rw [det_I_add_U_add_eps_Y] at h1 h2 ⊢
    have h1' : linMapEffSigned k n (lowerTriHomEquiv k n D1) = 0 := by
      have := congrArg TrivSqZeroExt.snd h1; simpa using this
    have h2' : linMapEffSigned k n (lowerTriHomEquiv k n D2) = 0 := by
      have := congrArg TrivSqZeroExt.snd h2; simpa using this
    rw [map_add, map_add, h1', h2', add_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
  smul_mem' r {D} h := by
    change Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n D).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1 at h
    show Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n (r • D)).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1
    rw [det_I_add_U_add_eps_Y] at h ⊢
    have h' : linMapEffSigned k n (lowerTriHomEquiv k n D) = 0 := by
      have := congrArg TrivSqZeroExt.snd h; simpa using this
    rw [map_smul, map_smul, h', smul_zero, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]

/-- Exact `k`-linear isomorphism `T_{[u_n]} F_{C(n, 2)}(Z_n) ≃ₗ[k] ker(ℒ_eff^{(k)})`. -/
noncomputable def prop_3_fano_tangent_equiv (k : Type*) [CommRing k] (n : ℕ) :
    fanoDetTangentSpace k n ≃ₗ[k] LinearMap.ker (linMapEffSigned k n) where
  toFun D := ⟨lowerTriHomEquiv k n D.1, by
    rw [LinearMap.mem_ker]
    have h : ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
        (linearMatFn k n D.1).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
          (M := MvPolynomial (Fin n × Fin n) k))).det = 1 := D.2
    rw [det_I_add_U_add_eps_Y] at h
    have hsnd := congrArg TrivSqZeroExt.snd h
    simpa using hsnd⟩
  invFun c := ⟨(lowerTriHomEquiv k n).symm c.1, by
    show Matrix.det ((1 + strictUpperU k n).map TrivSqZeroExt.inl +
      (linearMatFn k n ((lowerTriHomEquiv k n).symm c.1)).map (TrivSqZeroExt.inr (R := MvPolynomial (Fin n × Fin n) k)
        (M := MvPolynomial (Fin n × Fin n) k))) = 1
    rw [det_I_add_U_add_eps_Y, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp c.2,
      TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]⟩
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  left_inv D := by ext e i j; simp
  right_inv c := by ext x; simp

/-- **Proposition 3 (Part 2a — Exact Fano Tangent Space Dimension)**:
For ANY field `k` and any `n ≥ 2`:
`dim_k T_{[u_n]} F_{C(n, 2)}(Z_n) = (n^3 + 8 - 7*n) / 2`. -/
theorem prop_3_fano_tangent_finrank (k : Type*) [Field k] (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank k (fanoDetTangentSpace k n) = (n ^ 3 + 8 - 7 * n) / 2 := by
  rw [(prop_3_fano_tangent_equiv k n).finrank_eq]
  exact prop_3_kernel_finrank k n hn

/-- **Proposition 3 (Part 2b — Non-Reducedness / Singularity for `n ≥ 3`)**:
For every `n ≥ 3` and ANY field `k`, the Zariski tangent space dimension of `F_{C(n,2)}(Z_n)`
at `[u_n]` strictly exceeds `dim(GL_n / B_n) = C(n, 2)`. -/
theorem prop_3_fano_nonreduced_for_ge_three (k : Type*) [Field k] (n : ℕ) (hn : 3 ≤ n) :
    n.choose 2 < Module.finrank k (fanoDetTangentSpace k n) := by
  rw [prop_3_fano_tangent_finrank k n (by omega)]
  have hch : 2 * n.choose 2 = n * (n - 1) := Nat.choose_two_right n ▸ by
    have : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    omega
  have h3 : n ^ 3 = n * n * n := by ring
  have h7 : 7 * n ≤ n ^ 3 + 8 := by nlinarith
  have hgt : n * (n - 1) + 2 ≤ n ^ 3 + 8 - 7 * n := by
    zify [show 1 ≤ n by omega, h7]
    nlinarith
  omega

end PermSlices.FanoTangent
