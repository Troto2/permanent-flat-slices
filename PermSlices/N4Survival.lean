import PermSlices.Mod4Linearization

/-!
# `PermSlices.N4Survival` (`n = 4`): Certified Universal Survival Over `GL_4(ZMod 2)` and `GL_4(ZMod 4)`

Standalone certificate file importing `PermSlices.Mod4Linearization` (pure core Lean 4 + Mathlib,
zero `macro`/`syntax`/`notation`/`elab`, zero `sorry`, zero `native_decide`).

## Main Results
1. **`deltaN_left_right_perm`**:
   Over `ZMod 2`, for ANY `A0, P, Pinv : Matrix (Fin n) (Fin n) (ZMod 2)` with `P * Pinv = 1`
   and ANY two permutations `σ, τ : Equiv.Perm (Fin n)`,
   `deltaN (permMat (ZMod 2) σ * A0 * permMat (ZMod 2) τ⁻¹) (permMat (ZMod 2) τ * P) (Pinv * permMat (ZMod 2) τ⁻¹) = deltaN A0 P Pinv`.
   (Even when `σ` and `τ` have opposite parity, `oddperm` flips to `evenperm = det + oddperm`,
   and `det(A0 + A0 P U(t) P⁻¹) = det(A0) * det(I + U(t)) = det(A0)` cancels identically!)
2. **`prop_2A_n4_every_basepoint_survives`**:
   For EVERY invertible `A0 : Matrix (Fin 4) (Fin 4) (ZMod 2)` (all `|GL_4(F_2)| = 20,160` matrices,
   partitioned via `S_4 × S_4` double-coset reduction into `51` representatives with explicit
   surviving flags `(P, Pinv)` and explicit sparse `ℒ_eff` preimages totaling `190` terms),
   there exist `P, Pinv` with `P * Pinv = 1` such that `deltaN A0 P Pinv ∈ LinearMap.range (linMapEff (ZMod 2) 4)`.
3. **`prop_2A_n4_mod4_slice_exists`**:
   For EVERY invertible `A0 : Matrix (Fin 4) (Fin 4) (ZMod 4)`, there exist invertible
   `P, Pinv ∈ GL_4(ZMod 4)` and a linear matrix function `Y(t) = ∑_{i<j} t_{ij} D_{ij}` over `ZMod 4`
   such that `perm_4(A0 + A0 P (U(t) + 2 Y(t)) P⁻¹) = perm_4(A0)` identically in `(ZMod 4)[t_{ij}]`.
-/

namespace PermSlices.N4Survival

open Matrix Finset PermSlices.Core PermSlices.Mod4Linearization

/-! ## Section 1: General-`n` Left-Right Permutation Invariance of `deltaN` over `ZMod 2` -/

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

lemma permMat_inv_mul (k : Type*) [CommRing k] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMat k σ⁻¹ * permMat k σ = 1 := by
  simpa using permMat_mul_inv k σ⁻¹

lemma permMat_left_right_apply {R : Type*} [CommRing R] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (permMat R σ * M * permMat R τ⁻¹) i j = M (σ i) (τ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ j)]
  · rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    have hy' : τ.symm y ≠ j := fun heq => hy (by rw [← heq]; exact (Equiv.apply_symm_apply τ y).symm)
    simp [hy']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (permMat R σ).map f = permMat S σ := by
  ext i j; simp only [Matrix.map_apply, permMat, Matrix.of_apply]
  split_ifs <;> simp

lemma permanent_eq_det_charTwo {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = M.det := by
  rw [Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]

lemma oddperm_left_right_same_sign {R : Type*} [CommRing R] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ)
    (M : Matrix (Fin n) (Fin n) R) :
    oddperm (permMat R σ * M * permMat R τ⁻¹) = oddperm M := by
  unfold oddperm
  refine Finset.sum_bij (fun π _ => σ * π * τ⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [map_mul, map_mul, map_inv, hsign, hπ]; simp
  · intro π1 _ π2 _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro ρ hρ
    refine ⟨σ⁻¹ * ρ * τ, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [map_mul, map_mul, map_inv, hsign, hρ]; simp
  · intro π _
    refine Finset.prod_bij (fun j _ => τ j) (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => τ.injective h)
      (fun j _ => ⟨τ⁻¹ j, Finset.mem_univ _, Equiv.apply_symm_apply τ j⟩) ?_
    intro j _
    rw [permMat_left_right_apply]
    simp [Equiv.Perm.mul_apply]

lemma oddperm_left_right_opp_sign {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (hsign : Equiv.Perm.sign σ = -Equiv.Perm.sign τ)
    (M : Matrix (Fin n) (Fin n) R) :
    oddperm (permMat R σ * M * permMat R τ⁻¹) = M.det + oddperm M := by
  rw [← permanent_eq_det_charTwo, Matrix.permanent]
  have hpart : (∑ π : Equiv.Perm (Fin n), ∏ i, M (π i) i) =
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Equiv.Perm.sign π = 1), ∏ i, M (π i) i) +
      oddperm M := by
    unfold oddperm
    rw [← Finset.sum_union]
    · congr 1; ext π
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact Int.units_eq_one_or (Equiv.Perm.sign π)
    · rw [Finset.disjoint_filter]; intro π _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  rw [hpart, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  unfold oddperm
  refine Finset.sum_bij (fun π _ => σ * π * τ⁻¹) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [map_mul, map_mul, map_inv, hsign, hπ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;> simp [ht]
  · intro π1 _ π2 _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro ρ hρ
    refine ⟨σ⁻¹ * ρ * τ, ?_, by group⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [map_mul, map_mul, map_inv, hsign, hρ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;> simp [ht]
  · intro π _
    refine Finset.prod_bij (fun j _ => τ j) (fun _ _ => Finset.mem_univ _)
      (fun j1 _ j2 _ h => τ.injective h)
      (fun j _ => ⟨τ⁻¹ j, Finset.mem_univ _, Equiv.apply_symm_apply τ j⟩) ?_
    intro j _
    rw [permMat_left_right_apply]
    simp [Equiv.Perm.mul_apply]

lemma det_one_add_strictUpperU {R : Type*} [CommRing R] (n : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R)) + strictUpperU R n).det = 1 := by
  have hup : ((1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R)) +
      strictUpperU R n).BlockTriangular id := by
    intro i j hij
    simp only [Matrix.add_apply, Matrix.one_apply, strictUpperU, Matrix.of_apply]
    have hne : i ≠ j := ne_of_gt hij
    have hnotlt : ¬ (i < j) := not_lt.mpr (le_of_lt hij)
    simp [hne, hnotlt]
  rw [Matrix.det_of_isUpperTriangular hup]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Matrix.add_apply, strictUpperU, Matrix.of_apply]

/-- **General-`n` Left-Right Permutation Invariance of `deltaN` over `ZMod 2`**. -/
theorem deltaN_left_right_perm {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (A0 P Pinv : Matrix (Fin n) (Fin n) (ZMod 2)) (hPP : P * Pinv = 1) :
    deltaN (permMat (ZMod 2) σ * A0 * permMat (ZMod 2) τ⁻¹)
      (permMat (ZMod 2) τ * P) (Pinv * permMat (ZMod 2) τ⁻¹) = deltaN A0 P Pinv := by
  let C := MvPolynomial.C (R := ZMod 2) (σ := Fin n × Fin n)
  have hM : (permMat (ZMod 2) σ * A0 * permMat (ZMod 2) τ⁻¹).map MvPolynomial.C +
      (permMat (ZMod 2) σ * A0 * permMat (ZMod 2) τ⁻¹ * (permMat (ZMod 2) τ * P)).map MvPolynomial.C *
        strictUpperU (ZMod 2) n * (Pinv * permMat (ZMod 2) τ⁻¹).map MvPolynomial.C =
      permMat (MvPolynomial (Fin n × Fin n) (ZMod 2)) σ *
        (A0.map MvPolynomial.C + (A0 * P).map MvPolynomial.C * strictUpperU (ZMod 2) n * Pinv.map MvPolynomial.C) *
        permMat (MvPolynomial (Fin n × Fin n) (ZMod 2)) τ⁻¹ := by
    let S := permMat (MvPolynomial (Fin n × Fin n) (ZMod 2)) σ
    let T := permMat (MvPolynomial (Fin n × Fin n) (ZMod 2)) τ
    let Ti := permMat (MvPolynomial (Fin n × Fin n) (ZMod 2)) τ⁻¹
    have hTiT : Ti * T = 1 := permMat_inv_mul _ τ
    have h1 : (permMat (ZMod 2) σ * A0 * permMat (ZMod 2) τ⁻¹).map MvPolynomial.C = S * A0.map MvPolynomial.C * Ti := by
      simp only [Matrix.map_mul, permMat_map, S, Ti]
    have h2 : (permMat (ZMod 2) σ * A0 * permMat (ZMod 2) τ⁻¹ * (permMat (ZMod 2) τ * P)).map MvPolynomial.C =
        S * (A0 * P).map MvPolynomial.C := by
      simp only [Matrix.map_mul, permMat_map, S]
      calc S * A0.map MvPolynomial.C * Ti * (T * P.map MvPolynomial.C)
          = S * A0.map MvPolynomial.C * (Ti * T) * P.map MvPolynomial.C := by simp only [Matrix.mul_assoc]
        _ = S * (A0.map MvPolynomial.C * P.map MvPolynomial.C) := by rw [hTiT, Matrix.mul_one, Matrix.mul_assoc]
    have h3 : (Pinv * permMat (ZMod 2) τ⁻¹).map MvPolynomial.C = Pinv.map MvPolynomial.C * Ti := by
      simp only [Matrix.map_mul, permMat_map, Ti]
    rw [h1, h2, h3, Matrix.mul_add, Matrix.add_mul]
    apply congrArg (S * A0.map MvPolynomial.C * Ti + ·)
    simp only [Matrix.mul_assoc]; rfl
  have hdet_eq : (A0.map MvPolynomial.C + (A0 * P).map MvPolynomial.C * strictUpperU (ZMod 2) n * Pinv.map MvPolynomial.C).det =
      (A0.map MvPolynomial.C).det := by
    have hPP_C : P.map C * Pinv.map C = 1 := by
      rw [← Matrix.map_mul, hPP, Matrix.map_one C (map_zero _) (map_one _)]
    have hfact : A0.map MvPolynomial.C + (A0 * P).map MvPolynomial.C * strictUpperU (ZMod 2) n * Pinv.map MvPolynomial.C =
        A0.map C * P.map C * (1 + strictUpperU (ZMod 2) n) * Pinv.map C := by
      rw [Matrix.map_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
      simp only [C, Matrix.mul_assoc]
      have h1' : P.map MvPolynomial.C * Pinv.map MvPolynomial.C = 1 := hPP_C
      rw [h1', Matrix.mul_one]
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_one_add_strictUpperU, mul_one]
    have hdetPP : (P.map C).det * (Pinv.map C).det = 1 := by
      rw [← Matrix.det_mul, hPP_C, Matrix.det_one]
    calc (A0.map C).det * (P.map C).det * (Pinv.map C).det
        = (A0.map C).det * ((P.map C).det * (Pinv.map C).det) := by ring
      _ = (A0.map MvPolynomial.C).det := by rw [hdetPP, mul_one]
  unfold deltaN
  rw [hM]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ
  · have hs : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by rw [hσ, hτ]
    rw [oddperm_left_right_same_sign σ τ hs, oddperm_left_right_same_sign σ τ hs]
  · have hs : Equiv.Perm.sign σ = -Equiv.Perm.sign τ := by rw [hσ, hτ]; rfl
    rw [oddperm_left_right_opp_sign σ τ hs, oddperm_left_right_opp_sign σ τ hs]
    have hdetA : MvPolynomial.C (A0.det) = (A0.map C).det := by rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hdet_eq, ← hdetA, map_add]
    simp only [sub_eq_add_neg, CharTwo.neg_eq]
    have hcancel : ∀ x y z : MvPolynomial (Fin n × Fin n) (ZMod 2), (x + y) + (x + z) = y + z := fun x y z => by
      calc (x + y) + (x + z) = (x + x) + (y + z) := by ring
        _ = y + z := by rw [CharTwo.add_self_eq_zero, zero_add]
    exact hcancel _ _ _
  · have hs : Equiv.Perm.sign σ = -Equiv.Perm.sign τ := by rw [hσ, hτ]
    rw [oddperm_left_right_opp_sign σ τ hs, oddperm_left_right_opp_sign σ τ hs]
    have hdetA : MvPolynomial.C (A0.det) = (A0.map C).det := by rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hdet_eq, ← hdetA, map_add]
    simp only [sub_eq_add_neg, CharTwo.neg_eq]
    have hcancel : ∀ x y z : MvPolynomial (Fin n × Fin n) (ZMod 2), (x + y) + (x + z) = y + z := fun x y z => by
      calc (x + y) + (x + z) = (x + x) + (y + z) := by ring
        _ = y + z := by rw [CharTwo.add_self_eq_zero, zero_add]
    exact hcancel _ _ _
  · have hs : Equiv.Perm.sign σ = Equiv.Perm.sign τ := by rw [hσ, hτ]
    rw [oddperm_left_right_same_sign σ τ hs, oddperm_left_right_same_sign σ τ hs]

/-! ## Section 2: Computable `F_2` Matrix & Polynomial Evaluator at `n = 4` -/

abbrev V4 := Bool × Bool × Bool × Bool
abbrev M4 := V4 × V4 × V4 × V4
abbrev Row4 := Fin 16 × Fin 16 × Fin 16 × Fin 16

def toZ4 (b : Bool) : ZMod 2 := if b then 1 else 0
def ofZ4 (x : ZMod 2) : Bool := if x = 0 then false else true

lemma toZ4_ofZ4 (x : ZMod 2) : toZ4 (ofZ4 x) = x := by fin_cases x <;> rfl
lemma toZ4_xor (a b : Bool) : toZ4 (xor a b) = toZ4 a + toZ4 b := by cases a <;> cases b <;> decide
lemma toZ4_and (a b : Bool) : toZ4 (a && b) = toZ4 a * toZ4 b := by cases a <;> cases b <;> decide

def getV4 (v : V4) : Fin 4 → Bool
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2

def getM4 (m : M4) (i j : Fin 4) : Bool :=
  getV4 (match i with | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2.1 | 3 => m.2.2.2) j

def toMat4 (m : M4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => toZ4 (getM4 m i j)

def v4OfFin16 (x : Fin 16) : V4 :=
  (x.val % 2 == 1, (x.val / 2) % 2 == 1, (x.val / 4) % 2 == 1, (x.val / 8) % 2 == 1)

def fin16OfV4 (v : V4) : Fin 16 :=
  ⟨(if v.1 then 1 else 0) + (if v.2.1 then 2 else 0) + (if v.2.2.1 then 4 else 0) + (if v.2.2.2 then 8 else 0), by
    rcases v with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

lemma v4OfFin16_fin16OfV4 (v : V4) : v4OfFin16 (fin16OfV4 v) = v := by
  rcases v with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma fin16OfV4_v4OfFin16 (x : Fin 16) : fin16OfV4 (v4OfFin16 x) = x := by
  fin_cases x <;> rfl

def matOfRows4 (r : Row4) : M4 :=
  (v4OfFin16 r.1, v4OfFin16 r.2.1, v4OfFin16 r.2.2.1, v4OfFin16 r.2.2.2)

def dot4 (u v : V4) : Bool :=
  xor (u.1 && v.1) (xor (u.2.1 && v.2.1) (xor (u.2.2.1 && v.2.2.1) (u.2.2.2 && v.2.2.2)))

def col4 (m : M4) (j : Fin 4) : V4 :=
  (getM4 m 0 j, getM4 m 1 j, getM4 m 2 j, getM4 m 3 j)

def mul4 (a b : M4) : M4 :=
  ((dot4 a.1 (col4 b 0), dot4 a.1 (col4 b 1), dot4 a.1 (col4 b 2), dot4 a.1 (col4 b 3)),
   (dot4 a.2.1 (col4 b 0), dot4 a.2.1 (col4 b 1), dot4 a.2.1 (col4 b 2), dot4 a.2.1 (col4 b 3)),
   (dot4 a.2.2.1 (col4 b 0), dot4 a.2.2.1 (col4 b 1), dot4 a.2.2.1 (col4 b 2), dot4 a.2.2.1 (col4 b 3)),
   (dot4 a.2.2.2 (col4 b 0), dot4 a.2.2.2 (col4 b 1), dot4 a.2.2.2 (col4 b 2), dot4 a.2.2.2 (col4 b 3)))

def id4 : M4 :=
  ((true, false, false, false), (false, true, false, false),
   (false, false, true, false), (false, false, false, true))

lemma v4_eq_of_beq {a b : V4} (h : (a == b) = true) : a = b := by
  have hpair : ∀ {α β : Type} [BEq α] [BEq β],
      (∀ x y : α, (x == y) = true → x = y) → (∀ x y : β, (x == y) = true → x = y) →
      ∀ p q : α × β, (p == q) = true → p = q := by
    intro _ _ _ _ ha hb ⟨a1, b1⟩ ⟨a2, b2⟩ hp
    simp only [BEq.beq, Bool.and_eq_true] at hp
    exact Prod.ext (ha _ _ hp.1) (hb _ _ hp.2)
  have hb : ∀ x y : Bool, (x == y) = true → x = y := by intro x y; cases x <;> cases y <;> decide
  exact hpair hb (hpair hb (hpair hb hb)) a b h

lemma m4_eq_of_beq {a b : M4} (h : (a == b) = true) : a = b := by
  have hpair : ∀ {α β : Type} [BEq α] [BEq β],
      (∀ x y : α, (x == y) = true → x = y) → (∀ x y : β, (x == y) = true → x = y) →
      ∀ p q : α × β, (p == q) = true → p = q := by
    intro _ _ _ _ ha hb ⟨a1, b1⟩ ⟨a2, b2⟩ hp
    simp only [BEq.beq, Bool.and_eq_true] at hp
    exact Prod.ext (ha _ _ hp.1) (hb _ _ hp.2)
  exact hpair (fun _ _ => v4_eq_of_beq) (hpair (fun _ _ => v4_eq_of_beq)
    (hpair (fun _ _ => v4_eq_of_beq) (fun _ _ => v4_eq_of_beq))) a b h

lemma mul4_toMat4 (a b : M4) : toMat4 (mul4 a b) = toMat4 a * toMat4 b := by
  ext i j
  simp only [toMat4, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [mul4, dot4, col4, getM4, getV4, toZ4_xor, toZ4_and] <;> ring

lemma toMat4_id4 : toMat4 id4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The 6 strictly upper-triangular edges for `n = 4`. -/
def edge4Val : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

def edge4List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Paths in `n = 4` from `a` to `b` as lists of `Fin 6` edge indices. -/
def paths4 : Fin 4 → Fin 4 → List (List (Fin 6))
  | 0, 0 => [[]]
  | 0, 1 => [[0]]
  | 0, 2 => [[1], [0, 3]]
  | 0, 3 => [[2], [0, 4], [1, 5], [0, 3, 5]]
  | 1, 1 => [[]]
  | 1, 2 => [[3]]
  | 1, 3 => [[4], [3, 5]]
  | 2, 2 => [[]]
  | 2, 3 => [[5]]
  | 3, 3 => [[]]
  | _, _ => []

noncomputable def pathListPoly4 (ps : List (List (Fin 6))) : MvPolynomial (Fin 4 × Fin 4) (ZMod 2) :=
  (ps.map fun es => (es.map fun e => MvPolynomial.X (edge4Val e)).prod).sum

lemma pathMat_4_eq_pathListPoly4 (a b : Fin 4) :
    pathMat (ZMod 2) 4 a b = pathListPoly4 (paths4 a b) := by
  have hrec : ∀ a b : Fin 4, pathMat (ZMod 2) 4 a b =
      (if a = b then 1 else 0) + ∑ c : Fin 4, (if a < c then MvPolynomial.X (a, c) else 0) * pathMat (ZMod 2) 4 c b := by
    intro a b
    have hmul := congrFun (congrFun (one_add_strictUpperU_mul_pathMat (ZMod 2) 4) a) b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, strictUpperU, Matrix.of_apply,
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hmul
    exact CharTwo.add_eq_zero.mp (by
      have h1 : pathMat (ZMod 2) 4 a b +
          ∑ x : Fin 4, (if a < x then MvPolynomial.X (a, x) else 0) * pathMat (ZMod 2) 4 x b +
          (if a = b then 1 else 0) = 0 := by
        simp only [ite_mul, zero_mul]
        rw [hmul, CharTwo.add_self_eq_zero]
      calc pathMat (ZMod 2) 4 a b +
            ((if a = b then 1 else 0) +
              ∑ x : Fin 4, (if a < x then MvPolynomial.X (a, x) else 0) * pathMat (ZMod 2) 4 x b)
          = pathMat (ZMod 2) 4 a b +
              ∑ x : Fin 4, (if a < x then MvPolynomial.X (a, x) else 0) * pathMat (ZMod 2) 4 x b +
              (if a = b then 1 else 0) := by ring
        _ = 0 := h1)
  have h3 : ∀ b : Fin 4, pathMat (ZMod 2) 4 3 b = pathListPoly4 (paths4 3 b) := by
    intro b; rw [hrec 3 b]; fin_cases b <;> simp [Fin.sum_univ_four, paths4, pathListPoly4, edge4Val]
  have h2 : ∀ b : Fin 4, pathMat (ZMod 2) 4 2 b = pathListPoly4 (paths4 2 b) := by
    intro b; rw [hrec 2 b]; fin_cases b <;> simp [Fin.sum_univ_four, h3, paths4, pathListPoly4, edge4Val]
  have h1 : ∀ b : Fin 4, pathMat (ZMod 2) 4 1 b = pathListPoly4 (paths4 1 b) := by
    intro b; rw [hrec 1 b]; fin_cases b <;> simp [Fin.sum_univ_four, h2, h3, paths4, pathListPoly4, edge4Val]; ring
  have h0 : ∀ b : Fin 4, pathMat (ZMod 2) 4 0 b = pathListPoly4 (paths4 0 b) := by
    intro b; rw [hrec 0 b]; fin_cases b <;> simp [Fin.sum_univ_four, h1, h2, h3, paths4, pathListPoly4, edge4Val] <;> ring
  fin_cases a
  · exact h0 b
  · exact h1 b
  · exact h2 b
  · exact h3 b

/-- Monomial in 6 variables encoded as 6 exponent counts `(d0, d1, d2, d3, d4, d5) : Nat`. -/
abbrev Mon6 := Nat × Nat × Nat × Nat × Nat × Nat

def zeroMon6 : Mon6 := (0, 0, 0, 0, 0, 0)

def bumpMon6 (e : Fin 6) (m : Mon6) : Mon6 :=
  match e with
  | 0 => (m.1 + 1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 1 => (m.1, m.2.1 + 1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 2 => (m.1, m.2.1, m.2.2.1 + 1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 3 => (m.1, m.2.1, m.2.2.1, m.2.2.2.1 + 1, m.2.2.2.2.1, m.2.2.2.2.2)
  | 4 => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1 + 1, m.2.2.2.2.2)
  | 5 => (m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2 + 1)

def mon6Key (m : Mon6) : Nat :=
  m.1 + 8 * (m.2.1 + 8 * (m.2.2.1 + 8 * (m.2.2.2.1 + 8 * (m.2.2.2.2.1 + 8 * m.2.2.2.2.2))))

noncomputable def denoteMon6 (m : Mon6) : MvPolynomial (Fin 4 × Fin 4) (ZMod 2) :=
  MvPolynomial.X (edge4Val 0) ^ m.1 * MvPolynomial.X (edge4Val 1) ^ m.2.1 *
  MvPolynomial.X (edge4Val 2) ^ m.2.2.1 * MvPolynomial.X (edge4Val 3) ^ m.2.2.2.1 *
  MvPolynomial.X (edge4Val 4) ^ m.2.2.2.2.1 * MvPolynomial.X (edge4Val 5) ^ m.2.2.2.2.2

lemma denoteMon6_zero : denoteMon6 zeroMon6 = 1 := by
  simp [denoteMon6, zeroMon6]

lemma denoteMon6_bump (e : Fin 6) (m : Mon6) :
    denoteMon6 (bumpMon6 e m) = MvPolynomial.X (edge4Val e) * denoteMon6 m := by
  match e with
  | 0 => simp only [bumpMon6, denoteMon6, pow_succ]; ring
  | 1 => simp only [bumpMon6, denoteMon6, pow_succ]; ring
  | 2 => simp only [bumpMon6, denoteMon6, pow_succ]; ring
  | 3 => simp only [bumpMon6, denoteMon6, pow_succ]; ring
  | 4 => simp only [bumpMon6, denoteMon6, pow_succ]; ring
  | 5 => simp only [bumpMon6, denoteMon6, pow_succ]; ring

noncomputable def denotePoly6 (p : List Mon6) : MvPolynomial (Fin 4 × Fin 4) (ZMod 2) :=
  (p.map denoteMon6).sum

/-- Mod-2 insertion into a sorted list of monomials (cancels duplicates `m + m = 0`). -/
def xorInsert6 (m : Mon6) : List Mon6 → List Mon6
  | [] => [m]
  | x :: xs =>
      if m == x then xs
      else if mon6Key m < mon6Key x then m :: x :: xs
      else x :: xorInsert6 m xs

lemma mon6_eq_of_beq {a b : Mon6} (h : (a == b) = true) : a = b := by
  have hpair : ∀ {α β : Type} [BEq α] [BEq β],
      (∀ x y : α, (x == y) = true → x = y) → (∀ x y : β, (x == y) = true → x = y) →
      ∀ p q : α × β, (p == q) = true → p = q := by
    intro _ _ _ _ ha hb ⟨a1, b1⟩ ⟨a2, b2⟩ hp
    simp only [BEq.beq, Bool.and_eq_true] at hp
    exact Prod.ext (ha _ _ hp.1) (hb _ _ hp.2)
  have hn : ∀ x y : Nat, (x == y) = true → x = y := fun x y h => Nat.eq_of_beq_eq_true h
  exact hpair hn (hpair hn (hpair hn (hpair hn (hpair hn hn)))) a b h

lemma denotePoly6_xorInsert6 (m : Mon6) (p : List Mon6) :
    denotePoly6 (xorInsert6 m p) = denoteMon6 m + denotePoly6 p := by
  induction p with
  | nil => simp [xorInsert6, denotePoly6]
  | cons x xs ih =>
    unfold xorInsert6
    by_cases hmx : (m == x) = true
    · simp only [hmx, ↓reduceIte, denotePoly6, List.map_cons, List.sum_cons]
      rw [mon6_eq_of_beq hmx, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · simp only [hmx, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : mon6Key m < mon6Key x
      · simp [hlt, denotePoly6]
      · simp only [hlt, ↓reduceIte, denotePoly6, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring

def addPoly6 (p q : List Mon6) : List Mon6 :=
  p.foldl (fun acc m => xorInsert6 m acc) q

lemma denotePoly6_addPoly6 (p q : List Mon6) :
    denotePoly6 (addPoly6 p q) = denotePoly6 p + denotePoly6 q := by
  induction p generalizing q with
  | nil => simp [addPoly6, denotePoly6]
  | cons x xs ih =>
    simp only [addPoly6, List.foldl_cons] at ih ⊢
    rw [ih, denotePoly6_xorInsert6]
    simp only [denotePoly6, List.map_cons, List.sum_cons]; ring

def mulEdgePoly6 (e : Fin 6) (p : List Mon6) : List Mon6 :=
  p.foldl (fun acc m => xorInsert6 (bumpMon6 e m) acc) []

lemma denotePoly6_mulEdgePoly6 (e : Fin 6) (p : List Mon6) :
    denotePoly6 (mulEdgePoly6 e p) = MvPolynomial.X (edge4Val e) * denotePoly6 p := by
  have hgen : ∀ (l acc : List Mon6),
      denotePoly6 (l.foldl (fun a m => xorInsert6 (bumpMon6 e m) a) acc) =
        MvPolynomial.X (edge4Val e) * denotePoly6 l + denotePoly6 acc := by
    intro l
    induction l with
    | nil => intro acc; simp [denotePoly6]
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih, denotePoly6_xorInsert6, denoteMon6_bump]
      simp only [denotePoly6, List.map_cons, List.sum_cons]
      ring
  simpa [mulEdgePoly6, denotePoly6] using hgen p []

def mulLinPoly6 (c : Bool) (es : List (Fin 6)) (p : List Mon6) : List Mon6 :=
  let init := if c then p else []
  es.foldl (fun acc e => addPoly6 (mulEdgePoly6 e p) acc) init

lemma denotePoly6_mulLinPoly6 (c : Bool) (es : List (Fin 6)) (p : List Mon6) :
    denotePoly6 (mulLinPoly6 c es p) =
      (MvPolynomial.C (toZ4 c) + (es.map fun e => MvPolynomial.X (edge4Val e)).sum) * denotePoly6 p := by
  have hgen : ∀ (l : List (Fin 6)) (acc : List Mon6),
      denotePoly6 (l.foldl (fun a e => addPoly6 (mulEdgePoly6 e p) a) acc) =
        (l.map fun e => MvPolynomial.X (edge4Val e)).sum * denotePoly6 p + denotePoly6 acc := by
    intro l
    induction l with
    | nil => intro acc; simp [denotePoly6]
    | cons e es' ih =>
      intro acc
      simp only [List.foldl_cons, ih, denotePoly6_addPoly6, denotePoly6_mulEdgePoly6,
        List.map_cons, List.sum_cons]
      ring
  simp only [mulLinPoly6, hgen]
  cases c
  · simp [toZ4, denotePoly6]
  · simp [toZ4, denotePoly6]; ring

/-- All 12 odd permutations of `Fin 4`. -/
def oddPerms4B : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,3,2), (0,2,1,3), (0,3,2,1),
   (1,0,2,3), (1,2,3,0), (1,3,0,2),
   (2,0,3,1), (2,1,0,3), (2,3,1,0),
   (3,0,1,2), (3,1,2,0), (3,2,0,1)]

def lt4 (a b : Fin 4) : Bool := decide (a.val < b.val)

def invParity4 (p0 p1 p2 p3 : Fin 4) : Bool :=
  xor (lt4 p1 p0) (xor (lt4 p2 p0) (xor (lt4 p3 p0) (xor (lt4 p2 p1) (xor (lt4 p3 p1) (lt4 p3 p2)))))

def swap4 (a b x : Fin 4) : Fin 4 := if x = a then b else if x = b then a else x

def swapPairs4 : List (Fin 4 × Fin 4) := [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

lemma invParity4_swap_check :
    swapPairs4.all (fun (a, b) =>
      (List.finRange 4).all (fun p0 =>
        (List.finRange 4).all (fun p1 => p1 == p0 ||
          (List.finRange 4).all (fun p2 => p2 == p0 || p2 == p1 ||
            (List.finRange 4).all (fun p3 => p3 == p0 || p3 == p1 || p3 == p2 ||
              (invParity4 (swap4 a b p0) (swap4 a b p1) (swap4 a b p2) (swap4 a b p3) ==
                !(invParity4 p0 p1 p2 p3))))))) = true := by
  decide

lemma oddPerms4B_all_valid :
    oddPerms4B.all (fun (p0, p1, p2, p3) =>
      p0 != p1 && p0 != p2 && p0 != p3 && p1 != p2 && p1 != p3 && p2 != p3 &&
      invParity4 p0 p1 p2 p3) = true := by
  decide

lemma oddPerms4B_mem_check :
    (List.finRange 4).all (fun p0 =>
      (List.finRange 4).all (fun p1 => p1 == p0 ||
        (List.finRange 4).all (fun p2 => p2 == p0 || p2 == p1 ||
          (List.finRange 4).all (fun p3 => p3 == p0 || p3 == p1 || p3 == p2 ||
            (oddPerms4B.contains (p0, p1, p2, p3) == invParity4 p0 p1 p2 p3))))) = true := by
  decide

lemma invParity4_swap_mul (a b : Fin 4) (hab : a ≠ b) (σ : Equiv.Perm (Fin 4)) :
    invParity4 ((Equiv.swap a b * σ) 0) ((Equiv.swap a b * σ) 1)
      ((Equiv.swap a b * σ) 2) ((Equiv.swap a b * σ) 3) =
      !(invParity4 (σ 0) (σ 1) (σ 2) (σ 3)) := by
  have hsw : ∀ x y z : Fin 4, swap4 x y z = Equiv.swap x y z := fun x y z => by
    simp [swap4, Equiv.swap_apply_def]
  have hlt_case : ∀ x y : Fin 4, (x, y) ∈ swapPairs4 →
      invParity4 ((Equiv.swap x y * σ) 0) ((Equiv.swap x y * σ) 1)
        ((Equiv.swap x y * σ) 2) ((Equiv.swap x y * σ) 3) =
        !(invParity4 (σ 0) (σ 1) (σ 2) (σ 3)) := by
    intro x y hxy
    have h := List.all_eq_true.mp invParity4_swap_check (x, y) hxy
    have h0 := List.all_eq_true.mp h (σ 0) (List.mem_finRange _)
    have h1 := List.all_eq_true.mp h0 (σ 1) (List.mem_finRange _)
    have h10 : (σ 1 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [h10, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 (σ 2) (List.mem_finRange _)
    have h20 : (σ 2 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have h21 : (σ 2 == σ 1) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [h20, h21, Bool.false_or] at h2
    have h3 := List.all_eq_true.mp h2 (σ 3) (List.mem_finRange _)
    have h30 : (σ 3 == σ 0) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have h31 : (σ 3 == σ 1) = false := beq_false_of_ne (σ.injective.ne (by decide))
    have h32 : (σ 3 == σ 2) = false := beq_false_of_ne (σ.injective.ne (by decide))
    simp only [h30, h31, h32, Bool.false_or, beq_iff_eq, hsw] at h3
    exact h3
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · apply hlt_case a b; fin_cases a <;> fin_cases b <;> simp_all [swapPairs4]
  · rw [Equiv.swap_comm]; apply hlt_case b a; fin_cases a <;> fin_cases b <;> simp_all [swapPairs4]

lemma sign_eq_neg_one_iff_invParity4 (σ : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign σ = -1 ↔ invParity4 (σ 0) (σ 1) (σ 2) (σ 3) = true := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => decide
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy, invParity4_swap_mul x y hxy f]
    rcases Int.units_eq_one_or (Equiv.Perm.sign f) with h | h <;> simp [h] at ih ⊢ <;> simp [ih]

lemma oddperm_fin4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    oddperm M = (oddPerms4B.map fun (p0, p1, p2, p3) =>
      M p0 0 * M p1 1 * M p2 2 * M p3 3).sum := by
  let toTup : Equiv.Perm (Fin 4) → Fin 4 × Fin 4 × Fin 4 × Fin 4 := fun σ => (σ 0, σ 1, σ 2, σ 3)
  have hnodup : oddPerms4B.Nodup := by decide
  have hmem_iff : ∀ p0 p1 p2 p3 : Fin 4,
      (p0, p1, p2, p3) ∈ oddPerms4B ↔
        (p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3) ∧ invParity4 p0 p1 p2 p3 = true := by
    intro p0 p1 p2 p3
    constructor
    · intro hm
      have hv := List.all_eq_true.mp oddPerms4B_all_valid (p0, p1, p2, p3) hm
      simp only [Bool.and_eq_true, bne_iff_ne] at hv
      exact ⟨⟨hv.1.1.1.1.1.1, hv.1.1.1.1.1.2, hv.1.1.1.1.2, hv.1.1.1.2, hv.1.1.2, hv.1.2⟩, hv.2⟩
    · rintro ⟨⟨h01, h02, h03, h12, h13, h23⟩, hpar⟩
      have h0 := List.all_eq_true.mp oddPerms4B_mem_check p0 (List.mem_finRange _)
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
      simp only [h30, h31, h32, Bool.false_or, beq_iff_eq, hpar] at h3
      exact List.contains_iff_mem.mp h3
  rw [oddperm, ← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun σ _ => toTup σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sign_eq_neg_one_iff_invParity4] at hσ
    rw [List.mem_toFinset, hmem_iff]
    exact ⟨⟨σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide),
            σ.injective.ne (by decide), σ.injective.ne (by decide), σ.injective.ne (by decide)⟩, hσ⟩
  · intro σ1 _ σ2 _ h
    ext i; simp only [toTup, Prod.mk.injEq] at h
    fin_cases i
    · exact congrArg Fin.val h.1
    · exact congrArg Fin.val h.2.1
    · exact congrArg Fin.val h.2.2.1
    · exact congrArg Fin.val h.2.2.2
  · rintro ⟨p0, p1, p2, p3⟩ hp
    rw [List.mem_toFinset, hmem_iff] at hp
    rcases hp with ⟨⟨h01, h02, h03, h12, h13, h23⟩, hpar⟩
    let f : Fin 4 → Fin 4 := fun i => match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3
    have hinj : Function.Injective f := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, ?_, by simp [toTup, σ, f]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sign_eq_neg_one_iff_invParity4]
    exact hpar
  · intro σ _; simp [toTup, Fin.prod_univ_four]

def entryEdges4 (ap pinv : M4) (r c : Fin 4) : List (Fin 6) :=
  edge4List.filter fun e => getM4 ap r (edge4Val e).1 && getM4 pinv (edge4Val e).2 c

def oddperm4B (a0 : M4) : Bool :=
  oddPerms4B.foldl (fun acc (p0, p1, p2, p3) =>
    xor acc (getM4 a0 p0 0 && getM4 a0 p1 1 && getM4 a0 p2 2 && getM4 a0 p3 3)) false

def delta4PolyB (a0 p pinv : M4) : List Mon6 :=
  let ap := mul4 a0 p
  let sumOdd := oddPerms4B.foldl (fun acc (p0, p1, p2, p3) =>
    let q := [zeroMon6]
    let q := mulLinPoly6 (getM4 a0 p0 0) (entryEdges4 ap pinv p0 0) q
    let q := mulLinPoly6 (getM4 a0 p1 1) (entryEdges4 ap pinv p1 1) q
    let q := mulLinPoly6 (getM4 a0 p2 2) (entryEdges4 ap pinv p2 2) q
    let q := mulLinPoly6 (getM4 a0 p3 3) (entryEdges4 ap pinv p3 3) q
    addPoly6 q acc) []
  if oddperm4B a0 then xorInsert6 zeroMon6 sumOdd else sumOdd

def pathToMon6 (es : List (Fin 6)) : Mon6 :=
  es.foldl (fun m e => bumpMon6 e m) zeroMon6

lemma denoteMon6_pathToMon6 (es : List (Fin 6)) :
    denoteMon6 (pathToMon6 es) = (es.map fun e => MvPolynomial.X (edge4Val e)).prod := by
  have hgen : ∀ (l : List (Fin 6)) (m : Mon6),
      denoteMon6 (l.foldl (fun acc e => bumpMon6 e acc) m) =
        (l.map fun e => MvPolynomial.X (edge4Val e)).prod * denoteMon6 m := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons e es' ih =>
      intro m
      simp only [List.foldl_cons, ih, denoteMon6_bump, List.map_cons, List.prod_cons]
      ring
  simpa [pathToMon6, denoteMon6_zero] using hgen es zeroMon6

def leffPolyB (sol : List (Fin 6 × Fin 4 × Fin 4)) : List Mon6 :=
  sol.foldl (fun acc (e, a, b) =>
    (paths4 a b).foldl (fun acc2 ps => xorInsert6 (pathToMon6 (e :: ps)) acc2) acc) []

lemma denotePoly6_delta4PolyB (a0 p pinv : M4) :
    denotePoly6 (delta4PolyB a0 p pinv) = deltaN (toMat4 a0) (toMat4 p) (toMat4 pinv) := by
  let C := MvPolynomial.C (R := ZMod 2) (σ := Fin 4 × Fin 4)
  let ap := mul4 a0 p
  set M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) (ZMod 2)) :=
    (toMat4 a0).map MvPolynomial.C + (toMat4 a0 * toMat4 p).map MvPolynomial.C * strictUpperU (ZMod 2) 4 * (toMat4 pinv).map MvPolynomial.C
  have hentry : ∀ r c : Fin 4,
      M r c = C (toZ4 (getM4 a0 r c)) + ((entryEdges4 ap pinv r c).map fun e => MvPolynomial.X (edge4Val e)).sum := by
    intro r c
    have hap : (toMat4 a0 * toMat4 p).map MvPolynomial.C = (toMat4 ap).map C := by
      rw [← mul4_toMat4]
    simp only [M, Matrix.add_apply, hap]
    simp only [Matrix.map_apply, toMat4, Matrix.of_apply, Matrix.mul_apply, strictUpperU,
      Fin.sum_univ_four, entryEdges4, edge4List]
    congr 1
    have hfilt : ∀ (p : Fin 6 → Bool) (l : List (Fin 6)),
        ((l.filter p).map fun e => MvPolynomial.X (edge4Val e) : List (MvPolynomial (Fin 4 × Fin 4) (ZMod 2))).sum =
        (l.map fun e => C (toZ4 (p e)) * MvPolynomial.X (edge4Val e)).sum := by
      intro p l; induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hp : p e
        · simp [toZ4, ih]
        · simp [toZ4, ih]
    rw [hfilt]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, edge4Val,
      toZ4_and, map_mul, Fin.isValue, Fin.reduceLT, ↓reduceIte, Fin.not_lt_zero,
      mul_zero, zero_mul, zero_add]
    ring
  have hfold_odd_gen : ∀ (N : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) (ZMod 2))),
      (∀ r c : Fin 4, N r c = C (toZ4 (getM4 a0 r c)) + ((entryEdges4 ap pinv r c).map fun e => MvPolynomial.X (edge4Val e)).sum) →
      ∀ (l : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) (acc : List Mon6),
      denotePoly6 (l.foldl (fun acc (p0, p1, p2, p3) =>
        let q := [zeroMon6]
        let q := mulLinPoly6 (getM4 a0 p0 0) (entryEdges4 ap pinv p0 0) q
        let q := mulLinPoly6 (getM4 a0 p1 1) (entryEdges4 ap pinv p1 1) q
        let q := mulLinPoly6 (getM4 a0 p2 2) (entryEdges4 ap pinv p2 2) q
        let q := mulLinPoly6 (getM4 a0 p3 3) (entryEdges4 ap pinv p3 3) q
        addPoly6 q acc) acc) =
      (l.map fun (p0, p1, p2, p3) => N p0 0 * N p1 1 * N p2 2 * N p3 3).sum + denotePoly6 acc := by
    intro N hN l
    induction l with
    | nil => intro acc; simp [denotePoly6]
    | cons x xs ih =>
      intro acc
      rcases x with ⟨p0, p1, p2, p3⟩
      rw [List.foldl_cons, ih, denotePoly6_addPoly6,
          denotePoly6_mulLinPoly6, denotePoly6_mulLinPoly6, denotePoly6_mulLinPoly6, denotePoly6_mulLinPoly6]
      have h0 : denotePoly6 [zeroMon6] = 1 := by simp [denotePoly6, denoteMon6_zero]
      rw [h0, mul_one, ← hN p0 0, ← hN p1 1, ← hN p2 2, ← hN p3 3]
      simp only [List.map_cons, List.sum_cons]
      ring
  have hfold_odd := hfold_odd_gen M hentry
  have hodd_const : C (toZ4 (oddperm4B a0)) = C (oddperm (toMat4 a0)) := by
    apply congrArg C
    rw [oddperm_fin4]
    have hfc : ∀ (l : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) (init : Bool),
        toZ4 (l.foldl (fun acc (p0, p1, p2, p3) =>
          xor acc (getM4 a0 p0 0 && getM4 a0 p1 1 && getM4 a0 p2 2 && getM4 a0 p3 3)) init) =
        toZ4 init + (l.map fun (p0, p1, p2, p3) =>
          toMat4 a0 p0 0 * toMat4 a0 p1 1 * toMat4 a0 p2 2 * toMat4 a0 p3 3).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init; rcases x with ⟨p0, p1, p2, p3⟩
        simp only [List.foldl_cons, ih, toZ4_xor, toZ4_and, toMat4, Matrix.of_apply,
          List.map_cons, List.sum_cons]
        ring
    have h := hfc oddPerms4B false; simp only [toZ4, Bool.false_eq_true, ↓reduceIte, zero_add] at h; exact h
  unfold delta4PolyB deltaN
  change _ = oddperm M - C (oddperm (toMat4 a0)); rw [oddperm_fin4]
  simp only [sub_eq_add_neg, CharTwo.neg_eq]
  cases hc : oddperm4B a0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfold_odd, ← hodd_const, hc]
    simp only [denotePoly6, List.map_nil, List.sum_nil, add_zero, toZ4, Bool.false_eq_true, ↓reduceIte, map_zero]
  · simp only [↓reduceIte, denotePoly6_xorInsert6, denoteMon6_zero]
    rw [hfold_odd, ← hodd_const, hc]
    simp only [denotePoly6, List.map_nil, List.sum_nil, add_zero, toZ4, ↓reduceIte, map_one]
    exact add_comm _ _

lemma denotePoly6_leffPolyB_mem_range (sol : List (Fin 6 × Fin 4 × Fin 4))
    (hsol : sol.all (fun (_, a, b) => decide (a.val ≤ b.val)) = true) :
    denotePoly6 (leffPolyB sol) ∈ LinearMap.range (linMapEff (ZMod 2) 4) := by
  have hgen : ∀ (l : List (Fin 6 × Fin 4 × Fin 4)) (acc : List Mon6),
      l.all (fun (_, a, b) => decide (a.val ≤ b.val)) = true →
      denotePoly6 acc ∈ LinearMap.range (linMapEff (ZMod 2) 4) →
      denotePoly6 (l.foldl (fun acc (e, a, b) =>
        (paths4 a b).foldl (fun acc2 ps => xorInsert6 (pathToMon6 (e :: ps)) acc2) acc) acc) ∈
        LinearMap.range (linMapEff (ZMod 2) 4) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hall hacc
      rcases x with ⟨e, a, b⟩
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      simp only [List.foldl_cons]
      apply ih _ hall.2
      have hps : ∀ (psl : List (List (Fin 6))) (a0 : List Mon6),
          denotePoly6 (psl.foldl (fun acc2 ps => xorInsert6 (pathToMon6 (e :: ps)) acc2) a0) =
            MvPolynomial.X (edge4Val e) * pathListPoly4 psl + denotePoly6 a0 := by
        intro psl
        induction psl with
        | nil => intro a0; simp [pathListPoly4]
        | cons ps psl' ihp =>
          intro a0
          simp only [List.foldl_cons, ihp, denotePoly6_xorInsert6, denoteMon6_pathToMon6,
            pathListPoly4, List.map_cons, List.prod_cons, List.sum_cons]
          ring
      rw [hps, ← pathMat_4_eq_pathListPoly4]
      apply Submodule.add_mem _ _ hacc
      have he_lt : (edge4Val e).1 < (edge4Val e).2 := by fin_cases e <;> decide
      let key : Edge 4 × PairLE 4 := (⟨edge4Val e, he_lt⟩, ⟨(a, b), hall.1⟩)
      refine ⟨fun k => if k = key then 1 else 0, ?_⟩
      simp only [linMapEff, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single key]
      · simp [key]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ key) h
  apply hgen sol [] hsol
  simp only [denotePoly6, List.map_nil, List.sum_nil]
  exact Submodule.zero_mem _

/-! ## Section 3: The 51 Certified `S_4 × S_4` Representatives and Full `GL_4(ZMod 2)` Coverage -/

abbrev Cert4 := Row4 × Row4 × Row4 × List (Fin 6 × Fin 4 × Fin 4)

def checkCert4 (c : Cert4) : Bool :=
  let a0 := matOfRows4 c.1
  let p := matOfRows4 c.2.1
  let pinv := matOfRows4 c.2.2.1
  let sol := c.2.2.2
  (mul4 p pinv == id4) &&
  sol.all (fun (_, a, b) => decide (a.val ≤ b.val)) &&
  (addPoly6 (delta4PolyB a0 p pinv) (leffPolyB sol)).isEmpty

/-- All 51 `S_4 × S_4` double-coset representatives of `GL_4(ZMod 2)` with explicit surviving
flags `(P, Pinv)` and explicit sparse `ℒ_eff` preimages (`190` terms total, avg `3.7`/rep). -/
def certs51 : List Cert4 := [
  ((1,2,4,8), (1,2,4,8), (1,2,4,8), []),
  ((1,2,4,9), (1,2,4,8), (1,2,4,8), [(0,1,3), (1,2,3), (2,0,0)]),
  ((1,2,4,11), (1,2,8,4), (1,2,8,4), [(0,1,2), (1,0,0), (3,0,0)]),
  ((1,2,4,15), (1,2,8,4), (1,2,8,4), [(0,1,2), (1,0,0), (3,0,0)]),
  ((1,2,5,9), (1,8,2,4), (1,4,8,2), [(0,0,0), (0,1,2), (1,0,0), (1,0,1)]),
  ((1,2,5,10), (1,2,4,8), (1,2,4,8), [(0,1,2), (1,0,0), (3,2,3), (4,0,0)]),
  ((1,2,5,11), (1,8,2,4), (1,4,8,2), [(0,0,0), (0,1,2), (1,0,0), (1,0,1)]),
  ((1,2,5,12), (1,2,12,4), (1,2,8,12), [(0,1,2), (1,0,0), (5,0,0)]),
  ((1,2,5,13), (1,8,2,4), (1,4,8,2), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,2,5,14), (1,8,2,4), (1,4,8,2), [(0,0,0), (0,1,2), (1,0,0), (3,0,0)]),
  ((1,2,5,15), (1,8,2,4), (1,4,8,2), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,2,7,11), (1,8,2,4), (1,4,8,2), [(0,0,0), (0,1,2), (1,0,0), (1,0,1)]),
  ((1,2,7,12), (1,2,12,4), (1,2,8,12), [(0,1,2), (1,0,0), (3,0,0), (5,0,0)]),
  ((1,2,7,13), (1,8,2,4), (1,4,8,2), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,2,7,15), (1,8,2,4), (1,4,8,2), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,3,5,9), (2,1,4,8), (2,1,4,8), [(3,0,0), (3,2,3), (4,0,0), (4,1,2)]),
  ((1,3,5,10), (4,1,2,8), (2,4,1,8), [(0,1,3), (1,2,3), (2,0,0), (5,0,0)]),
  ((1,3,5,11), (2,1,4,8), (2,1,4,8), [(0,1,3), (1,2,3), (2,0,0), (3,0,0)]),
  ((1,3,5,14), (8,1,2,4), (2,4,8,1), [(0,1,2), (1,0,0), (3,0,0)]),
  ((1,3,5,15), (8,1,2,4), (2,4,8,1), [(0,1,2), (1,0,0), (3,0,0)]),
  ((1,3,6,10), (1,12,2,4), (1,4,8,10), [(0,0,0), (0,1,2), (1,0,0), (5,0,0)]),
  ((1,3,6,11), (1,12,4,2), (1,8,4,6), [(0,1,2), (1,0,0), (1,0,1), (5,0,0)]),
  ((1,3,6,12), (1,12,4,2), (1,8,4,6), [(0,0,0), (0,1,2), (1,0,0), (5,0,0)]),
  ((1,3,6,13), (1,10,2,4), (1,4,8,6), [(0,0,0), (1,0,1), (3,2,3), (4,0,0)]),
  ((1,3,6,14), (1,6,2,8), (1,4,6,8), [(0,0,0), (3,0,0), (4,0,0)]),
  ((1,3,6,15), (8,1,2,4), (2,4,8,1), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,3,7,11), (8,1,2,4), (2,4,8,1), [(0,0,0), (0,1,2), (1,0,0), (1,0,1)]),
  ((1,3,7,12), (1,2,12,4), (1,2,8,12), [(0,0,0), (1,0,1), (3,0,0), (5,0,0)]),
  ((1,3,7,13), (8,1,2,4), (2,4,8,1), [(0,0,0), (0,1,2), (1,0,0), (3,0,0)]),
  ((1,3,7,14), (8,1,2,4), (2,4,8,1), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,3,7,15), (8,1,2,4), (2,4,8,1), [(0,0,0), (1,0,1), (3,0,0)]),
  ((1,6,10,14), (1,2,4,8), (1,2,4,8), [(4,1,2), (5,0,0)]),
  ((1,6,10,15), (1,10,6,2), (1,8,12,10), [(0,0,0), (3,2,3), (4,0,0)]),
  ((1,6,11,14), (1,6,2,8), (1,4,6,8), [(0,0,0), (3,0,0), (4,0,0)]),
  ((1,6,11,15), (1,12,4,2), (1,8,4,6), [(0,0,0), (1,0,1), (3,0,0), (5,0,0)]),
  ((1,7,11,14), (8,1,2,4), (2,4,8,1), [(1,0,1), (3,0,0)]),
  ((1,7,11,15), (8,1,2,4), (2,4,8,1), [(1,0,1), (3,0,0)]),
  ((3,5,7,9), (12,1,4,2), (2,8,4,5), [(0,0,0), (0,1,2), (1,0,0), (5,0,0)]),
  ((3,5,7,10), (1,12,2,4), (1,4,8,10), [(1,0,1), (3,0,0), (5,0,0)]),
  ((3,5,7,11), (12,1,4,2), (2,8,4,5), [(0,1,2), (1,0,0), (1,0,1), (5,0,0)]),
  ((3,5,7,14), (10,1,2,4), (2,4,8,5), [(0,0,0), (1,0,1), (3,2,3), (4,0,0)]),
  ((3,5,7,15), (9,5,1,2), (4,8,6,5), [(0,0,0), (0,1,3), (1,2,3), (2,0,0)]),
  ((3,5,9,14), (10,1,6,2), (2,8,12,9), [(0,0,0), (3,2,3), (4,0,0)]),
  ((3,5,10,13), (1,12,2,4), (1,4,8,10), [(1,0,1), (3,0,0), (5,0,0)]),
  ((3,5,11,15), (10,1,2,4), (2,4,8,5), [(1,0,1), (3,0,0), (3,2,3), (4,0,0)]),
  ((3,5,14,15), (10,1,2,4), (2,4,8,5), [(1,0,1), (3,2,3), (4,0,0)]),
  ((3,7,11,13), (6,2,1,8), (4,2,3,8), [(0,0,0), (3,0,0), (4,0,0), (5,0,0)]),
  ((3,7,12,13), (1,2,12,4), (1,2,8,12), [(0,0,0), (1,0,1), (3,0,0), (5,0,0)]),
  ((3,7,13,15), (12,4,1,2), (4,8,2,3), [(0,0,0), (1,0,1), (3,0,0), (5,0,0)]),
  ((7,11,13,14), (3,5,1,8), (4,5,6,8), [(0,1,2), (1,1,2), (1,1,3), (1,2,3), (2,1,2), (3,0,2), (3,0,3), (3,1,2), (3,1,3), (4,0,1), (4,0,2), (4,1,2)]),
  ((7,11,13,15), (8,3,5,1), (8,10,12,1), [(0,1,2), (1,1,2), (1,1,3), (1,2,3), (2,1,2), (3,0,2), (3,0,3), (3,1,2), (3,1,3), (4,0,1), (4,0,2), (4,1,2)])
]

lemma certs51_ok : certs51.all checkCert4 = true := by decide

/-- All 24 permutations of `S_4` as 4-tuples `(σ 0, σ 1, σ 2, σ 3)`. -/
def s4List : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

noncomputable def permOfTup4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (ht : t ∈ s4List) :
    { σ : Equiv.Perm (Fin 4) // σ 0 = t.1 ∧ σ 1 = t.2.1 ∧ σ 2 = t.2.2.1 ∧ σ 3 = t.2.2.2 } := by
  have hv : s4List.all (fun (a, b, c, d) =>
      a != b && a != c && a != d && b != c && b != d && c != d) = true := by decide
  have h := List.all_eq_true.mp hv t ht
  rcases t with ⟨a, b, c, d⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩
  let f : Fin 4 → Fin 4 := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have hinj : Function.Injective f := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

def permV4 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (v : V4) : V4 :=
  (getV4 v t.1, getV4 v t.2.1, getV4 v t.2.2.1, getV4 v t.2.2.2)

def permRow16 (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) (x : Fin 16) : Fin 16 :=
  fin16OfV4 (permV4 t (v4OfFin16 x))

def getRow4 (r : Row4) : Fin 4 → Fin 16
  | 0 => r.1 | 1 => r.2.1 | 2 => r.2.2.1 | 3 => r.2.2.2

def permRowsCols4 (r : Row4) (sig tau : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Row4 :=
  (permRow16 tau (getRow4 r sig.1), permRow16 tau (getRow4 r sig.2.1),
   permRow16 tau (getRow4 r sig.2.2.1), permRow16 tau (getRow4 r sig.2.2.2))

def xorV4 (u v : V4) : V4 := (xor u.1 v.1, xor u.2.1 v.2.1, xor u.2.2.1 v.2.2.1, xor u.2.2.2 v.2.2.2)
def xor16 (a b : Fin 16) : Fin 16 := fin16OfV4 (xorV4 (v4OfFin16 a) (v4OfFin16 b))

def xorSubset4 (w : Nat) (r : Row4) : Fin 16 :=
  let a0 := if w % 2 == 1 then r.1 else 0
  let a1 := if (w / 2) % 2 == 1 then r.2.1 else 0
  let a2 := if (w / 4) % 2 == 1 then r.2.2.1 else 0
  let a3 := if (w / 8) % 2 == 1 then r.2.2.2 else 0
  xor16 (xor16 (xor16 a0 a1) a2) a3

/-- All `C(15, 4) = 1,365` strictly increasing quadruples `1 ≤ r0 < r1 < r2 < r3 ≤ 15`. -/
def sortedQuads4 : List Row4 :=
  (List.finRange 16).flatMap fun r0 =>
    if 0 < r0.val then
      (List.finRange 16).flatMap fun r1 =>
        if r0.val < r1.val then
          (List.finRange 16).flatMap fun r2 =>
            if r1.val < r2.val then
              (List.finRange 16).filterMap fun r3 =>
                if r2.val < r3.val then some (r0, r1, r2, r3) else none
            else []
        else []
    else []

lemma mem_sortedQuads4 (r0 r1 r2 r3 : Fin 16)
    (h0 : 0 < r0.val) (h1 : r0.val < r1.val) (h2 : r1.val < r2.val) (h3 : r2.val < r3.val) :
    (r0, r1, r2, r3) ∈ sortedQuads4 := by
  simp only [sortedQuads4, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨r0, ?_⟩
  simp only [h0, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨r1, ?_⟩
  simp only [h1, ↓reduceIte, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨r2, ?_⟩
  simp only [h2, ↓reduceIte, List.mem_filterMap, List.mem_finRange, true_and]
  exact ⟨r3, by simp [h3]⟩

def checkQuadWitsLoop (repsArr : Array Cert4) (s4Arr : Array (Fin 4 × Fin 4 × Fin 4 × Fin 4)) :
    List Row4 → List (Bool × Nat × Nat × Nat) → Bool
  | [], [] => true
  | q :: qs, (isInv, x, y, z) :: ws =>
      let ok :=
        if isInv then
          match repsArr[x]?, s4Arr[y]?, s4Arr[z]? with
          | some c, some sig, some tau => permRowsCols4 c.1 sig tau == q
          | _, _, _ => false
        else
          decide (0 < x ∧ x < 16) && (xorSubset4 x q == 0)
      ok && checkQuadWitsLoop repsArr s4Arr qs ws
  | _, _ => false

/-- Precomputed witness for every one of the `1,365` sorted quadruples:
`840` invertible (`true, rep_i, sig_i, tau_i`) + `525` singular (`false, kernel_mask, 0, 0`). -/
def quadWits1365 : List (Bool × Nat × Nat × Nat) := [
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,13,0,0), (false,14,0,0), (false,15,0,0), (true,0,0,0),
  (true,1,0,0), (true,1,6,6), (true,2,0,0), (true,1,8,8), (true,2,2,2), (true,2,12,12), (true,3,0,0), (false,15,0,0),
  (false,14,0,0), (true,1,1,1), (true,4,0,0), (true,5,0,0), (true,6,0,0), (true,7,0,0), (true,8,0,0), (true,9,0,0),
  (true,10,0,0), (false,13,0,0), (true,1,7,7), (true,5,1,1), (true,4,6,6), (true,6,6,6), (true,7,6,6), (true,9,6,6),
  (true,8,6,6), (true,10,6,6), (true,2,1,1), (true,6,1,1), (true,6,7,7), (true,11,0,0), (true,12,0,0), (true,13,0,0),
  (true,13,6,6), (true,14,0,0), (false,13,0,0), (false,14,0,0), (false,15,0,0), (true,1,8,9), (true,2,2,3), (true,2,12,13),
  (true,3,0,1), (false,15,0,0), (false,14,0,0), (true,7,0,1), (true,8,0,1), (true,9,0,1), (true,10,0,1), (false,13,0,0),
  (true,7,6,7), (true,9,6,7), (true,8,6,7), (true,10,6,7), (true,12,0,1), (true,13,0,1), (true,13,6,7), (true,14,0,1),
  (false,13,0,0), (false,14,0,0), (false,15,0,0), (false,15,0,0), (false,14,0,0), (false,13,0,0), (false,13,0,0), (false,15,0,0),
  (false,14,0,0), (true,1,4,4), (true,4,2,2), (true,7,2,2), (true,8,2,2), (true,5,2,2), (true,6,2,2), (true,9,2,2),
  (true,10,2,2), (false,14,0,0), (false,15,0,0), (true,4,3,3), (true,15,0,0), (true,16,0,0), (true,17,0,0), (true,16,2,2),
  (true,17,2,2), (true,18,0,0), (true,19,0,0), (false,13,0,0), (true,7,3,3), (true,16,1,1), (true,20,0,0), (true,21,0,0),
  (true,22,0,0), (true,23,0,0), (true,24,0,0), (true,25,0,0), (true,8,3,3), (true,17,1,1), (true,21,1,1), (true,26,0,0),
  (true,27,0,0), (true,28,0,0), (true,29,0,0), (true,30,0,0), (false,13,0,0), (false,15,0,0), (false,14,0,0), (true,5,2,3),
  (true,6,2,3), (true,9,2,3), (true,10,2,3), (false,14,0,0), (false,15,0,0), (true,16,2,3), (true,17,2,3), (true,18,0,1),
  (true,19,0,1), (false,13,0,0), (true,22,0,1), (true,23,0,1), (true,24,0,1), (true,25,0,1), (true,27,0,1), (true,28,0,1),
  (true,29,0,1), (true,30,0,1), (false,13,0,0), (false,15,0,0), (false,14,0,0), (false,14,0,0), (false,15,0,0), (false,13,0,0),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (false,13,0,0), (true,1,7,10), (true,5,1,4), (true,7,6,8), (true,9,6,8), (true,4,6,8),
  (true,6,6,8), (true,8,6,8), (true,10,6,8), (true,2,1,4), (true,6,1,4), (true,12,0,2), (true,13,0,2), (true,6,7,10),
  (true,11,0,2), (true,13,6,8), (true,14,0,2), (false,13,0,0), (true,1,8,11), (true,2,2,5), (false,14,0,0), (false,15,0,0),
  (true,2,12,16), (true,3,0,4), (true,7,0,4), (true,8,0,4), (false,15,0,0), (false,14,0,0), (true,9,0,4), (true,10,0,4),
  (false,13,0,0), (true,7,7,10), (true,12,1,4), (false,14,0,0), (false,15,0,0), (true,9,7,10), (true,13,1,4), (false,15,0,0),
  (false,14,0,0), (false,13,0,0), (true,8,6,10), (true,10,6,10), (true,13,6,10), (true,14,0,4), (false,13,0,0), (false,13,0,0),
  (true,7,3,5), (true,16,1,4), (true,22,0,2), (true,23,0,2), (true,20,0,2), (true,21,0,2), (true,24,0,2), (true,25,0,2),
  (true,8,3,5), (true,17,1,4), (true,27,0,2), (true,28,0,2), (true,21,1,4), (true,26,0,2), (true,29,0,2), (true,30,0,2),
  (false,13,0,0), (true,5,2,5), (true,6,2,5), (false,15,0,0), (false,14,0,0), (true,9,2,5), (true,10,2,5), (true,16,2,5),
  (true,17,2,5), (false,14,0,0), (false,15,0,0), (true,18,0,4), (true,19,0,4), (false,13,0,0), (true,22,1,4), (true,27,1,4),
  (false,15,0,0), (false,14,0,0), (true,23,1,4), (true,28,1,4), (false,14,0,0), (false,15,0,0), (false,13,0,0), (true,24,0,4),
  (true,25,0,4), (true,29,0,4), (true,30,0,4), (false,13,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,13,0,0), (true,7,10,9), (true,12,4,3), (true,7,10,11),
  (true,12,4,5), (false,14,0,0), (false,15,0,0), (true,22,4,3), (true,27,4,3), (true,22,4,5), (true,27,4,5), (false,15,0,0),
  (false,14,0,0), (false,13,0,0), (false,14,0,0), (false,15,0,0), (true,31,0,0), (true,32,0,0), (false,15,0,0), (false,14,0,0),
  (true,33,0,0), (true,34,0,0), (false,13,0,0), (true,31,0,2), (true,32,0,2), (true,33,0,2), (true,34,0,2), (false,13,0,0),
  (false,13,0,0), (true,9,10,9), (true,13,4,3), (true,9,10,11), (true,13,4,5), (false,15,0,0), (false,14,0,0), (true,23,4,3),
  (true,28,4,3), (true,23,4,5), (true,28,4,5), (false,14,0,0), (false,15,0,0), (false,13,0,0), (false,15,0,0), (false,14,0,0),
  (true,33,2,1), (true,34,2,1), (false,14,0,0), (false,15,0,0), (true,35,0,0), (true,36,0,0), (false,13,0,0), (true,33,2,4),
  (true,34,2,4), (true,35,0,2), (true,36,0,2), (false,13,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (false,13,0,0), (true,4,6,9), (true,6,6,9), (true,8,6,9), (true,10,6,9), (true,6,7,11),
  (true,11,0,3), (true,13,6,9), (true,14,0,3), (false,13,0,0), (true,8,6,11), (true,10,6,11), (true,13,6,11), (true,14,0,5),
  (false,13,0,0), (false,13,0,0), (true,20,0,3), (true,21,0,3), (true,24,0,3), (true,25,0,3), (true,21,1,5), (true,26,0,3),
  (true,29,0,3), (true,30,0,3), (false,13,0,0), (true,24,0,5), (true,25,0,5), (true,29,0,5), (true,30,0,5), (false,13,0,0),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,13,0,0), (true,31,0,3), (true,32,0,3), (true,33,0,3),
  (true,34,0,3), (false,13,0,0), (false,13,0,0), (true,33,2,5), (true,34,2,5), (true,35,0,3), (true,36,0,3), (false,13,0,0),
  (false,7,0,0), (false,7,0,0), (false,13,0,0), (false,13,0,0), (false,15,0,0), (false,13,0,0), (false,14,0,0), (true,1,4,18),
  (true,7,2,12), (true,4,2,12), (true,8,2,12), (true,5,2,12), (true,9,2,12), (true,6,2,12), (true,10,2,12), (false,14,0,0),
  (false,13,0,0), (true,7,3,13), (true,20,0,6), (true,16,1,7), (true,21,0,6), (true,22,0,6), (true,24,0,6), (true,23,0,6),
  (true,25,0,6), (false,15,0,0), (true,4,3,13), (true,16,0,6), (true,15,0,6), (true,17,0,6), (true,16,2,12), (true,18,0,6),
  (true,17,2,12), (true,19,0,6), (true,8,3,13), (true,21,1,7), (true,17,1,7), (true,26,0,6), (true,27,0,6), (true,29,0,6),
  (true,28,0,6), (true,30,0,6), (false,15,0,0), (false,13,0,0), (false,14,0,0), (true,5,2,13), (true,9,2,13), (true,6,2,13),
  (true,10,2,13), (false,14,0,0), (false,13,0,0), (true,22,0,7), (true,24,0,7), (true,23,0,7), (true,25,0,7), (false,15,0,0),
  (true,16,2,13), (true,18,0,7), (true,17,2,13), (true,19,0,7), (true,27,0,7), (true,29,0,7), (true,28,0,7), (true,30,0,7),
  (false,15,0,0), (false,13,0,0), (false,14,0,0), (false,14,0,0), (false,13,0,0), (false,15,0,0), (false,11,0,0), (false,13,0,0),
  (true,1,7,20), (true,7,6,14), (true,5,1,18), (true,9,6,14), (true,4,6,14), (true,8,6,14), (true,6,6,14), (true,10,6,14),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (true,2,1,18), (true,12,0,12), (true,6,1,18), (true,13,0,12), (true,6,7,20), (true,13,6,14), (true,11,0,12),
  (true,14,0,12), (true,1,8,21), (false,13,0,0), (true,2,2,19), (false,14,0,0), (true,2,12,22), (false,15,0,0), (true,3,0,18),
  (true,7,1,18), (false,13,0,0), (true,7,7,20), (false,14,0,0), (true,12,1,18), (false,15,0,0), (true,8,0,18), (false,15,0,0),
  (true,9,0,18), (false,14,0,0), (true,10,0,18), (true,9,7,20), (false,15,0,0), (true,13,1,18), (false,14,0,0), (true,8,6,20),
  (false,13,0,0), (true,10,6,20), (true,13,7,20), (false,13,0,0), (true,14,0,18), (false,11,0,0), (true,7,5,19), (true,22,2,12),
  (true,16,4,18), (true,23,2,12), (true,20,2,12), (true,24,2,12), (true,21,2,12), (true,25,2,12), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (true,7,10,15), (false,13,0,0),
  (true,12,4,13), (true,7,10,21), (false,14,0,0), (true,12,4,19), (false,15,0,0), (true,22,5,13), (false,13,0,0), (false,14,0,0),
  (true,31,0,6), (false,15,0,0), (true,32,0,6), (true,27,4,13), (true,22,4,19), (false,15,0,0), (true,27,4,19), (false,14,0,0),
  (false,15,0,0), (true,33,0,6), (false,14,0,0), (true,34,0,6), (true,31,0,12), (false,13,0,0), (true,32,0,12), (true,33,1,12),
  (false,13,0,0), (true,34,0,12), (true,8,3,19), (true,27,0,12), (true,17,1,18), (true,28,0,12), (true,21,1,18), (true,29,0,12),
  (true,26,0,12), (true,30,0,12), (true,5,2,19), (false,13,0,0), (true,6,2,19), (false,15,0,0), (true,9,2,19), (false,14,0,0),
  (true,10,2,19), (true,16,3,19), (false,13,0,0), (true,22,1,18), (false,15,0,0), (true,27,1,18), (false,14,0,0), (true,17,2,19),
  (false,14,0,0), (true,18,0,18), (false,15,0,0), (true,19,0,18), (true,23,1,18), (false,14,0,0), (true,28,1,18), (false,15,0,0),
  (true,24,0,18), (false,13,0,0), (true,25,0,18), (true,29,1,18), (false,13,0,0), (true,30,0,18), (true,9,10,15), (false,13,0,0),
  (true,13,4,13), (true,9,10,21), (false,15,0,0), (true,13,4,19), (false,14,0,0), (true,23,5,13), (false,13,0,0), (false,15,0,0),
  (true,33,2,7), (false,14,0,0), (true,34,2,7), (true,28,4,13), (true,23,4,19), (false,14,0,0), (true,28,4,19), (false,15,0,0),
  (false,14,0,0), (true,35,0,6), (false,15,0,0), (true,36,0,6), (true,33,2,18), (false,13,0,0), (true,34,2,18), (true,35,1,12),
  (false,13,0,0), (true,36,0,12), (false,11,0,0), (false,13,0,0), (true,4,6,15), (true,8,6,15), (true,6,6,15), (true,10,6,15),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (true,6,7,21), (true,13,6,15), (true,11,0,13),
  (true,14,0,13), (true,8,6,21), (false,13,0,0), (true,10,6,21), (true,13,7,21), (false,13,0,0), (true,14,0,19), (false,11,0,0),
  (true,20,2,13), (true,24,2,13), (true,21,2,13), (true,25,2,13), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (true,31,0,13), (false,13,0,0), (true,32,0,13), (true,33,1,13), (false,13,0,0), (true,34,0,13), (true,21,1,19), (true,29,0,13),
  (true,26,0,13), (true,30,0,13), (true,24,0,19), (false,13,0,0), (true,25,0,19), (true,29,1,19), (false,13,0,0), (true,30,0,19),
  (true,33,2,19), (false,13,0,0), (true,34,2,19), (true,35,1,13), (false,13,0,0), (true,36,0,13), (false,11,0,0), (false,13,0,0),
  (false,7,0,0), (false,11,0,0), (false,13,0,0), (false,11,0,0), (true,7,19,16), (true,20,12,8), (true,22,12,8), (true,24,12,8),
  (true,16,18,10), (true,21,12,8), (true,23,12,8), (true,25,12,8), (false,11,0,0), (true,7,19,22), (true,22,12,14), (true,20,12,14),
  (true,24,12,14), (true,16,18,20), (true,23,12,14), (true,21,12,14), (true,25,12,14), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (true,7,20,17), (true,7,20,23), (false,13,0,0),
  (false,14,0,0), (true,12,18,16), (true,12,18,22), (false,15,0,0), (false,13,0,0), (true,31,6,8), (true,22,19,16), (false,14,0,0),
  (false,15,0,0), (true,32,6,8), (true,31,6,14), (true,22,19,22), (false,15,0,0), (false,14,0,0), (true,32,6,14), (false,15,0,0),
  (true,33,7,8), (true,33,7,14), (false,14,0,0), (true,27,18,16), (true,27,18,22), (false,13,0,0), (false,13,0,0), (true,34,6,8),
  (true,34,6,14), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (true,31,9,9), (true,37,0,0), (true,38,0,0), (true,39,0,0), (true,38,6,2), (true,39,6,2),
  (true,40,0,0), (true,41,0,0), (true,20,16,9), (true,22,16,15), (false,13,0,0), (true,22,22,17), (false,14,0,0), (false,15,0,0),
  (true,32,8,9), (false,13,0,0), (true,37,4,1), (false,14,0,0), (true,37,18,4), (true,42,0,0), (false,15,0,0), (true,38,4,7),
  (false,15,0,0), (true,43,0,0), (true,43,2,7), (false,14,0,0), (true,43,7,2), (false,15,0,0), (false,14,0,0), (true,44,0,0),
  (true,38,18,10), (true,43,12,10), (false,13,0,0), (false,13,0,0), (true,44,6,2), (true,45,0,0), (true,31,9,15), (true,38,0,6),
  (true,37,0,6), (true,39,0,6), (true,38,6,12), (true,40,0,6), (true,39,6,12), (true,41,0,6), (true,22,16,9), (true,20,16,15),
  (false,13,0,0), (true,22,22,23), (false,15,0,0), (false,14,0,0), (true,32,8,15), (false,13,0,0), (true,38,4,1), (false,15,0,0),
  (true,43,2,1), (true,43,0,6), (false,14,0,0), (true,37,4,7), (false,14,0,0), (true,42,0,6), (true,37,18,18), (false,15,0,0),
  (true,43,7,12), (false,14,0,0), (false,15,0,0), (true,44,0,6), (true,43,12,20), (true,38,18,20), (false,13,0,0), (false,13,0,0),
  (true,45,0,6), (true,44,6,12), (true,24,16,9), (true,24,16,15), (false,13,0,0), (false,15,0,0), (true,33,10,9), (true,33,10,15),
  (false,14,0,0), (false,13,0,0), (true,39,4,1), (true,43,10,3), (false,15,0,0), (false,14,0,0), (true,44,2,1), (true,39,4,7),
  (true,43,10,13), (false,14,0,0), (false,15,0,0), (true,44,2,7), (false,14,0,0), (true,46,0,0), (true,46,0,6), (false,15,0,0),
  (true,47,0,0), (true,47,0,6), (false,13,0,0), (false,13,0,0), (true,48,0,0), (true,48,0,6), (false,13,0,0), (false,11,0,0),
  (true,16,18,11), (true,21,12,9), (true,23,12,9), (true,25,12,9), (false,11,0,0), (true,16,18,21), (true,23,12,15), (true,21,12,15),
  (true,25,12,15), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (true,27,18,17), (true,27,18,23), (false,13,0,0),
  (false,13,0,0), (true,34,6,9), (true,34,6,15), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (true,38,6,3), (true,39,6,3), (true,40,0,1), (true,41,0,1), (true,38,18,11), (true,43,12,11), (false,13,0,0), (false,13,0,0),
  (true,44,6,3), (true,45,0,1), (true,38,6,13), (true,40,0,7), (true,39,6,13), (true,41,0,7), (true,43,12,21), (true,38,18,21),
  (false,13,0,0), (false,13,0,0), (true,45,0,7), (true,44,6,13), (true,47,0,1), (true,47,0,7), (false,13,0,0), (false,13,0,0),
  (true,48,0,1), (true,48,0,7), (false,13,0,0), (false,11,0,0), (false,11,0,0), (false,7,0,0), (false,15,0,0), (true,4,3,16),
  (true,16,0,8), (true,16,2,14), (true,18,0,8), (true,15,0,8), (true,17,0,8), (true,17,2,14), (true,19,0,8), (true,8,3,16),
  (true,21,1,10), (true,27,0,8), (true,29,0,8), (true,17,1,10), (true,26,0,8), (true,28,0,8), (true,30,0,8), (false,15,0,0),
  (true,5,2,16), (true,9,2,16), (false,13,0,0), (false,14,0,0), (true,6,2,16), (true,10,2,16), (true,22,0,10), (true,24,0,10),
  (false,14,0,0), (false,13,0,0), (true,23,0,10), (true,25,0,10), (false,15,0,0), (true,16,3,16), (true,27,1,10), (false,13,0,0),
  (false,14,0,0), (true,18,1,10), (true,29,1,10), (false,14,0,0), (false,13,0,0), (false,15,0,0), (true,17,2,16), (true,19,0,10),
  (true,28,0,10), (true,30,0,10), (false,15,0,0), (true,8,3,22), (true,27,0,14), (true,21,1,20), (true,29,0,14), (true,17,1,20),
  (true,28,0,14), (true,26,0,14), (true,30,0,14), (true,5,2,22), (false,15,0,0), (true,9,2,22), (false,13,0,0), (true,6,2,22),
  (false,14,0,0), (true,10,2,22), (true,22,1,20), (false,15,0,0), (true,16,3,22), (false,13,0,0), (true,27,1,20), (false,14,0,0),
  (true,24,0,20), (false,14,0,0), (true,23,0,20), (false,13,0,0), (true,25,0,20), (true,18,1,20), (false,14,0,0), (true,29,1,20),
  (false,13,0,0), (true,17,2,22), (false,15,0,0), (true,19,0,20), (true,28,1,20), (false,15,0,0), (true,30,0,20), (true,9,10,17),
  (true,9,10,23), (false,15,0,0), (false,13,0,0), (true,13,4,16), (true,13,4,22), (false,14,0,0), (false,15,0,0), (true,33,2,10),
  (true,23,5,16), (false,13,0,0), (false,14,0,0), (true,34,2,10), (true,33,2,20), (true,23,5,22), (false,14,0,0), (false,13,0,0),
  (true,34,2,20), (false,14,0,0), (true,35,1,8), (true,35,1,14), (false,13,0,0), (true,28,4,16), (true,28,4,22), (false,15,0,0),
  (false,15,0,0), (true,36,0,8), (true,36,0,14), (true,4,6,17), (true,8,6,17), (false,11,0,0), (false,13,0,0), (true,6,6,17),
  (true,10,6,17), (true,8,6,23), (false,11,0,0), (true,6,6,23), (false,13,0,0), (true,10,6,23), (false,11,0,0), (true,13,7,17),
  (true,13,7,23), (false,13,0,0), (false,7,0,0), (false,7,0,0), (false,7,0,0), (true,11,0,16), (true,14,0,16), (true,14,0,22),
  (true,31,0,16), (true,20,3,16), (false,11,0,0), (false,13,0,0), (true,32,0,16), (true,24,3,16), (false,11,0,0), (true,33,1,16),
  (false,13,0,0), (false,11,0,0), (true,21,2,16), (true,25,2,16), (false,7,0,0), (false,7,0,0), (true,34,0,16), (true,24,3,22),
  (true,33,1,22), (false,11,0,0), (false,13,0,0), (true,21,2,22), (false,11,0,0), (true,25,2,22), (false,11,0,0), (true,34,0,22),
  (false,7,0,0), (true,29,4,16), (true,29,4,22), (false,11,0,0), (true,35,4,16), (false,11,0,0), (false,11,0,0), (true,26,0,16),
  (true,30,0,16), (true,30,0,22), (true,36,0,16), (true,31,9,17), (true,38,0,8), (true,38,6,14), (true,40,0,8), (true,37,0,8),
  (true,39,0,8), (true,39,6,14), (true,41,0,8), (true,22,16,11), (true,22,22,21), (false,15,0,0), (true,20,16,17), (false,13,0,0),
  (false,14,0,0), (true,32,8,17), (false,15,0,0), (true,43,2,4), (false,13,0,0), (true,38,4,4), (true,43,0,8), (false,14,0,0),
  (true,43,12,18), (false,14,0,0), (true,43,6,14), (true,38,18,18), (false,13,0,0), (true,42,1,8), (false,14,0,0), (false,13,0,0),
  (true,45,0,8), (true,37,4,10), (true,37,18,20), (false,15,0,0), (false,15,0,0), (true,44,0,8), (true,44,6,14), (true,24,16,11),
  (false,15,0,0), (true,33,10,11), (true,24,16,17), (false,13,0,0), (true,33,10,17), (false,14,0,0), (true,43,10,5), (false,15,0,0),
  (false,13,0,0), (true,39,4,4), (false,14,0,0), (true,44,2,4), (true,47,0,2), (true,43,11,16), (false,14,0,0), (true,47,0,8),
  (false,13,0,0), (false,14,0,0), (true,46,1,2), (false,13,0,0), (true,48,0,2), (true,39,4,10), (false,15,0,0), (true,44,2,10),
  (true,46,0,8), (false,15,0,0), (true,48,0,8), (true,16,18,9), (true,21,12,11), (false,13,0,0), (false,11,0,0), (true,23,12,11),
  (true,25,12,11), (true,27,18,15), (true,16,19,23), (false,11,0,0), (true,27,18,21), (false,13,0,0), (true,23,13,17), (false,11,0,0),
  (false,13,0,0), (true,34,6,11), (false,11,0,0), (true,21,12,17), (true,25,12,17), (false,7,0,0), (false,7,0,0), (true,34,6,17),
  (true,38,18,9), (false,11,0,0), (true,38,7,5), (true,43,12,9), (false,13,0,0), (false,11,0,0), (true,39,7,5), (false,13,0,0),
  (true,44,6,5), (false,7,0,0), (false,7,0,0), (false,7,0,0), (true,40,0,4), (true,41,0,4), (true,45,0,4), (true,43,15,23),
  (true,47,3,4), (false,13,0,0), (false,11,0,0), (true,38,10,16), (true,38,20,23), (false,11,0,0), (true,47,2,10), (false,11,0,0),
  (false,11,0,0), (true,40,4,10), (false,11,0,0), (true,45,2,10), (false,11,0,0), (true,48,2,4), (false,7,0,0), (true,39,6,16),
  (true,41,0,10), (true,44,6,16), (true,48,0,10), (false,15,0,0), (true,24,16,21), (true,33,10,21), (true,24,16,23), (true,33,10,23),
  (false,13,0,0), (false,14,0,0), (true,43,11,19), (true,47,0,12), (true,43,11,22), (true,47,0,14), (false,14,0,0), (false,13,0,0),
  (false,15,0,0), (false,13,0,0), (false,14,0,0), (true,39,4,18), (true,44,2,18), (false,14,0,0), (false,13,0,0), (true,46,1,12),
  (true,48,0,12), (false,15,0,0), (true,39,4,20), (true,44,2,20), (true,46,1,14), (true,48,0,14), (false,15,0,0), (true,16,19,15),
  (true,27,18,9), (true,16,19,17), (true,27,18,11), (false,11,0,0), (false,13,0,0), (true,21,12,21), (false,13,0,0), (true,23,12,21),
  (false,11,0,0), (true,25,12,21), (true,23,13,23), (false,13,0,0), (false,11,0,0), (true,34,6,21), (true,21,12,23), (false,11,0,0),
  (true,25,12,23), (false,11,0,0), (true,34,6,23), (false,7,0,0), (true,38,20,15), (false,13,0,0), (true,43,14,15), (true,38,10,19),
  (false,11,0,0), (true,43,15,17), (false,13,0,0), (true,47,3,18), (false,11,0,0), (true,38,20,17), (true,38,10,22), (false,11,0,0),
  (true,47,3,20), (false,11,0,0), (false,11,0,0), (false,11,0,0), (false,13,0,0), (true,39,7,19), (true,44,6,19), (false,7,0,0),
  (false,7,0,0), (false,7,0,0), (true,40,1,18), (true,45,0,18), (true,41,0,18), (false,11,0,0), (true,40,4,20), (true,45,2,20),
  (false,7,0,0), (false,7,0,0), (true,48,2,18), (true,39,7,22), (true,44,6,22), (true,41,0,20), (true,48,2,20), (true,18,18,9),
  (true,29,18,9), (true,18,18,11), (true,29,18,11), (false,13,0,0), (false,11,0,0), (true,29,18,15), (true,18,18,21), (false,13,0,0),
  (true,29,18,21), (false,11,0,0), (false,13,0,0), (true,35,18,9), (true,35,18,15), (false,11,0,0), (true,29,18,17), (true,29,18,23),
  (false,11,0,0), (true,35,18,17), (false,11,0,0), (false,11,0,0), (true,40,18,9), (true,42,18,9), (false,13,0,0), (false,11,0,0),
  (true,45,12,9), (false,13,0,0), (true,46,18,3), (false,11,0,0), (true,48,12,3), (true,40,18,11), (false,11,0,0), (true,45,12,11),
  (false,11,0,0), (true,48,12,5), (false,7,0,0), (false,13,0,0), (false,11,0,0), (true,46,18,13), (true,48,12,13), (false,11,0,0),
  (true,40,18,21), (true,45,12,21), (false,7,0,0), (false,7,0,0), (true,48,12,19), (false,7,0,0), (false,7,0,0), (false,7,0,0),
  (true,49,0,0), (true,50,0,0), (true,50,0,6), (true,46,18,16), (true,48,12,16), (true,48,12,22), (true,50,0,8), (false,15,0,0),
  (true,15,0,9), (true,17,0,9), (true,17,2,15), (true,19,0,9), (true,17,1,11), (true,26,0,9), (true,28,0,9), (true,30,0,9),
  (false,15,0,0), (true,17,2,17), (true,19,0,11), (true,28,0,11), (true,30,0,11), (false,15,0,0), (true,17,1,21), (true,28,0,15),
  (true,26,0,15), (true,30,0,15), (true,17,2,23), (false,15,0,0), (true,19,0,21), (true,28,1,21), (false,15,0,0), (true,30,0,21),
  (true,28,4,17), (true,28,4,23), (false,15,0,0), (false,15,0,0), (true,36,0,9), (true,36,0,15), (true,26,0,17), (true,30,0,17),
  (true,30,0,23), (true,36,0,17), (true,37,0,9), (true,39,0,9), (true,39,6,15), (true,41,0,9), (true,37,4,11), (true,37,18,21),
  (false,15,0,0), (false,15,0,0), (true,44,0,9), (true,44,6,15), (true,39,4,11), (false,15,0,0), (true,44,2,11), (true,46,0,9),
  (false,15,0,0), (true,48,0,9), (true,39,6,17), (true,41,0,11), (true,44,6,17), (true,48,0,11), (false,15,0,0), (true,39,4,21),
  (true,44,2,21), (true,46,1,15), (true,48,0,15), (false,15,0,0), (true,39,7,23), (true,44,6,23), (true,41,0,21), (true,48,2,21),
  (true,46,18,17), (true,48,12,17), (true,48,12,23), (true,50,0,9), (false,15,0,0)
]

set_option maxRecDepth 8192 in
lemma quadWits1365_ok :
    checkQuadWitsLoop certs51.toArray s4List.toArray sortedQuads4 quadWits1365 = true := by
  decide

lemma checkQuadWitsLoop_sound (repsArr : Array Cert4) (s4Arr : Array (Fin 4 × Fin 4 × Fin 4 × Fin 4)) :
    ∀ (qs : List Row4) (ws : List (Bool × Nat × Nat × Nat)),
      checkQuadWitsLoop repsArr s4Arr qs ws = true →
      ∀ q ∈ qs,
        (∃ c ∈ repsArr.toList, ∃ sig ∈ s4Arr.toList, ∃ tau ∈ s4Arr.toList, permRowsCols4 c.1 sig tau = q) ∨
        (∃ w : Nat, 0 < w ∧ w < 16 ∧ xorSubset4 w q = 0)
  | [], [], _, _, hq => by simp at hq
  | [], _ :: _, h, _, _ => by simp [checkQuadWitsLoop] at h
  | _ :: _, [], h, _, _ => by simp [checkQuadWitsLoop] at h
  | q0 :: qs, (isInv, x, y, z) :: ws, h, q, hq => by
      simp only [checkQuadWitsLoop, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | htail
      · cases isInv
        · right
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          exact ⟨x, h.1.1.1, h.1.1.2, h.1.2⟩
        · left
          simp only [↓reduceIte] at h
          cases hx : repsArr[x]? with
          | none => simp [hx] at h
          | some c =>
            cases hy : s4Arr[y]? with
            | none => simp [hx, hy] at h
            | some sig =>
              cases hz : s4Arr[z]? with
              | none => simp [hx, hy, hz] at h
              | some tau =>
                simp only [hx, hy, hz] at h
                have hrow_eq : permRowsCols4 c.1 sig tau = q := by
                  have hpair : ∀ {α β : Type} [BEq α] [BEq β],
                      (∀ a b : α, (a == b) = true → a = b) → (∀ a b : β, (a == b) = true → a = b) →
                      ∀ p1 p2 : α × β, (p1 == p2) = true → p1 = p2 := by
                    intro _ _ _ _ ha hb ⟨a1, b1⟩ ⟨a2, b2⟩ hp
                    simp only [BEq.beq, Bool.and_eq_true] at hp
                    exact Prod.ext (ha _ _ hp.1) (hb _ _ hp.2)
                  have hf : ∀ a b : Fin 16, (a == b) = true → a = b := fun a b hab => Fin.ext (Nat.eq_of_beq_eq_true hab)
                  exact hpair hf (hpair hf (hpair hf hf)) _ _ h.1
                have hc_mem : c ∈ repsArr.toList := by
                  rcases Array.getElem?_eq_some_iff.mp hx with ⟨hlt, rfl⟩; exact Array.getElem_mem_toList hlt
                have hsig_mem : sig ∈ s4Arr.toList := by
                  rcases Array.getElem?_eq_some_iff.mp hy with ⟨hlt, rfl⟩; exact Array.getElem_mem_toList hlt
                have htau_mem : tau ∈ s4Arr.toList := by
                  rcases Array.getElem?_eq_some_iff.mp hz with ⟨hlt, rfl⟩; exact Array.getElem_mem_toList hlt
                exact ⟨c, hc_mem, sig, hsig_mem, tau, htau_mem, hrow_eq⟩
      · exact checkQuadWitsLoop_sound repsArr s4Arr qs ws h.2 q htail

/-- Sorting 4 pairwise distinct elements of `Fin 16` via an explicit permutation `σ ∈ S_4`. -/
lemma exists_sort_perm4 (f : Fin 4 → Fin 16) (hinj : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 4),
      (f (σ 0)).val < (f (σ 1)).val ∧ (f (σ 1)).val < (f (σ 2)).val ∧ (f (σ 2)).val < (f (σ 3)).val := by
  let S : Finset (Fin 16) := Finset.univ.image f
  have hcard : S.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin 4 ≃o S := S.orderIsoOfFin hcard
  have hex : ∀ i : Fin 4, ∃ j : Fin 4, f j = (e i).val := fun i => Finset.mem_image.mp (e i).property |>.imp fun j hj => hj.2
  let g : Fin 4 → Fin 4 := fun i => Classical.choose (hex i)
  have hg : ∀ i : Fin 4, f (g i) = (e i).val := fun i => Classical.choose_spec (hex i)
  have hginj : Function.Injective g := by
    intro i j hij
    have h1 : (e i).val = (e j).val := by rw [← hg i, ← hg j, hij]
    exact e.injective (Subtype.ext h1)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_, ?_, ?_⟩
  · show (f (g 0)).val < (f (g 1)).val
    rw [hg 0, hg 1]; exact e.strictMono (by decide : (0 : Fin 4) < 1)
  · show (f (g 1)).val < (f (g 2)).val
    rw [hg 1, hg 2]; exact e.strictMono (by decide : (1 : Fin 4) < 2)
  · show (f (g 2)).val < (f (g 3)).val
    rw [hg 2, hg 3]; exact e.strictMono (by decide : (2 : Fin 4) < 3)

/-! ## Section 4: Main Certified Theorems (Universal Survival at `n = 4`) -/

set_option maxHeartbeats 400000 in
/-- **Proposition 2A (`n = 4`, Mod-2 Universal Survival)**:
For EVERY invertible `A0 : Matrix (Fin 4) (Fin 4) (ZMod 2)` (all `20,160` matrices in `GL_4(F_2)`),
there exist invertible `P, Pinv : Matrix (Fin 4) (Fin 4) (ZMod 2)` with `P * Pinv = 1` such that
`deltaN A0 P Pinv ∈ LinearMap.range (linMapEff (ZMod 2) 4)`. -/
theorem prop_2A_n4_every_basepoint_survives (A0 : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hA0 : IsUnit A0.det) :
    ∃ P Pinv : Matrix (Fin 4) (Fin 4) (ZMod 2),
      P * Pinv = 1 ∧ deltaN A0 P Pinv ∈ LinearMap.range (linMapEff (ZMod 2) 4) := by
  have hdet_ne : A0.det ≠ 0 := hA0.ne_zero
  let rowOf (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (i : Fin 4) : Fin 16 :=
    fin16OfV4 (ofZ4 (M i 0), ofZ4 (M i 1), ofZ4 (M i 2), ofZ4 (M i 3))
  have hrow_eq_iff : ∀ (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) (i j : Fin 4),
      rowOf M i = rowOf M j → (∀ c : Fin 4, M i c = M j c) := by
    intro M i j hij c
    have hv := congrArg v4OfFin16 hij
    simp only [rowOf, v4OfFin16_fin16OfV4, Prod.mk.injEq] at hv
    have hinj : ∀ x y : ZMod 2, ofZ4 x = ofZ4 y → x = y := fun x y h => by
      rw [← toZ4_ofZ4 x, ← toZ4_ofZ4 y, h]
    fin_cases c
    · exact hinj _ _ hv.1
    · exact hinj _ _ hv.2.1
    · exact hinj _ _ hv.2.2.1
    · exact hinj _ _ hv.2.2.2
  have hrow_ne : ∀ i j : Fin 4, i ≠ j → rowOf A0 i ≠ rowOf A0 j := by
    intro i j hij heq
    exact hdet_ne (Matrix.det_zero_of_row_eq hij (funext (hrow_eq_iff A0 i j heq)))
  have hrow_inj : Function.Injective (rowOf A0) := by
    intro i j hij; by_contra hne; exact hrow_ne i j hne hij
  rcases exists_sort_perm4 (rowOf A0) hrow_inj with ⟨σ0, hs01, hs12, hs23⟩
  let A1 : Matrix (Fin 4) (Fin 4) (ZMod 2) := permMat (ZMod 2) σ0 * A0 * permMat (ZMod 2) (1 : Equiv.Perm (Fin 4))⁻¹
  have hA1_entry : ∀ i j : Fin 4, A1 i j = A0 (σ0 i) j := fun i j => by
    simpa [A1] using permMat_left_right_apply σ0 (1 : Equiv.Perm (Fin 4)) A0 i j
  have hA1_det_ne : A1.det ≠ 0 := by
    have hdet_perm : (permMat (ZMod 2) σ0).det ≠ 0 := by
      have h1 : (permMat (ZMod 2) σ0).det * (permMat (ZMod 2) σ0⁻¹).det = 1 := by
        rw [← Matrix.det_mul, permMat_mul_inv, Matrix.det_one]
      intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
    have h1 : permMat (ZMod 2) (1 : Equiv.Perm (Fin 4))⁻¹ = 1 := by
      ext i j; simp [permMat, Matrix.one_apply]
    simp only [A1, h1, Matrix.mul_one, Matrix.det_mul]
    exact mul_ne_zero hdet_perm hdet_ne
  let q : Row4 := (rowOf A1 0, rowOf A1 1, rowOf A1 2, rowOf A1 3)
  have hrow_A1 : ∀ i : Fin 4, rowOf A1 i = rowOf A0 (σ0 i) := fun i => by
    simp [rowOf, hA1_entry]
  have hq0_pos : 0 < q.1.val := by
    by_contra h0
    have hz : q.1 = 0 := Fin.ext (by omega)
    have hrow0 : ∀ c : Fin 4, A1 0 c = 0 := by
      intro c
      have hv := congrArg v4OfFin16 hz
      simp only [q, rowOf, v4OfFin16_fin16OfV4] at hv
      have hv0 : v4OfFin16 0 = (false, false, false, false) := rfl
      rw [hv0] at hv
      simp only [Prod.mk.injEq] at hv
      have hof : ∀ x : ZMod 2, ofZ4 x = false → x = 0 := fun x hx => by rw [← toZ4_ofZ4 x, hx]; rfl
      fin_cases c
      · exact hof _ hv.1
      · exact hof _ hv.2.1
      · exact hof _ hv.2.2.1
      · exact hof _ hv.2.2.2
    exact hA1_det_ne (Matrix.det_eq_zero_of_row_eq_zero 0 hrow0)
  have hq01 : q.1.val < q.2.1.val := by simp only [q, hrow_A1]; exact hs01
  have hq12 : q.2.1.val < q.2.2.1.val := by simp only [q, hrow_A1]; exact hs12
  have hq23 : q.2.2.1.val < q.2.2.2.val := by simp only [q, hrow_A1]; exact hs23
  have hq_mem : q ∈ sortedQuads4 := mem_sortedQuads4 q.1 q.2.1 q.2.2.1 q.2.2.2 hq0_pos hq01 hq12 hq23
  have hlookup := checkQuadWitsLoop_sound certs51.toArray s4List.toArray sortedQuads4 quadWits1365
    quadWits1365_ok q hq_mem
  rcases hlookup with ⟨c, hc_mem, sig_t, hsig_mem, tau_t, htau_mem, hperm_eq⟩ | ⟨w, hw0, hw16, hxor0⟩
  · change c ∈ certs51 at hc_mem
    change sig_t ∈ s4List at hsig_mem
    change tau_t ∈ s4List at htau_mem
    rcases permOfTup4 sig_t hsig_mem with ⟨σ1, hσ1_0, hσ1_1, hσ1_2, hσ1_3⟩
    rcases permOfTup4 tau_t htau_mem with ⟨τ1, hτ1_0, hτ1_1, hτ1_2, hτ1_3⟩
    have hc_ok := List.all_eq_true.mp certs51_ok c hc_mem
    simp only [checkCert4, Bool.and_eq_true, List.isEmpty_iff] at hc_ok
    rcases hc_ok with ⟨⟨hpinv_id, hsol_le⟩, hpoly_empty⟩
    let Arep := toMat4 (matOfRows4 c.1)
    let Prep := toMat4 (matOfRows4 c.2.1)
    let Prepinv := toMat4 (matOfRows4 c.2.2.1)
    have hPrep_inv : Prep * Prepinv = 1 := by
      rw [← mul4_toMat4, m4_eq_of_beq hpinv_id, toMat4_id4]
    have hdelta_rep : deltaN Arep Prep Prepinv ∈ LinearMap.range (linMapEff (ZMod 2) 4) := by
      have hsum0 : denotePoly6 (delta4PolyB (matOfRows4 c.1) (matOfRows4 c.2.1) (matOfRows4 c.2.2.1)) +
          denotePoly6 (leffPolyB c.2.2.2) = 0 := by
        rw [← denotePoly6_addPoly6, hpoly_empty]; rfl
      rw [denotePoly6_delta4PolyB] at hsum0
      have heq : deltaN Arep Prep Prepinv = denotePoly6 (leffPolyB c.2.2.2) :=
        CharTwo.add_eq_zero.mp hsum0
      rw [heq]
      exact denotePoly6_leffPolyB_mem_range c.2.2.2 hsol_le
    have hA1_eq : A1 = permMat (ZMod 2) σ1 * Arep * permMat (ZMod 2) τ1⁻¹ := by
      ext i j
      rw [permMat_left_right_apply]
      have hqi : getRow4 (permRowsCols4 c.1 sig_t tau_t) i = rowOf A1 i := by
        rw [hperm_eq]; fin_cases i <;> rfl
      have hvi := congrArg v4OfFin16 hqi
      have hg : getV4 (v4OfFin16 (getRow4 (permRowsCols4 c.1 sig_t tau_t) i)) j =
          getV4 (v4OfFin16 (rowOf A1 i)) j := congrArg (fun v => getV4 v j) hvi
      have hR : getV4 (v4OfFin16 (rowOf A1 i)) j = ofZ4 (A1 i j) := by
        simp only [rowOf, v4OfFin16_fin16OfV4]; fin_cases j <;> rfl
      have hL : getV4 (v4OfFin16 (getRow4 (permRowsCols4 c.1 sig_t tau_t) i)) j =
          getM4 (matOfRows4 c.1) (σ1 i) (τ1 j) := by
        have hget_row : ∀ (k l : Fin 4), getV4 (v4OfFin16 (getRow4 c.1 k)) l = getM4 (matOfRows4 c.1) k l := by
          intro k l; fin_cases k <;> fin_cases l <;> rfl
        have hget_tau : ∀ (x : Fin 16) (k : Fin 4),
            getV4 (v4OfFin16 (permRow16 tau_t x)) k = getV4 (v4OfFin16 x) (τ1 k) := by
          intro x k
          simp only [permRow16, v4OfFin16_fin16OfV4, permV4]
          fin_cases k
          · simp [getV4, hτ1_0]
          · simp [getV4, hτ1_1]
          · simp [getV4, hτ1_2]
          · simp [getV4, hτ1_3]
        match i with
        | 0 => change getV4 (v4OfFin16 (permRow16 tau_t (getRow4 c.1 sig_t.1))) j = _; rw [hget_tau, hget_row, hσ1_0]
        | 1 => change getV4 (v4OfFin16 (permRow16 tau_t (getRow4 c.1 sig_t.2.1))) j = _; rw [hget_tau, hget_row, hσ1_1]
        | 2 => change getV4 (v4OfFin16 (permRow16 tau_t (getRow4 c.1 sig_t.2.2.1))) j = _; rw [hget_tau, hget_row, hσ1_2]
        | 3 => change getV4 (v4OfFin16 (permRow16 tau_t (getRow4 c.1 sig_t.2.2.2))) j = _; rw [hget_tau, hget_row, hσ1_3]
      rw [hL, hR] at hg
      have hA1ij := congrArg toZ4 hg
      rw [toZ4_ofZ4] at hA1ij
      exact hA1ij.symm
    have hA0_eq : A0 = permMat (ZMod 2) (σ1 * σ0⁻¹) * Arep * permMat (ZMod 2) τ1⁻¹ := by
      have h1 : permMat (ZMod 2) (1 : Equiv.Perm (Fin 4))⁻¹ = 1 := by
        ext i j; simp [permMat, Matrix.one_apply]
      have hA1' : A1 = permMat (ZMod 2) σ0 * A0 := by
        show permMat (ZMod 2) σ0 * A0 * permMat (ZMod 2) (1 : Equiv.Perm (Fin 4))⁻¹ = permMat (ZMod 2) σ0 * A0
        rw [h1, Matrix.mul_one]
      have hmul_perm : permMat (ZMod 2) σ0⁻¹ * permMat (ZMod 2) σ1 = permMat (ZMod 2) (σ1 * σ0⁻¹) := by
        ext i j
        simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Equiv.Perm.mul_apply]
        rw [Finset.sum_eq_single (σ0⁻¹ i)]
        · simp; rfl
        · intro x _ hx; have hx' : σ0.symm i ≠ x := Ne.symm hx; simp [hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      calc A0 = permMat (ZMod 2) σ0⁻¹ * (permMat (ZMod 2) σ0 * A0) := by
              rw [← Matrix.mul_assoc, permMat_inv_mul, Matrix.one_mul]
        _ = permMat (ZMod 2) σ0⁻¹ * (permMat (ZMod 2) σ1 * Arep * permMat (ZMod 2) τ1⁻¹) := by
              rw [← hA1', hA1_eq]
        _ = (permMat (ZMod 2) σ0⁻¹ * permMat (ZMod 2) σ1) * Arep * permMat (ZMod 2) τ1⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = permMat (ZMod 2) (σ1 * σ0⁻¹) * Arep * permMat (ZMod 2) τ1⁻¹ := by
              rw [hmul_perm]
    let P_out := permMat (ZMod 2) τ1 * Prep
    let Pinv_out := Prepinv * permMat (ZMod 2) τ1⁻¹
    refine ⟨P_out, Pinv_out, ?_, ?_⟩
    · calc P_out * Pinv_out = permMat (ZMod 2) τ1 * (Prep * Prepinv) * permMat (ZMod 2) τ1⁻¹ := by
              simp only [P_out, Pinv_out, Matrix.mul_assoc]
        _ = 1 := by rw [hPrep_inv, Matrix.mul_one, permMat_mul_inv]
    · rw [hA0_eq, deltaN_left_right_perm (σ1 * σ0⁻¹) τ1 Arep Prep Prepinv hPrep_inv]
      exact hdelta_rep
  · exfalso
    let coeff : Fin 4 → ZMod 2 := fun i =>
      match i with
      | 0 => toZ4 (w % 2 == 1)
      | 1 => toZ4 ((w / 2) % 2 == 1)
      | 2 => toZ4 ((w / 4) % 2 == 1)
      | 3 => toZ4 ((w / 8) % 2 == 1)
    have hcoeff_ne0 : ∃ i : Fin 4, coeff i ≠ 0 := by
      have hw_bits : w % 2 = 1 ∨ (w / 2) % 2 = 1 ∨ (w / 4) % 2 = 1 ∨ (w / 8) % 2 = 1 := by omega
      rcases hw_bits with h | h | h | h
      · exact ⟨0, by simp [coeff, h, toZ4]⟩
      · exact ⟨1, by simp [coeff, h, toZ4]⟩
      · exact ⟨2, by simp [coeff, h, toZ4]⟩
      · exact ⟨3, by simp [coeff, h, toZ4]⟩
    have hlin0 : ∀ j : Fin 4, ∑ i : Fin 4, coeff i * A1 i j = 0 := by
      intro j
      have hbit : toZ4 (getV4 (v4OfFin16 (xorSubset4 w q)) j) = 0 := by
        rw [hxor0]; fin_cases j <;> rfl
      have hxor_bit : ∀ x y : Fin 16, toZ4 (getV4 (v4OfFin16 (xor16 x y)) j) =
          toZ4 (getV4 (v4OfFin16 x) j) + toZ4 (getV4 (v4OfFin16 y) j) := by
        intro x y; rw [xor16, v4OfFin16_fin16OfV4]; fin_cases j <;> simp [getV4, xorV4, toZ4_xor]
      have hite_bit : ∀ (b : Bool) (x : Fin 16), toZ4 (getV4 (v4OfFin16 (if b then x else 0)) j) =
          toZ4 b * toZ4 (getV4 (v4OfFin16 x) j) := by
        intro b x; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, toZ4, zero_mul]; fin_cases j <;> rfl
        · simp [toZ4]
      have hrow_bit : ∀ i : Fin 4, toZ4 (getV4 (v4OfFin16 (rowOf A1 i)) j) = A1 i j := by
        intro i; simp only [rowOf, v4OfFin16_fin16OfV4]; fin_cases j <;> exact toZ4_ofZ4 _
      simp only [xorSubset4, hxor_bit, hite_bit, q, hrow_bit] at hbit
      simpa only [Fin.sum_univ_four, coeff] using hbit
    have hu : IsUnit A1.det := isUnit_iff_ne_zero.mpr hA1_det_ne
    have hmul : A1 * A1⁻¹ = 1 := Matrix.mul_nonsing_inv A1 hu
    rcases hcoeff_ne0 with ⟨k, hk⟩
    have h0 : ∑ i : Fin 4, coeff i * (A1 * A1⁻¹) i k = 0 := by
      simp only [Matrix.mul_apply]
      calc ∑ i : Fin 4, coeff i * ∑ j : Fin 4, A1 i j * A1⁻¹ j k
          = ∑ j : Fin 4, (∑ i : Fin 4, coeff i * A1 i j) * A1⁻¹ j k := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hlin0 j, zero_mul]
    rw [hmul] at h0
    have hk0 : coeff k = 0 := by
      rw [Finset.sum_eq_single k] at h0
      · simpa using h0
      · intro i _ hik; simp [hik]
      · intro h; exact absurd (Finset.mem_univ k) h
    exact hk hk0

/-- **Proposition 2A (`n = 4`, Mod-4 Universal Slice Existence)**:
For EVERY invertible `A0 : Matrix (Fin 4) (Fin 4) (ZMod 4)`, there exist invertible
`P, Pinv : Matrix (Fin 4) (Fin 4) (ZMod 4)` with `P * Pinv = 1` and a linear matrix function
`Y(t) = ∑_{i<j} t_{ij} D_{ij}` over `ZMod 4` such that
`perm_4(A0 + A0 P (U(t) + 2 Y(t)) P⁻¹) = perm_4(A0)` identically in `(ZMod 4)[t_{ij}]`. -/
theorem prop_2A_n4_mod4_slice_exists (A0 : Matrix (Fin 4) (Fin 4) (ZMod 4))
    (hA0 : IsUnit A0.det) :
    ∃ P Pinv : Matrix (Fin 4) (Fin 4) (ZMod 4),
      P * Pinv = 1 ∧
      ∃ D : Edge 4 → Matrix (Fin 4) (Fin 4) (ZMod 4),
        let Y : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) (ZMod 4)) :=
          ∑ e : Edge 4, (MvPolynomial.X e.1 : MvPolynomial (Fin 4 × Fin 4) (ZMod 4)) • (D e).map MvPolynomial.C
        let X : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4 × Fin 4) (ZMod 4)) :=
          A0.map (MvPolynomial.C (σ := Fin 4 × Fin 4)) * P.map (MvPolynomial.C (σ := Fin 4 × Fin 4)) *
            (strictUpperU (ZMod 4) 4 + (2 : MvPolynomial (Fin 4 × Fin 4) (ZMod 4)) • Y) *
            Pinv.map (MvPolynomial.C (σ := Fin 4 × Fin 4))
        (A0.map (MvPolynomial.C (σ := Fin 4 × Fin 4)) + X).permanent =
          (A0.map (MvPolynomial.C (σ := Fin 4 × Fin 4))).permanent := by
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have hπ_surj : Function.Surjective π := by
    intro y; fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have h2_iff : ∀ x : ZMod 4, (2 : ZMod 4) * x = 0 ↔ π x = 0 := by
    intro x; fin_cases x <;> decide
  have hA0_bar : IsUnit (A0.map π).det := by
    have hdet : (A0.map π).det = π A0.det := by rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hdet]; exact hA0.map π
  rcases prop_2A_n4_every_basepoint_survives (A0.map π) hA0_bar with ⟨Pbar, Pbarinv, hPb, hmem⟩
  let liftZ4 : ZMod 2 → ZMod 4 := fun x => if x = 0 then 0 else 1
  have hπ_lift : ∀ x : ZMod 2, π (liftZ4 x) = x := fun x => by fin_cases x <;> rfl
  let P : Matrix (Fin 4) (Fin 4) (ZMod 4) := Pbar.map liftZ4
  have hP_map : P.map π = Pbar := by ext i j; simp [P, hπ_lift]
  have hP_det_bar : π P.det = 1 := by
    have hdet : π P.det = (P.map π).det := by rw [← RingHom.mapMatrix_apply, RingHom.map_det]
    rw [hdet, hP_map]
    have h1 : Pbar.det * Pbarinv.det = 1 := by rw [← Matrix.det_mul, hPb, Matrix.det_one]
    have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz Pbar.det with h0 | h1'
    · rw [h0, zero_mul] at h1; exact absurd h1 zero_ne_one
    · exact h1'
  have hP_unit : IsUnit P.det := by
    have hunit : ∀ x : ZMod 4, π x = 1 → IsUnit x := by
      intro x hx; fin_cases x
      · exact absurd hx (by decide)
      · exact isUnit_one
      · exact absurd hx (by decide)
      · exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
    exact hunit P.det hP_det_bar
  let Pinv : Matrix (Fin 4) (Fin 4) (ZMod 4) := P⁻¹
  have hPP : P * Pinv = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hPinv_map : Pinv.map π = Pbarinv := by
    have h1 : Pbar * Pinv.map π = 1 := by
      rw [← hP_map, ← Matrix.map_mul, hPP, Matrix.map_one π (map_zero _) (map_one _)]
    have hPb_det : IsUnit Pbar.det := isUnit_iff_exists_inv.mpr ⟨Pbarinv.det, by rw [← Matrix.det_mul, hPb, Matrix.det_one]⟩
    have hPb' : Pbarinv * Pbar = 1 := by
      have hEq : Pbarinv = Pbar⁻¹ := by
        calc Pbarinv = 1 * Pbarinv := (Matrix.one_mul _).symm
          _ = (Pbar⁻¹ * Pbar) * Pbarinv := by rw [Matrix.nonsing_inv_mul Pbar hPb_det]
          _ = Pbar⁻¹ * (Pbar * Pbarinv) := by rw [Matrix.mul_assoc]
          _ = Pbar⁻¹ := by rw [hPb, Matrix.mul_one]
      rw [hEq, Matrix.nonsing_inv_mul Pbar hPb_det]
    calc Pinv.map π = 1 * Pinv.map π := (Matrix.one_mul _).symm
      _ = (Pbarinv * Pbar) * Pinv.map π := by rw [hPb']
      _ = Pbarinv * (Pbar * Pinv.map π) := by rw [Matrix.mul_assoc]
      _ = Pbarinv := by rw [h1, Matrix.mul_one]
  refine ⟨P, Pinv, hPP, ?_⟩
  rw [prop_1_lift_iff_mem_range_linMapEff π hπ_surj h2_iff A0 P Pinv hA0 hPP, hP_map, hPinv_map]
  exact hmem

end PermSlices.N4Survival
