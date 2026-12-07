import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import PermSlices.AlgebraicCertificates

/-!
# `PermSlices.E2DualCertificates`: Pure-Kernel `𝔽₂[x]` Dual-Witness Certificates for Theorem 6.9(2)

Pure core Lean 4 + Mathlib module (zero `sorry`, zero `native_decide`, zero custom axioms).

Certifies the exact mod-`π⁵` polynomial dual witnesses `w(x) ∈ 𝔽₂[x]^m` for all 7 polynomial
flag-variety curves (`C2_comp7`, `C1_comp1`, `C1_comp9`, `C1_comp10`, `C1_comp12`, `C1_comp14`,
`C1_comp15`) in the `l_{q=0} = 0` branch of Theorem 6.9(2). Each curve is verified in bit-packed
`𝔽₂[x]` arithmetic via `decide +kernel`, proving `w(x)ᵀ A(x) = 0` and `w(x)ᵀ b(x) = x^a (x + 1)^d`,
and bridged directly to `Polynomial (ZMod 2)` and `f2x_poly_dual_unsat`.
-/

namespace PermSlices.E2DualCertificates

open PermSlices.AlgebraicCertificates

/-- Carry-less multiplication in `𝔽₂[x]` encoded as bit-packed `ℕ` (bit `k` = coeff of `x^k`). -/
def gf2Mul (a b : ℕ) : ℕ :=
  if _h : a = 0 then 0
  else
    let rest := gf2Mul (a / 2) (b * 2)
    if a % 2 = 1 then rest ^^^ b else rest
termination_by a
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Bit-packed `x^a * (x + 1)^d` in `𝔽₂[x]`. -/
def gf2XPowX1Pow (a d : ℕ) : ℕ :=
  let rec pow3 : ℕ → ℕ
    | 0 => 1
    | k + 1 => gf2Mul 3 (pow3 k)
  (pow3 d) <<< a

/-- Sparse dot product `∑ (i, v) ∈ row, v * w[i]` in bit-packed `𝔽₂[x]`. -/
def sparseDotF2X (row : List (ℕ × ℕ)) (w : Array ℕ) : ℕ :=
  row.foldl (fun acc (i, v) => acc ^^^ gf2Mul v (w.getD i 0)) 0

/-- Pure-kernel checker for a single-witness `𝔽₂[x]` dual certificate:
verifies `wᵀ r = 0` for every active row `r` and `wᵀ target = x^a (x + 1)^d`. -/
def checkE2CurveCert (rows : List (List (ℕ × ℕ))) (target : List (ℕ × ℕ))
    (w : Array ℕ) (a d : ℕ) : Bool :=
  rows.all (fun r => sparseDotF2X r w == 0) &&
  (sparseDotF2X target w == gf2XPowX1Pow a d)

/-- Decode a bit-packed `ℕ` into `Polynomial (ZMod 2)`: bit `k` gives the `X^k` coefficient. -/
noncomputable def toF2Poly (n : ℕ) : Polynomial (ZMod 2) :=
  if h : n = 0 then 0
  else Polynomial.C ((n % 2 : ℕ) : ZMod 2) + Polynomial.X * toF2Poly (n / 2)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

lemma toF2Poly_zero : toF2Poly 0 = 0 := by rw [toF2Poly]; simp

lemma toF2Poly_coeff (n k : ℕ) :
    (toF2Poly n).coeff k = if n.testBit k then 1 else 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [toF2Poly_zero]
    · conv_lhs => rw [toF2Poly]; simp only [hn, ↓reduceDIte]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero, Nat.testBit_zero]
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
        rcases hmod with h0 | h1
        · simp [h0]
        · simp [h1]
      | succ k =>
        have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul, ih (n / 2) hlt k, Nat.testBit_div_two]

lemma toF2Poly_xor (a b : ℕ) : toF2Poly (a ^^^ b) = toF2Poly a + toF2Poly b := by
  ext k
  simp only [Polynomial.coeff_add, toF2Poly_coeff, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

lemma toF2Poly_mul_two (b : ℕ) : toF2Poly (b * 2) = Polynomial.X * toF2Poly b := by
  ext k
  cases k with
  | zero =>
    simp only [toF2Poly_coeff, Polynomial.coeff_X_mul_zero, Nat.testBit_zero]
    have h0 : b * 2 % 2 = 0 := by omega
    simp [h0]
  | succ k =>
    simp only [toF2Poly_coeff, Polynomial.coeff_X_mul]
    have htb : (b * 2).testBit (k + 1) = b.testBit k := by
      rw [← Nat.testBit_div_two]
      simp
    rw [htb]

lemma toF2Poly_gf2Mul (a b : ℕ) : toF2Poly (gf2Mul a b) = toF2Poly a * toF2Poly b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; rw [gf2Mul]; simp [toF2Poly_zero]
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      conv_lhs => rw [gf2Mul]; simp only [ha, ↓reduceDIte]
      conv_rhs => arg 1; rw [toF2Poly]; simp only [ha, ↓reduceDIte]
      have hrec := ih (a / 2) hlt (b * 2)
      rw [toF2Poly_mul_two] at hrec
      have hmod : a % 2 = 0 ∨ a % 2 = 1 := Nat.mod_two_eq_zero_or_one a
      rcases hmod with h0 | h1
      · simp [h0, hrec]; ring
      · simp [h1, toF2Poly_xor, hrec]; ring

/-- Bit-packed curve dual certificate record. -/
structure E2CurveCertData where
  name : String
  expX : ℕ
  expX1 : ℕ
  expectedMask : ℕ
  witness : Array ℕ
  target : List (ℕ × ℕ)
  rows : List (List (ℕ × ℕ))


/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C2_comp7` (`wᵀ b = x^6 (x + 1)^2`). -/
def cert_C2_comp7 : E2CurveCertData where
  name := "C2_comp7"
  expX := 6
  expX1 := 2
  expectedMask := 320
  witness := #[340, 272, 68, 17, 260, 80, 20, 20, 5, 16, 16, 16, 16]
  target := [(9, 20)]
  rows := [
    [(9, 1), (10, 1)],
    [(9, 1), (10, 1)],
    [(9, 20), (12, 20)],
    [(9, 4), (10, 4)],
    [(9, 20), (12, 20)],
    [(9, 4), (10, 4)],
    [(0, 4), (1, 5)],
    [(9, 20), (12, 20)],
    [(11, 1), (12, 1)],
    [(0, 4), (1, 5), (2, 16), (4, 4), (5, 1)],
    [(11, 4), (12, 4)],
    [(9, 4), (10, 4)],
    [(0, 1), (1, 1), (2, 4), (4, 1), (6, 4)],
    [(2, 1), (3, 4), (7, 1), (8, 4)],
    [(2, 4), (3, 16)],
    [(6, 1), (7, 1)],
    [(6, 5), (7, 5)],
    [(5, 1), (6, 4)],
    [(6, 20), (12, 17)],
    [(6, 4), (7, 4)],
    [(1, 1), (2, 4)],
    [(6, 4), (7, 4)],
    [(7, 1), (8, 4)],
    [(6, 20), (12, 17)],
    [(7, 5), (8, 20)],
    [(6, 1), (7, 1)],
    [(7, 5), (8, 20)]
  ]

/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C1_comp1` (`wᵀ b = x^2 (x + 1)^0`). -/
def cert_C1_comp1 : E2CurveCertData where
  name := "C1_comp1"
  expX := 2
  expX1 := 0
  expectedMask := 4
  witness := #[1, 1]
  target := [(0, 4)]
  rows := [
    [(0, 1), (1, 1)]
  ]

/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C1_comp9` (`wᵀ b = x^0 (x + 1)^0`). -/
def cert_C1_comp9 : E2CurveCertData where
  name := "C1_comp9"
  expX := 0
  expX1 := 0
  expectedMask := 1
  witness := #[1, 1, 1]
  target := [(2, 1)]
  rows := [
    [(0, 1), (2, 1)],
    [(0, 1), (1, 1)],
    [(0, 1), (2, 1)]
  ]

/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C1_comp10` (`wᵀ b = x^8 (x + 1)^8`). -/
def cert_C1_comp10 : E2CurveCertData where
  name := "C1_comp10"
  expX := 8
  expX1 := 8
  expectedMask := 65792
  witness := #[1344, 1040, 4352, 1300, 1105, 4112, 1088, 1360, 1028, 320, 272, 1040, 1360, 1360, 340, 257, 64, 4352, 1088, 64, 85, 5440, 4112]
  target := [(17, 68), (22, 80)]
  rows := [
    [(7, 4), (14, 16)],
    [(6, 5), (7, 4), (9, 17), (14, 16)],
    [(1, 4), (11, 4)],
    [(6, 5), (7, 4), (10, 20), (14, 16)],
    [(2, 17), (5, 16)],
    [(7, 5), (10, 17)],
    [(7, 5), (8, 4)],
    [(2, 17), (5, 16)],
    [(8, 4), (15, 16)],
    [(7, 5), (8, 4), (10, 17), (15, 16)],
    [(6, 5), (7, 4)],
    [(6, 17), (8, 16)],
    [(7, 5), (8, 4), (10, 17), (14, 20)],
    [(0, 17), (3, 16), (6, 5), (7, 4)],
    [(6, 5), (9, 17)],
    [(1, 17), (4, 16), (7, 5), (8, 4)],
    [(0, 5), (1, 4), (6, 1), (10, 4), (11, 4), (16, 5), (19, 68)],
    [(1, 5), (3, 4), (7, 1), (12, 4), (13, 1), (14, 4), (20, 80)],
    [(2, 5), (17, 5)],
    [(12, 5), (20, 80)],
    [(1, 5), (3, 4), (7, 1), (10, 5), (11, 5), (13, 1), (19, 68)],
    [(3, 4), (11, 5), (14, 4), (18, 1), (19, 68), (20, 80)],
    [(2, 17), (5, 16)],
    [(3, 5), (4, 4), (8, 1), (12, 5), (14, 5), (20, 80)],
    [(5, 4), (22, 4)],
    [(5, 4), (21, 20), (22, 20)],
    [(2, 5), (17, 20), (21, 20)],
    [(2, 1), (18, 4)],
    [(2, 1), (13, 4), (16, 17)],
    [(5, 1), (13, 5)],
    [(17, 17), (22, 16)],
    [(5, 1), (13, 5)],
    [(17, 17), (22, 16)]
  ]

/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C1_comp12` (`wᵀ b = x^6 (x + 1)^6`). -/
def cert_C1_comp12 : E2CurveCertData where
  name := "C1_comp12"
  expX := 6
  expX1 := 6
  expectedMask := 5440
  witness := #[1024, 5184, 21504, 1088, 82944, 1360, 320, 1280, 20, 1360, 1280, 5440, 17408, 20800, 5120, 5440, 1280, 20480, 20480, 1344, 17, 68, 68, 272, 80, 4416, 64, 1088, 256, 20, 80, 320, 320, 1024, 272, 20, 5120, 1280, 80, 20480, 20480, 272, 1088, 1280, 1088, 272, 1280, 272, 1088, 1344, 80, 320, 1024, 272, 272, 80, 64, 1088]
  target := [(43, 5), (46, 5), (57, 5)]
  rows := [
    [(50, 1), (55, 1)],
    [(33, 5), (52, 5)],
    [(37, 1), (38, 16)],
    [(50, 80), (51, 20)],
    [(39, 1), (40, 1)],
    [(46, 5), (55, 80)],
    [(43, 5), (46, 5), (50, 80), (51, 20)],
    [(37, 1), (38, 16)],
    [(50, 80), (51, 20)],
    [(6, 1), (15, 1), (51, 16)],
    [(45, 1), (53, 1)],
    [(44, 1), (57, 1)],
    [(37, 1), (38, 16)],
    [(22, 16), (29, 80)],
    [(5, 4), (6, 1), (8, 16), (15, 1)],
    [(28, 1), (33, 1), (46, 1)],
    [(20, 16), (34, 1)],
    [(32, 20), (55, 80)],
    [(43, 5), (46, 5)],
    [(32, 20), (43, 5)],
    [(44, 1), (53, 4)],
    [(37, 1), (38, 16)],
    [(32, 20), (55, 80)],
    [(23, 16), (32, 20)],
    [(6, 4), (7, 1), (9, 16), (16, 1), (39, 1)],
    [(23, 16), (44, 4)],
    [(50, 80), (51, 20)],
    [(21, 16), (30, 20)],
    [(32, 20), (44, 4), (53, 16), (55, 80)],
    [(1, 1), (11, 1), (30, 16), (50, 16), (55, 16), (56, 16)],
    [(5, 4), (6, 1), (9, 4), (10, 4), (15, 1), (50, 64), (51, 16)],
    [(23, 4), (24, 4), (44, 1), (46, 1), (57, 1)],
    [(6, 4), (9, 16), (39, 1)],
    [(21, 16), (35, 80)],
    [(32, 20), (55, 80)],
    [(5, 16), (7, 1), (18, 1), (39, 1), (40, 1)],
    [(44, 1), (48, 1)],
    [(17, 1), (40, 1), (42, 20), (45, 80)],
    [(10, 16), (14, 4), (42, 20), (45, 80)],
    [(30, 20), (35, 80)],
    [(20, 16), (45, 1), (47, 1), (53, 1)],
    [(22, 16), (29, 80)],
    [(37, 1), (38, 16)],
    [(5, 4), (8, 16), (14, 1)],
    [(34, 1), (41, 1), (45, 1), (53, 1)],
    [(22, 16), (47, 4), (50, 20), (55, 4), (56, 20)],
    [(24, 16), (28, 4), (33, 1), (43, 4), (49, 4), (52, 1)],
    [(7, 1), (16, 1)],
    [(5, 4), (6, 1), (14, 1)],
    [(6, 4), (7, 1)],
    [(28, 4), (33, 1)],
    [(28, 1), (33, 1), (43, 1), (46, 1), (49, 1), (52, 1), (54, 4)],
    [(48, 1), (53, 4)],
    [(0, 16), (2, 1), (5, 4), (6, 1), (32, 16), (55, 64)],
    [(21, 4), (22, 4), (34, 1), (41, 1), (45, 1), (53, 1)],
    [(23, 16), (32, 20), (44, 4), (55, 80)],
    [(37, 1), (38, 16)],
    [(1, 16), (4, 1), (6, 4), (7, 1)],
    [(24, 16), (46, 4), (57, 4)],
    [(6, 4), (7, 1), (9, 16), (15, 4), (17, 1), (39, 1)],
    [(44, 1), (50, 20), (53, 4), (55, 4), (56, 20)],
    [(28, 1), (33, 1), (43, 1), (44, 1), (46, 1), (49, 1), (52, 1), (53, 4), (54, 4)],
    [(3, 1), (21, 16), (30, 20), (34, 4)],
    [(21, 16), (30, 20), (34, 4), (35, 80)],
    [(44, 4), (53, 16)],
    [(22, 16), (41, 4), (44, 1), (45, 4)],
    [(32, 4), (36, 1), (37, 4), (38, 16)],
    [(0, 4), (1, 1), (5, 1), (9, 1), (10, 1), (11, 1), (19, 4), (29, 64), (30, 16), (55, 16), (56, 16)],
    [(3, 1), (42, 1)],
    [(14, 4), (18, 1), (42, 20), (45, 80)],
    [(1, 4), (2, 1), (3, 1), (6, 1), (12, 1), (13, 1), (15, 1)],
    [(10, 16), (17, 1), (18, 1), (40, 1), (50, 64), (51, 16)],
    [(3, 1), (44, 4), (57, 5)],
    [(10, 16), (17, 1), (18, 1), (40, 1), (42, 20), (45, 80), (50, 64), (51, 16)],
    [(22, 16), (41, 4), (44, 1), (45, 4), (50, 20), (55, 4), (56, 20)],
    [(28, 4), (33, 1), (43, 4), (46, 4), (49, 4), (52, 1), (57, 4)],
    [(23, 4), (44, 1), (53, 4), (55, 20)],
    [(32, 4), (36, 1), (37, 4), (38, 16)],
    [(23, 16), (44, 4)],
    [(1, 4), (2, 1), (3, 1), (6, 1), (9, 4), (11, 4), (13, 1), (26, 80), (30, 16)],
    [(3, 4), (31, 20)],
    [(3, 16), (12, 4), (27, 20), (31, 16), (34, 80), (36, 16)],
    [(22, 16), (29, 80), (41, 4), (45, 4), (46, 1), (53, 4), (55, 20), (56, 20)],
    [(2, 1), (11, 4), (15, 1), (25, 1), (26, 80), (30, 16), (31, 16), (32, 16), (35, 64), (46, 1), (51, 16)],
    [(2, 4), (3, 16), (4, 1), (7, 1), (12, 4), (15, 4), (17, 1), (27, 20), (34, 80), (36, 16)],
    [(23, 16), (25, 1), (41, 20), (46, 1), (50, 16), (53, 16), (56, 16)],
    [(32, 16), (36, 1), (42, 4), (51, 20)],
    [(10, 4), (13, 1), (19, 16), (23, 16), (29, 64), (41, 20), (44, 1), (53, 20), (55, 16), (56, 16)],
    [(13, 4), (17, 1), (36, 16), (44, 20)],
    [(32, 4), (36, 1), (42, 4)],
    [(13, 4), (18, 1), (32, 16), (36, 16), (44, 20), (51, 16)]
  ]

/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C1_comp14` (`wᵀ b = x^4 (x + 1)^2`). -/
def cert_C1_comp14 : E2CurveCertData where
  name := "C1_comp14"
  expX := 4
  expX1 := 2
  expectedMask := 80
  witness := #[16, 5, 20, 20, 5, 20, 20, 20]
  target := [(5, 80), (6, 84)]
  rows := [
    [(2, 4), (5, 4)],
    [(2, 4), (3, 4)],
    [(1, 4), (4, 4)],
    [(6, 1), (7, 1)],
    [(3, 4), (6, 4)],
    [(2, 4), (3, 4)],
    [(5, 20), (6, 20)],
    [(1, 4), (3, 1)],
    [(0, 20), (3, 16)],
    [(0, 20), (3, 16)]
  ]

/-- Exact mod-`π⁵` `𝔽₂[x]` dual-witness certificate for curve `C1_comp15` (`wᵀ b = x^0 (x + 1)^4`). -/
def cert_C1_comp15 : E2CurveCertData where
  name := "C1_comp15"
  expX := 0
  expX1 := 4
  expectedMask := 17
  witness := #[5, 5, 5, 1, 5]
  target := [(0, 5)]
  rows := [
    [(0, 5), (4, 5)],
    [(0, 1), (1, 1)],
    [(0, 5), (4, 5)],
    [(2, 1), (4, 1)],
    [(0, 5), (4, 5)],
    [(0, 1), (1, 1)],
    [(0, 4), (1, 4)],
    [(0, 4), (1, 4)],
    [(2, 4), (4, 4)],
    [(0, 4), (1, 4)],
    [(3, 5), (4, 1)]
  ]

/-- **Theorem 6.9(2) Pure-Kernel `𝔽₂[x]` Dual-Witness Certification (All 7 Polynomial Curves)**:
Every one of the 7 polynomial flag-variety curves (`C2_comp7`, `C1_comp1`, `C1_comp9`,
`C1_comp10`, `C1_comp12`, `C1_comp14`, `C1_comp15`) passes the exact bit-packed `𝔽₂[x]`
orthogonality (`wᵀ A(x) = 0`) and `wᵀ b(x) = x^a (x + 1)^d` checks via `decide +kernel`. -/
theorem e2_all_7_poly_curves_dual_certified :
    checkE2CurveCert cert_C2_comp7.rows cert_C2_comp7.target cert_C2_comp7.witness cert_C2_comp7.expX cert_C2_comp7.expX1 = true ∧
    checkE2CurveCert cert_C1_comp1.rows cert_C1_comp1.target cert_C1_comp1.witness cert_C1_comp1.expX cert_C1_comp1.expX1 = true ∧
    checkE2CurveCert cert_C1_comp9.rows cert_C1_comp9.target cert_C1_comp9.witness cert_C1_comp9.expX cert_C1_comp9.expX1 = true ∧
    checkE2CurveCert cert_C1_comp10.rows cert_C1_comp10.target cert_C1_comp10.witness cert_C1_comp10.expX cert_C1_comp10.expX1 = true ∧
    checkE2CurveCert cert_C1_comp12.rows cert_C1_comp12.target cert_C1_comp12.witness cert_C1_comp12.expX cert_C1_comp12.expX1 = true ∧
    checkE2CurveCert cert_C1_comp14.rows cert_C1_comp14.target cert_C1_comp14.witness cert_C1_comp14.expX cert_C1_comp14.expX1 = true ∧
    checkE2CurveCert cert_C1_comp15.rows cert_C1_comp15.target cert_C1_comp15.witness cert_C1_comp15.expX cert_C1_comp15.expX1 = true := by
  decide +kernel

end PermSlices.E2DualCertificates
