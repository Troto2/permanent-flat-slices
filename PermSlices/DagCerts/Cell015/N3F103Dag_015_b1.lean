import PermSlices.N3F103DagCore
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_init
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s0_0
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_0
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_1
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_10
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_11
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_2
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_3
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_4
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_5
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_6
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_7
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_8
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s1_9
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1_s2_0

namespace PermSlices.DagCerts.Cell015.N3F103Dag_015_b1
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

abbrev cell_015_b1_fs : List Poly103 := N3F103Dag_015_b1_init.cell_015_b1_fs

theorem cell_015_b1_unsat {K : Type*} [CommRing K] [Nontrivial K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_015_b1_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  rintro ⟨x, hx⟩
  have hf0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f0) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f0 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f1) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f1 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f2) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f2 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f3) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f3 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f4) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f4 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f5) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f5 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f6) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f6 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f7) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f7 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f8) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f8 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f9) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f9 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f10) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f10 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f11) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f11 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f12) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f12 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f13) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f13 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f14) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f14 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f15) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f15 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f16) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f16 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f17) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f17 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf18 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f18) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f18 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf19 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f19) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f19 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hf20 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_init.cell_015_b1_f20) = 0 := hx N3F103Dag_015_b1_init.cell_015_b1_f20 (by simp [cell_015_b1_fs, N3F103Dag_015_b1_init.cell_015_b1_fs])
  have hs0_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t0) = 0 := hf0
  have hs0_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t1) = 0 := hf18
  have hs0_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t2) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c2_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c2_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t2 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c2_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c2_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf1
  have hs0_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t3) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c3_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c3_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t3 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c3_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c3_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf2
  have hs0_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t4) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c4_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c4_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t4 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c4_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c4_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hf0
    · exact hf3
  have hs0_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t5) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c5_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c5_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t5 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c5_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c5_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf4
  have hs0_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t6) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c6_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c6_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t6 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c6_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c6_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hf0
    · exact hf5
  have hs0_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t7) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c7_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c7_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t7 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c7_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c7_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf17
  have hs0_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t8) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c8_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c8_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t8 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c8_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c8_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hf0
    · exact hf3
    · exact hf19
  have hs0_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t9) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c9_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c9_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t9 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c9_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c9_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf7
  have hs0_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t10) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c10_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c10_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t10 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c10_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c10_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf8
  have hs0_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t11) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c11_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c11_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t11 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c11_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c11_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf9
  have hs0_12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t12) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c12_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c12_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t12 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c12_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c12_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hf10
  have hs0_13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t13) = 0 := hf11
  have hs0_14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t14) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c14_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c14_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t14 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c14_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c14_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf16
    · exact hf18
  have hs0_15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t15) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c15_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c15_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t15 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c15_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c15_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hf14
    · exact hf18
  have hs0_16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t16) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c16_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c16_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t16 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c16_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c16_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf3
    · exact hf19
  have hs0_17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t17) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c17_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c17_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t17 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c17_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c17_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
  have hs0_18 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t18) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c18_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c18_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t18 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c18_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c18_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf3
    · exact hf11
    · exact hf19
    · exact hf20
  have hs0_19 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t19) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c19_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c19_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t19 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c19_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c19_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf3
    · exact hf7
    · exact hf9
    · exact hf19
  have hs0_20 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t20) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c20_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c20_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t20 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c20_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c20_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf3
    · exact hf7
    · exact hf9
    · exact hf19
  have hs0_21 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t21) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c21_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c21_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t21 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c21_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c21_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
  have hs0_22 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t22) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c22_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c22_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t22 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c22_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c22_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf4
    · exact hf5
    · exact hf10
    · exact hf11
    · exact hf14
    · exact hf18
  have hs0_23 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t23) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c23_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c23_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t23 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c23_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c23_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf3
    · exact hf5
    · exact hf9
    · exact hf11
    · exact hf18
  have hs0_24 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t24) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c24_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c24_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t24 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c24_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c24_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf18
    · exact hf19
  have hs0_25 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t25) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c25_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c25_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t25 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c25_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c25_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf9
    · exact hf17
    · exact hf18
  have hs0_26 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t26) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c26_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c26_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t26 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c26_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c26_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf4
    · exact hf5
    · exact hf10
    · exact hf11
    · exact hf14
    · exact hf16
    · exact hf17
    · exact hf18
  have hs0_27 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t27) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c27_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c27_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t27 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c27_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c27_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf3
    · exact hf7
    · exact hf9
    · exact hf19
  have hs0_28 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t28) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c28_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c28_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t28 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c28_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c28_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf3
    · exact hf7
    · exact hf9
    · exact hf19
  have hs0_29 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t29) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c29_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c29_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t29 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c29_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c29_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
  have hs0_30 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t30) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c30_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c30_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t30 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c30_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c30_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
  have hs0_31 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t31) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c31_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c31_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t31 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c31_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c31_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
  have hs0_32 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t32) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c32_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c32_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t32 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c32_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c32_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf4
    · exact hf5
    · exact hf10
    · exact hf11
    · exact hf14
    · exact hf16
    · exact hf18
    · exact hf19
  have hs0_33 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t33) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c33_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c33_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t33 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c33_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c33_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_34 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t34) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c34_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c34_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t34 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c34_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c34_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_35 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t35) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c35_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c35_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t35 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c35_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c35_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_36 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t36) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c36_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c36_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t36 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c36_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c36_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_37 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t37) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c37_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c37_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t37 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c37_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c37_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf5
    · exact hf8
    · exact hf9
    · exact hf11
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_38 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t38) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c38_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c38_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t38 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c38_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c38_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf4
    · exact hf5
    · exact hf10
    · exact hf11
    · exact hf14
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_39 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t39) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c39_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c39_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t39 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c39_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c39_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf4
    · exact hf5
    · exact hf10
    · exact hf11
    · exact hf14
    · exact hf16
    · exact hf17
    · exact hf18
    · exact hf19
    · exact hf20
  have hs0_40 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t40) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c40_fs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c40_gs N3F103Dag_015_b1_s0_0.cell_015_b1_s0_t40 N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c40_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s0_0.cell_015_b1_s0_c40_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hf0
    · exact hf2
    · exact hf3
    · exact hf4
    · exact hf5
    · exact hf10
    · exact hf11
    · exact hf14
    · exact hf16
    · exact hf18
    · exact hf19
    · exact hf20
  have hs1_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t0) = 0 := hs0_0
  have hs1_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t1) = 0 := hs0_1
  have hs1_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t2) = 0 := hs0_2
  have hs1_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t3) = 0 := hs0_3
  have hs1_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t4) = 0 := hs0_4
  have hs1_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t5) = 0 := hs0_5
  have hs1_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t6) = 0 := hs0_6
  have hs1_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t7) = 0 := hs0_7
  have hs1_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t8) = 0 := hs0_8
  have hs1_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t9) = 0 := hs0_14
  have hs1_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t10) = 0 := hs0_15
  have hs1_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t11) = 0 := hs0_16
  have hs1_12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t12) = 0 := hs0_17
  have hs1_13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t13) = 0 := hs0_9
  have hs1_14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t14) = 0 := hs0_10
  have hs1_15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t15) = 0 := hs0_11
  have hs1_16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t16) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c16_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c16_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t16 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c16_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c16_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hs0_1
    · exact hs0_12
  have hs1_17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t17) = 0 := hs0_13
  have hs1_18 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t18) = 0 := hs0_18
  have hs1_19 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t19) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c19_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c19_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t19 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c19_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c19_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_8
    · exact hs0_16
    · exact hs0_19
  have hs1_20 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t20) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c20_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c20_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t20 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c20_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c20_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_8
    · exact hs0_16
    · exact hs0_19
    · exact hs0_20
  have hs1_21 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t21) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c21_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c21_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t21 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c21_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c21_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_7
    · exact hs0_8
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
  have hs1_22 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t22) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c22_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c22_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t22 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c22_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c22_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_22
  have hs1_23 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t23) = 0 := hs0_23
  have hs1_24 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t24) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c24_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c24_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t24 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c24_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c24_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_24
  have hs1_25 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t25) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c25_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c25_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t25 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c25_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c25_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_8
    · exact hs0_14
    · exact hs0_17
    · exact hs0_25
  have hs1_26 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t26) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c26_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c26_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t26 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c26_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c26_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_7
    · exact hs0_8
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_26
  have hs1_27 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t27) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c27_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c27_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t27 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c27_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c27_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_8
    · exact hs0_11
    · exact hs0_16
    · exact hs0_19
    · exact hs0_20
    · exact hs0_27
  have hs1_28 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t28) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c28_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c28_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t28 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c28_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c28_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_8
    · exact hs0_9
    · exact hs0_11
    · exact hs0_16
    · exact hs0_19
    · exact hs0_20
    · exact hs0_27
    · exact hs0_28
  have hs1_29 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t29) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c29_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c29_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t29 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c29_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c29_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_24
    · exact hs0_29
  have hs1_30 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t30) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c30_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c30_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t30 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c30_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c30_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_24
    · exact hs0_29
    · exact hs0_30
  have hs1_31 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t31) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c31_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c31_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t31 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c31_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c31_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_24
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
  have hs1_32 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t32) = 0 := hs0_32
  have hs1_33 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t33) = 0 := hs0_33
  have hs1_34 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t34) = 0 := hs0_34
  have hs1_35 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t35) = 0 := hs0_35
  have hs1_36 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t36) = 0 := hs0_36
  have hs1_37 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t37) = 0 := hs0_37
  have hs1_38 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t38) = 0 := hs0_38
  have hs1_39 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t39) = 0 := hs0_39
  have hs1_40 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t40) = 0 := hs0_40
  have hs1_41 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t41) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c41_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c41_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t41 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c41_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c41_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_22
    · exact hs0_26
    · exact hs0_32
    · exact hs0_38
    · exact hs0_40
  have hs1_42 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t42) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c42_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c42_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t42 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c42_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c42_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hs0_1
    · exact hs0_5
    · exact hs0_12
    · exact hs0_15
  have hs1_43 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t43) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c43_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c43_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t43 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c43_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c43_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hs0_1
    · exact hs0_5
    · exact hs0_12
    · exact hs0_15
  have hs1_44 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t44) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c44_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c44_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t44 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c44_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c44_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_18
    · exact hs0_22
    · exact hs0_26
    · exact hs0_32
    · exact hs0_38
    · exact hs0_40
  have hs1_45 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t45) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c45_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c45_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t45 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c45_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c45_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_5
    · exact hs0_6
    · exact hs0_15
    · exact hs0_32
  have hs1_46 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t46) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c46_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c46_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t46 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c46_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c46_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_12
    · exact hs0_15
    · exact hs0_18
  have hs1_47 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t47) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c47_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c47_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t47 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c47_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c47_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_2
    · exact hs0_4
    · exact hs0_8
    · exact hs0_9
    · exact hs0_19
  have hs1_48 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t48) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c48_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c48_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t48 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c48_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c48_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_24
    · exact hs0_29
    · exact hs0_30
    · exact hs0_35
  have hs1_49 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t49) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c49_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c49_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t49 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c49_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c49_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_13
    · exact hs0_18
    · exact hs0_21
  have hs1_50 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t50) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c50_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c50_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t50 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c50_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c50_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
  have hs1_51 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t51) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c51_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c51_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t51 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c51_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c51_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_21
    · exact hs0_22
  have hs1_52 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t52) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c52_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c52_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t52 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c52_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c52_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_22
    · exact hs0_26
    · exact hs0_32
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_53 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t53) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c53_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c53_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t53 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c53_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c53_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_21
    · exact hs0_22
    · exact hs0_24
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_34
    · exact hs0_35
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_54 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t54) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c54_fs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c54_gs N3F103Dag_015_b1_s1_0.cell_015_b1_s1_t54 N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c54_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_0.cell_015_b1_s1_c54_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_15
    · exact hs0_18
    · exact hs0_21
    · exact hs0_22
  have hs1_55 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t55) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c55_fs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c55_gs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t55 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c55_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c55_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_35
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_56 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t56) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c56_fs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c56_gs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t56 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c56_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c56_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_11
    · exact hs0_13
    · exact hs0_14
    · exact hs0_17
    · exact hs0_18
    · exact hs0_21
    · exact hs0_23
    · exact hs0_24
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_33
    · exact hs0_37
  have hs1_57 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t57) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c57_fs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c57_gs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t57 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c57_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c57_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_26
    · exact hs0_32
    · exact hs0_38
    · exact hs0_39
  have hs1_58 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t58) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c58_fs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c58_gs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t58 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c58_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c58_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_21
    · exact hs0_22
    · exact hs0_24
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_35
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_59 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t59) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c59_fs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c59_gs N3F103Dag_015_b1_s1_1.cell_015_b1_s1_t59 N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c59_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_1.cell_015_b1_s1_c59_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_35
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_60 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_2.cell_015_b1_s1_t60) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c60_fs N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c60_gs N3F103Dag_015_b1_s1_2.cell_015_b1_s1_t60 N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c60_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c60_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_61 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_2.cell_015_b1_s1_t61) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c61_fs N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c61_gs N3F103Dag_015_b1_s1_2.cell_015_b1_s1_t61 N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c61_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c61_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_62 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_2.cell_015_b1_s1_t62) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c62_fs N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c62_gs N3F103Dag_015_b1_s1_2.cell_015_b1_s1_t62 N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c62_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_2.cell_015_b1_s1_c62_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_63 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t63) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c63_fs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c63_gs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t63 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c63_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c63_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_64 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t64) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c64_fs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c64_gs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t64 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c64_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c64_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_65 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t65) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c65_fs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c65_gs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t65 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c65_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c65_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_15
    · exact hs0_18
    · exact hs0_21
    · exact hs0_22
    · exact hs0_30
    · exact hs0_31
  have hs1_66 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t66) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c66_fs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c66_gs N3F103Dag_015_b1_s1_3.cell_015_b1_s1_t66 N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c66_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_3.cell_015_b1_s1_c66_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_67 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_4.cell_015_b1_s1_t67) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c67_fs N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c67_gs N3F103Dag_015_b1_s1_4.cell_015_b1_s1_t67 N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c67_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c67_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_68 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_4.cell_015_b1_s1_t68) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c68_fs N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c68_gs N3F103Dag_015_b1_s1_4.cell_015_b1_s1_t68 N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c68_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_4.cell_015_b1_s1_c68_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_69 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t69) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c69_fs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c69_gs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t69 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c69_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c69_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_70 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t70) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c70_fs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c70_gs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t70 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c70_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c70_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_23
    · exact hs0_27
    · exact hs0_28
    · exact hs0_30
    · exact hs0_31
    · exact hs0_33
  have hs1_71 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t71) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c71_fs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c71_gs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t71 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c71_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c71_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_34
    · exact hs0_35
  have hs1_72 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t72) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c72_fs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c72_gs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t72 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c72_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c72_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_23
    · exact hs0_27
    · exact hs0_30
    · exact hs0_31
    · exact hs0_34
    · exact hs0_36
  have hs1_73 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t73) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c73_fs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c73_gs N3F103Dag_015_b1_s1_5.cell_015_b1_s1_t73 N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c73_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_5.cell_015_b1_s1_c73_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_13
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_34
    · exact hs0_35
  have hs1_74 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_6.cell_015_b1_s1_t74) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c74_fs N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c74_gs N3F103Dag_015_b1_s1_6.cell_015_b1_s1_t74 N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c74_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c74_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_75 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_6.cell_015_b1_s1_t75) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c75_fs N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c75_gs N3F103Dag_015_b1_s1_6.cell_015_b1_s1_t75 N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c75_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c75_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_76 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_6.cell_015_b1_s1_t76) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c76_fs N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c76_gs N3F103Dag_015_b1_s1_6.cell_015_b1_s1_t76 N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c76_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_6.cell_015_b1_s1_c76_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_26
    · exact hs0_27
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_34
    · exact hs0_36
    · exact hs0_38
  have hs1_77 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_7.cell_015_b1_s1_t77) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c77_fs N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c77_gs N3F103Dag_015_b1_s1_7.cell_015_b1_s1_t77 N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c77_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c77_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_78 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_7.cell_015_b1_s1_t78) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c78_fs N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c78_gs N3F103Dag_015_b1_s1_7.cell_015_b1_s1_t78 N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c78_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c78_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_21
    · exact hs0_22
    · exact hs0_26
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_34
    · exact hs0_36
    · exact hs0_38
  have hs1_79 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_7.cell_015_b1_s1_t79) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c79_fs N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c79_gs N3F103Dag_015_b1_s1_7.cell_015_b1_s1_t79 N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c79_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_7.cell_015_b1_s1_c79_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
  have hs1_80 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_8.cell_015_b1_s1_t80) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c80_fs N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c80_gs N3F103Dag_015_b1_s1_8.cell_015_b1_s1_t80 N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c80_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c80_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_81 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_8.cell_015_b1_s1_t81) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c81_fs N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c81_gs N3F103Dag_015_b1_s1_8.cell_015_b1_s1_t81 N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c81_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c81_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_82 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_8.cell_015_b1_s1_t82) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c82_fs N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c82_gs N3F103Dag_015_b1_s1_8.cell_015_b1_s1_t82 N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c82_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_8.cell_015_b1_s1_c82_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_35
    · exact hs0_36
  have hs1_83 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_9.cell_015_b1_s1_t83) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c83_fs N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c83_gs N3F103Dag_015_b1_s1_9.cell_015_b1_s1_t83 N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c83_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c83_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_84 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_9.cell_015_b1_s1_t84) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c84_fs N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c84_gs N3F103Dag_015_b1_s1_9.cell_015_b1_s1_t84 N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c84_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c84_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_21
    · exact hs0_22
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_36
  have hs1_85 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_9.cell_015_b1_s1_t85) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c85_fs N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c85_gs N3F103Dag_015_b1_s1_9.cell_015_b1_s1_t85 N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c85_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_9.cell_015_b1_s1_c85_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_86 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_10.cell_015_b1_s1_t86) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c86_fs N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c86_gs N3F103Dag_015_b1_s1_10.cell_015_b1_s1_t86 N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c86_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c86_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_87 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_10.cell_015_b1_s1_t87) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c87_fs N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c87_gs N3F103Dag_015_b1_s1_10.cell_015_b1_s1_t87 N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c87_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c87_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_25
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_29
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
    · exact hs0_37
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_88 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_10.cell_015_b1_s1_t88) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c88_fs N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c88_gs N3F103Dag_015_b1_s1_10.cell_015_b1_s1_t88 N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c88_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_10.cell_015_b1_s1_c88_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_36
    · exact hs0_38
  have hs1_89 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_11.cell_015_b1_s1_t89) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c89_fs N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c89_gs N3F103Dag_015_b1_s1_11.cell_015_b1_s1_t89 N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c89_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c89_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
    · exact hs0_38
    · exact hs0_39
  have hs1_90 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_11.cell_015_b1_s1_t90) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c90_fs N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c90_gs N3F103Dag_015_b1_s1_11.cell_015_b1_s1_t90 N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c90_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c90_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_9
    · exact hs0_10
    · exact hs0_11
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_16
    · exact hs0_17
    · exact hs0_18
    · exact hs0_19
    · exact hs0_20
    · exact hs0_21
    · exact hs0_22
    · exact hs0_23
    · exact hs0_24
    · exact hs0_26
    · exact hs0_27
    · exact hs0_28
    · exact hs0_30
    · exact hs0_31
    · exact hs0_32
    · exact hs0_33
    · exact hs0_34
    · exact hs0_35
    · exact hs0_36
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs1_91 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s1_11.cell_015_b1_s1_t91) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c91_fs N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c91_gs N3F103Dag_015_b1_s1_11.cell_015_b1_s1_t91 N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c91_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s1_11.cell_015_b1_s1_c91_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_12
    · exact hs0_13
    · exact hs0_14
    · exact hs0_15
    · exact hs0_17
    · exact hs0_18
    · exact hs0_22
    · exact hs0_26
    · exact hs0_38
    · exact hs0_39
    · exact hs0_40
  have hs2_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_015_b1_s2_0.cell_015_b1_s2_t0) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_015_b1_s2_0.cell_015_b1_s2_c0_fs N3F103Dag_015_b1_s2_0.cell_015_b1_s2_c0_gs N3F103Dag_015_b1_s2_0.cell_015_b1_s2_t0 N3F103Dag_015_b1_s2_0.cell_015_b1_s2_c0_ok ?_
    intro f hf; simp only [N3F103Dag_015_b1_s2_0.cell_015_b1_s2_c0_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_0
    · exact hs1_1
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_6
    · exact hs1_7
    · exact hs1_8
    · exact hs1_9
    · exact hs1_10
    · exact hs1_11
    · exact hs1_12
    · exact hs1_13
    · exact hs1_14
    · exact hs1_15
    · exact hs1_16
    · exact hs1_17
    · exact hs1_18
    · exact hs1_19
    · exact hs1_20
    · exact hs1_21
    · exact hs1_22
    · exact hs1_23
    · exact hs1_24
    · exact hs1_25
    · exact hs1_26
    · exact hs1_27
    · exact hs1_28
    · exact hs1_29
    · exact hs1_30
    · exact hs1_31
    · exact hs1_32
    · exact hs1_33
    · exact hs1_34
    · exact hs1_35
    · exact hs1_36
    · exact hs1_37
    · exact hs1_38
    · exact hs1_39
    · exact hs1_40
    · exact hs1_41
    · exact hs1_42
    · exact hs1_43
    · exact hs1_44
    · exact hs1_45
    · exact hs1_46
    · exact hs1_47
    · exact hs1_48
    · exact hs1_49
    · exact hs1_50
    · exact hs1_51
    · exact hs1_52
    · exact hs1_53
    · exact hs1_54
    · exact hs1_55
    · exact hs1_56
    · exact hs1_57
    · exact hs1_58
    · exact hs1_59
    · exact hs1_60
    · exact hs1_61
    · exact hs1_62
    · exact hs1_63
    · exact hs1_64
    · exact hs1_65
    · exact hs1_66
    · exact hs1_67
    · exact hs1_68
    · exact hs1_69
    · exact hs1_70
    · exact hs1_71
    · exact hs1_72
    · exact hs1_73
    · exact hs1_74
    · exact hs1_75
    · exact hs1_76
    · exact hs1_77
    · exact hs1_78
    · exact hs1_79
    · exact hs1_80
    · exact hs1_81
    · exact hs1_82
    · exact hs1_83
    · exact hs1_84
    · exact hs1_85
    · exact hs1_86
    · exact hs1_87
    · exact hs1_88
    · exact hs1_89
    · exact hs1_90
    · exact hs1_91
  exact unsat_of_one_eval_zero φ x hs2_0

end PermSlices.DagCerts.Cell015.N3F103Dag_015_b1
