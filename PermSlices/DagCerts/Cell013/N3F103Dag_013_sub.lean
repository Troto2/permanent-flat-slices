import PermSlices.N3F103DagCore
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_init
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s0_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s1_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s2_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_10
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_11
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_12
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_13
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_14
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_15
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_2
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_3
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_4
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_5
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_6
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_7
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_8
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_9
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s5_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_8_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_8_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_8
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

abbrev cell_013_sub_fs : List Poly103 := N3F103Dag_013_sub_init.cell_013_sub_fs

theorem cell_013_sub_unsat {K : Type*} [CommRing K] [Nontrivial K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_013_sub_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  rintro ⟨x, hx⟩
  have hf0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f0) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f0 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f1) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f1 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f2) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f2 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f3) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f3 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f4) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f4 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f5) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f5 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f6) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f6 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f7) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f7 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f8) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f8 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f9) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f9 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f10) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f10 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f11) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f11 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f12) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f12 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f13) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f13 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f14) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f14 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f15) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f15 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f16) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f16 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hf17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_init.cell_013_sub_f17) = 0 := hx N3F103Dag_013_sub_init.cell_013_sub_f17 (by simp [cell_013_sub_fs, N3F103Dag_013_sub_init.cell_013_sub_fs])
  have hs0_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t0) = 0 := hf0
  have hs0_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t1) = 0 := hf3
  have hs0_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t2) = 0 := hf4
  have hs0_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t3) = 0 := hf5
  have hs0_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t4) = 0 := hf6
  have hs0_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t5) = 0 := hf7
  have hs0_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t6) = 0 := hf8
  have hs0_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t7) = 0 := hf9
  have hs0_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t8) = 0 := hf10
  have hs0_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t9) = 0 := hf11
  have hs0_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t10) = 0 := hf12
  have hs0_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t11) = 0 := hf13
  have hs0_12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t12) = 0 := hf14
  have hs0_13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t13) = 0 := hf15
  have hs0_14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t14) = 0 := hf16
  have hs0_15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t15) = 0 := hf17
  have hs0_16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t16) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c16_fs N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c16_gs N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t16 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c16_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c16_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hf1
    · exact hf14
  have hs0_17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t17) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c17_fs N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c17_gs N3F103Dag_013_sub_s0_0.cell_013_sub_s0_t17 N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c17_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s0_0.cell_013_sub_s0_c17_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hf2
    · exact hf16
  have hs1_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t0) = 0 := hs0_0
  have hs1_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t1) = 0 := hs0_2
  have hs1_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t2) = 0 := hs0_5
  have hs1_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t3) = 0 := hs0_10
  have hs1_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t4) = 0 := hs0_11
  have hs1_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t5) = 0 := hs0_12
  have hs1_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t6) = 0 := hs0_13
  have hs1_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t7) = 0 := hs0_14
  have hs1_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t8) = 0 := hs0_15
  have hs1_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t9) = 0 := hs0_16
  have hs1_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t10) = 0 := hs0_17
  have hs1_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t11) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c11_fs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c11_gs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t11 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c11_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c11_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_9
    · exact hs0_10
    · exact hs0_14
    · exact hs0_17
  have hs1_12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t12) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c12_fs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c12_gs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t12 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c12_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c12_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_2
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_8
    · exact hs0_9
    · exact hs0_11
    · exact hs0_12
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
  have hs1_13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t13) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c13_fs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c13_gs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t13 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c13_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c13_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_6
    · exact hs0_7
    · exact hs0_9
    · exact hs0_10
    · exact hs0_14
    · exact hs0_17
  have hs1_14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t14) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c14_fs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c14_gs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t14 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c14_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c14_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_2
    · exact hs0_4
    · exact hs0_5
    · exact hs0_6
    · exact hs0_7
    · exact hs0_8
    · exact hs0_10
    · exact hs0_12
    · exact hs0_14
    · exact hs0_16
    · exact hs0_17
  have hs1_15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t15) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c15_fs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c15_gs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t15 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c15_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c15_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_7
    · exact hs0_9
    · exact hs0_11
    · exact hs0_12
    · exact hs0_16
  have hs1_16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t16) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c16_fs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c16_gs N3F103Dag_013_sub_s1_0.cell_013_sub_s1_t16 N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c16_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s1_0.cell_013_sub_s1_c16_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs0_0
    · exact hs0_1
    · exact hs0_3
    · exact hs0_4
    · exact hs0_5
    · exact hs0_7
    · exact hs0_9
    · exact hs0_11
    · exact hs0_12
    · exact hs0_16
  have hs2_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t0) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c0_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c0_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t0 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c0_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c0_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs1_0
  have hs2_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t1) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c1_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c1_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t1 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c1_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c1_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs1_5
  have hs2_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t2) = 0 := hs1_9
  have hs2_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t3) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c3_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c3_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t3 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c3_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c3_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs1_7
  have hs2_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t4) = 0 := hs1_10
  have hs2_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t5) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c5_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c5_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t5 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c5_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c5_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hs1_3
    · exact hs1_11
  have hs2_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t6) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c6_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c6_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t6 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c6_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c6_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hs1_3
    · exact hs1_11
  have hs2_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t7) = 0 := hs1_12
  have hs2_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t8) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c8_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c8_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t8 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c8_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c8_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_3
    · exact hs1_11
    · exact hs1_13
  have hs2_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t9) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c9_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c9_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t9 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c9_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c9_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_3
    · exact hs1_11
    · exact hs1_13
  have hs2_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t10) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c10_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c10_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t10 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c10_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c10_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_3
    · exact hs1_11
    · exact hs1_13
  have hs2_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t11) = 0 := hs1_14
  have hs2_12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t12) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c12_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c12_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t12 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c12_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c12_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_1
    · exact hs1_12
    · exact hs1_14
  have hs2_13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t13) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c13_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c13_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t13 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c13_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c13_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hs1_4
    · exact hs1_15
  have hs2_14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t14) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c14_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c14_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t14 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c14_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c14_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_4
    · exact hs1_15
    · exact hs1_16
  have hs2_15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t15) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c15_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c15_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t15 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c15_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c15_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hs1_4
    · exact hs1_15
  have hs2_16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t16) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c16_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c16_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t16 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c16_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c16_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_4
    · exact hs1_15
    · exact hs1_16
  have hs2_17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t17) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c17_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c17_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t17 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c17_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c17_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hs1_4
    · exact hs1_15
    · exact hs1_16
  have hs2_18 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t18) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c18_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c18_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t18 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c18_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c18_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_9
    · exact hs1_12
    · exact hs1_14
  have hs2_19 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t19) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c19_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c19_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t19 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c19_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c19_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_1
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_7
    · exact hs1_9
    · exact hs1_10
    · exact hs1_11
    · exact hs1_12
    · exact hs1_14
  have hs2_20 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t20) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c20_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c20_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t20 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c20_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c20_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_9
    · exact hs1_12
    · exact hs1_14
  have hs2_21 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t21) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c21_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c21_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t21 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c21_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c21_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_1
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_9
    · exact hs1_11
    · exact hs1_12
    · exact hs1_14
  have hs2_22 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t22) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c22_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c22_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t22 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c22_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c22_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_2
    · exact hs1_4
    · exact hs1_5
    · exact hs1_9
    · exact hs1_12
    · exact hs1_14
  have hs2_23 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t23) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c23_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c23_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t23 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c23_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c23_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_0
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_6
    · exact hs1_7
    · exact hs1_9
    · exact hs1_10
    · exact hs1_12
    · exact hs1_14
  have hs2_24 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t24) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c24_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c24_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t24 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c24_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c24_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hs1_8
    · exact hs1_12
  have hs2_25 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t25) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c25_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c25_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t25 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c25_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c25_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_1
    · exact hs1_2
    · exact hs1_3
    · exact hs1_5
    · exact hs1_9
    · exact hs1_11
    · exact hs1_12
    · exact hs1_13
    · exact hs1_14
  have hs2_26 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t26) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c26_fs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c26_gs N3F103Dag_013_sub_s2_0.cell_013_sub_s2_t26 N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c26_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s2_0.cell_013_sub_s2_c26_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs1_2
    · exact hs1_3
    · exact hs1_4
    · exact hs1_5
    · exact hs1_7
    · exact hs1_9
    · exact hs1_12
    · exact hs1_14
    · exact hs1_15
    · exact hs1_16
  have hs3_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t0) = 0 := hs2_0
  have hs3_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t1) = 0 := hs2_1
  have hs3_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t2) = 0 := hs2_2
  have hs3_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t3) = 0 := hs2_3
  have hs3_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t4) = 0 := hs2_4
  have hs3_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t5) = 0 := hs2_5
  have hs3_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t6) = 0 := hs2_6
  have hs3_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t7) = 0 := hs2_7
  have hs3_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t8) = 0 := hs2_8
  have hs3_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t9) = 0 := hs2_9
  have hs3_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t10) = 0 := hs2_10
  have hs3_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t11) = 0 := hs2_11
  have hs3_12 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t12) = 0 := hs2_12
  have hs3_13 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t13) = 0 := hs2_13
  have hs3_14 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t14) = 0 := hs2_14
  have hs3_15 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t15) = 0 := hs2_15
  have hs3_16 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t16) = 0 := hs2_16
  have hs3_17 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t17) = 0 := hs2_17
  have hs3_18 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t18) = 0 := hs2_18
  have hs3_19 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t19) = 0 := hs2_19
  have hs3_20 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t20) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c20_fs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c20_gs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t20 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c20_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c20_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
  have hs3_21 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t21) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c21_fs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c21_gs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t21 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c21_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c21_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_22 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t22) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c22_fs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c22_gs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t22 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c22_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c22_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_24
  have hs3_23 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t23) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c23_fs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c23_gs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t23 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c23_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c23_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_24 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t24) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c24_fs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c24_gs N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t24 N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c24_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_0.cell_013_sub_s3_c24_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_25 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t25) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c25_fs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c25_gs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t25 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c25_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c25_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_26 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t26) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c26_fs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c26_gs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t26 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c26_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c26_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_27 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t27) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c27_fs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c27_gs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t27 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c27_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c27_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_28 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t28) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c28_fs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c28_gs N3F103Dag_013_sub_s3_1.cell_013_sub_s3_t28 N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c28_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_1.cell_013_sub_s3_c28_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_29 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t29) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c29_fs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c29_gs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t29 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c29_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c29_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_30 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t30) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c30_fs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c30_gs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t30 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c30_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c30_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_31 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t31) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c31_fs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c31_gs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t31 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c31_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c31_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_3
    · exact hs2_4
    · exact hs2_7
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_19
    · exact hs2_26
  have hs3_32 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t32) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c32_fs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c32_gs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t32 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c32_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c32_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_33 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t33) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c33_fs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c33_gs N3F103Dag_013_sub_s3_2.cell_013_sub_s3_t33 N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c33_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_2.cell_013_sub_s3_c33_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_34 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t34) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c34_fs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c34_gs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t34 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c34_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c34_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_35 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t35) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c35_fs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c35_gs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t35 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c35_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c35_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_36 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t36) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c36_fs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c36_gs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t36 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c36_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c36_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_37 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t37) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c37_fs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c37_gs N3F103Dag_013_sub_s3_3.cell_013_sub_s3_t37 N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c37_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_3.cell_013_sub_s3_c37_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_38 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t38) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c38_fs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c38_gs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t38 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c38_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c38_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_39 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t39) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c39_fs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c39_gs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t39 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c39_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c39_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_40 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t40) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c40_fs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c40_gs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t40 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c40_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c40_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_41 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t41) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c41_fs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c41_gs N3F103Dag_013_sub_s3_4.cell_013_sub_s3_t41 N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c41_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_4.cell_013_sub_s3_c41_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_42 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t42) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c42_fs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c42_gs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t42 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c42_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c42_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_43 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t43) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c43_fs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c43_gs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t43 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c43_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c43_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_44 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t44) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c44_fs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c44_gs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t44 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c44_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c44_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_4
    · exact hs2_7
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_18
    · exact hs2_19
  have hs3_45 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t45) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c45_fs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c45_gs N3F103Dag_013_sub_s3_5.cell_013_sub_s3_t45 N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c45_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_5.cell_013_sub_s3_c45_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_46 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_6.cell_013_sub_s3_t46) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c46_fs N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c46_gs N3F103Dag_013_sub_s3_6.cell_013_sub_s3_t46 N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c46_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c46_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_47 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_6.cell_013_sub_s3_t47) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c47_fs N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c47_gs N3F103Dag_013_sub_s3_6.cell_013_sub_s3_t47 N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c47_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c47_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_48 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_6.cell_013_sub_s3_t48) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c48_fs N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c48_gs N3F103Dag_013_sub_s3_6.cell_013_sub_s3_t48 N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c48_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_6.cell_013_sub_s3_c48_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_49 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t49) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c49_fs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c49_gs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t49 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c49_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c49_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_50 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t50) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c50_fs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c50_gs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t50 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c50_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c50_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_51 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t51) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c51_fs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c51_gs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t51 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c51_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c51_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_52 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t52) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c52_fs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c52_gs N3F103Dag_013_sub_s3_7.cell_013_sub_s3_t52 N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c52_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_7.cell_013_sub_s3_c52_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_3
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_22
    · exact hs2_26
  have hs3_53 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t53) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c53_fs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c53_gs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t53 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c53_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c53_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_54 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t54) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c54_fs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c54_gs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t54 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c54_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c54_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_55 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t55) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c55_fs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c55_gs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t55 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c55_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c55_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_56 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t56) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c56_fs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c56_gs N3F103Dag_013_sub_s3_8.cell_013_sub_s3_t56 N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c56_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_8.cell_013_sub_s3_c56_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_57 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t57) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c57_fs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c57_gs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t57 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c57_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c57_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_58 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t58) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c58_fs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c58_gs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t58 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c58_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c58_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_59 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t59) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c59_fs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c59_gs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t59 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c59_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c59_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_60 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t60) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c60_fs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c60_gs N3F103Dag_013_sub_s3_9.cell_013_sub_s3_t60 N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c60_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_9.cell_013_sub_s3_c60_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_24
  have hs3_61 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t61) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c61_fs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c61_gs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t61 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c61_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c61_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_62 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t62) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c62_fs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c62_gs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t62 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c62_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c62_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_63 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t63) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c63_fs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c63_gs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t63 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c63_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c63_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_64 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t64) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c64_fs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c64_gs N3F103Dag_013_sub_s3_10.cell_013_sub_s3_t64 N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c64_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_10.cell_013_sub_s3_c64_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_65 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t65) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c65_fs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c65_gs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t65 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c65_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c65_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_66 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t66) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c66_fs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c66_gs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t66 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c66_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c66_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_67 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t67) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c67_fs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c67_gs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t67 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c67_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c67_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_68 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t68) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c68_fs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c68_gs N3F103Dag_013_sub_s3_11.cell_013_sub_s3_t68 N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c68_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_11.cell_013_sub_s3_c68_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_69 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t69) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c69_fs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c69_gs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t69 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c69_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c69_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_70 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t70) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c70_fs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c70_gs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t70 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c70_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c70_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_71 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t71) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c71_fs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c71_gs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t71 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c71_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c71_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_72 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t72) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c72_fs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c72_gs N3F103Dag_013_sub_s3_12.cell_013_sub_s3_t72 N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c72_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_12.cell_013_sub_s3_c72_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_73 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t73) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c73_fs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c73_gs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t73 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c73_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c73_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_74 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t74) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c74_fs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c74_gs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t74 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c74_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c74_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_75 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t75) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c75_fs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c75_gs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t75 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c75_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c75_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_76 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t76) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c76_fs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c76_gs N3F103Dag_013_sub_s3_13.cell_013_sub_s3_t76 N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c76_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_13.cell_013_sub_s3_c76_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_77 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t77) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c77_fs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c77_gs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t77 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c77_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c77_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_78 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t78) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c78_fs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c78_gs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t78 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c78_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c78_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_79 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t79) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c79_fs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c79_gs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t79 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c79_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c79_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_80 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t80) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c80_fs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c80_gs N3F103Dag_013_sub_s3_14.cell_013_sub_s3_t80 N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c80_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_14.cell_013_sub_s3_c80_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_81 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_15.cell_013_sub_s3_t81) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c81_fs N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c81_gs N3F103Dag_013_sub_s3_15.cell_013_sub_s3_t81 N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c81_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c81_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs3_82 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s3_15.cell_013_sub_s3_t82) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c82_fs N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c82_gs N3F103Dag_013_sub_s3_15.cell_013_sub_s3_t82 N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c82_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s3_15.cell_013_sub_s3_c82_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs2_0
    · exact hs2_1
    · exact hs2_2
    · exact hs2_3
    · exact hs2_4
    · exact hs2_5
    · exact hs2_6
    · exact hs2_7
    · exact hs2_8
    · exact hs2_9
    · exact hs2_10
    · exact hs2_11
    · exact hs2_12
    · exact hs2_13
    · exact hs2_14
    · exact hs2_15
    · exact hs2_16
    · exact hs2_17
    · exact hs2_18
    · exact hs2_19
    · exact hs2_20
    · exact hs2_21
    · exact hs2_22
    · exact hs2_23
    · exact hs2_24
    · exact hs2_25
    · exact hs2_26
  have hs4_0_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_0_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_0_0.half_fs N3F103Dag_013_sub_s4_0_0.half_gs N3F103Dag_013_sub_s4_0_0.h N3F103Dag_013_sub_s4_0_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_0_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_0_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_0_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_0_1.half_fs N3F103Dag_013_sub_s4_0_1.half_gs N3F103Dag_013_sub_s4_0_1.h N3F103Dag_013_sub_s4_0_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_0_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_0.cell_013_sub_s4_t0) = 0 := by
    rw [← N3F103Dag_013_sub_s4_0.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_0_0, hs4_0_1, add_zero]
  have hs4_1_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_1_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_1_0.half_fs N3F103Dag_013_sub_s4_1_0.half_gs N3F103Dag_013_sub_s4_1_0.h N3F103Dag_013_sub_s4_1_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_1_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_32
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_1_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_1_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_1_1.half_fs N3F103Dag_013_sub_s4_1_1.half_gs N3F103Dag_013_sub_s4_1_1.h N3F103Dag_013_sub_s4_1_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_1_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_1.cell_013_sub_s4_t1) = 0 := by
    rw [← N3F103Dag_013_sub_s4_1.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_1_0, hs4_1_1, add_zero]
  have hs4_2_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_2_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_2_0.half_fs N3F103Dag_013_sub_s4_2_0.half_gs N3F103Dag_013_sub_s4_2_0.h N3F103Dag_013_sub_s4_2_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_2_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_32
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_2_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_2_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_2_1.half_fs N3F103Dag_013_sub_s4_2_1.half_gs N3F103Dag_013_sub_s4_2_1.h N3F103Dag_013_sub_s4_2_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_2_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_2.cell_013_sub_s4_t2) = 0 := by
    rw [← N3F103Dag_013_sub_s4_2.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_2_0, hs4_2_1, add_zero]
  have hs4_3_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_3_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_3_0.half_fs N3F103Dag_013_sub_s4_3_0.half_gs N3F103Dag_013_sub_s4_3_0.h N3F103Dag_013_sub_s4_3_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_3_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_32
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_3_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_3_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_3_1.half_fs N3F103Dag_013_sub_s4_3_1.half_gs N3F103Dag_013_sub_s4_3_1.h N3F103Dag_013_sub_s4_3_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_3_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_3 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_3.cell_013_sub_s4_t3) = 0 := by
    rw [← N3F103Dag_013_sub_s4_3.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_3_0, hs4_3_1, add_zero]
  have hs4_4_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_4_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_4_0.half_fs N3F103Dag_013_sub_s4_4_0.half_gs N3F103Dag_013_sub_s4_4_0.h N3F103Dag_013_sub_s4_4_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_4_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_32
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_4_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_4_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_4_1.half_fs N3F103Dag_013_sub_s4_4_1.half_gs N3F103Dag_013_sub_s4_4_1.h N3F103Dag_013_sub_s4_4_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_4_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_4 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_4.cell_013_sub_s4_t4) = 0 := by
    rw [← N3F103Dag_013_sub_s4_4.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_4_0, hs4_4_1, add_zero]
  have hs4_5_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_5_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_5_0.half_fs N3F103Dag_013_sub_s4_5_0.half_gs N3F103Dag_013_sub_s4_5_0.h N3F103Dag_013_sub_s4_5_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_5_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_5_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_5_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_5_1.half_fs N3F103Dag_013_sub_s4_5_1.half_gs N3F103Dag_013_sub_s4_5_1.h N3F103Dag_013_sub_s4_5_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_5_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_5 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_5.cell_013_sub_s4_t5) = 0 := by
    rw [← N3F103Dag_013_sub_s4_5.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_5_0, hs4_5_1, add_zero]
  have hs4_6_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_6_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_6_0.half_fs N3F103Dag_013_sub_s4_6_0.half_gs N3F103Dag_013_sub_s4_6_0.h N3F103Dag_013_sub_s4_6_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_6_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_32
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_6_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_6_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_6_1.half_fs N3F103Dag_013_sub_s4_6_1.half_gs N3F103Dag_013_sub_s4_6_1.h N3F103Dag_013_sub_s4_6_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_6_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
  have hs4_6 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_6.cell_013_sub_s4_t6) = 0 := by
    rw [← N3F103Dag_013_sub_s4_6.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_6_0, hs4_6_1, add_zero]
  have hs4_7_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_7_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_7_0.half_fs N3F103Dag_013_sub_s4_7_0.half_gs N3F103Dag_013_sub_s4_7_0.h N3F103Dag_013_sub_s4_7_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_7_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_0
    · exact hs3_1
    · exact hs3_2
    · exact hs3_3
    · exact hs3_4
    · exact hs3_5
    · exact hs3_6
    · exact hs3_7
    · exact hs3_8
    · exact hs3_9
    · exact hs3_10
    · exact hs3_11
    · exact hs3_12
    · exact hs3_13
    · exact hs3_14
    · exact hs3_15
    · exact hs3_16
    · exact hs3_17
    · exact hs3_18
    · exact hs3_19
    · exact hs3_20
    · exact hs3_21
    · exact hs3_22
    · exact hs3_23
    · exact hs3_24
    · exact hs3_25
    · exact hs3_26
    · exact hs3_27
    · exact hs3_28
    · exact hs3_29
    · exact hs3_30
    · exact hs3_31
    · exact hs3_32
    · exact hs3_33
    · exact hs3_34
    · exact hs3_35
    · exact hs3_36
    · exact hs3_37
    · exact hs3_38
    · exact hs3_39
    · exact hs3_40
  have hs4_7_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_7_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_7_1.half_fs N3F103Dag_013_sub_s4_7_1.half_gs N3F103Dag_013_sub_s4_7_1.h N3F103Dag_013_sub_s4_7_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_7_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs3_41
    · exact hs3_42
    · exact hs3_43
    · exact hs3_44
    · exact hs3_45
    · exact hs3_46
    · exact hs3_47
    · exact hs3_48
    · exact hs3_49
    · exact hs3_50
    · exact hs3_51
    · exact hs3_52
    · exact hs3_53
    · exact hs3_54
    · exact hs3_55
    · exact hs3_56
    · exact hs3_57
    · exact hs3_58
    · exact hs3_59
    · exact hs3_60
    · exact hs3_61
    · exact hs3_62
    · exact hs3_63
    · exact hs3_64
    · exact hs3_65
    · exact hs3_66
    · exact hs3_67
    · exact hs3_68
    · exact hs3_69
    · exact hs3_70
    · exact hs3_71
    · exact hs3_72
    · exact hs3_73
    · exact hs3_74
    · exact hs3_75
    · exact hs3_76
    · exact hs3_77
    · exact hs3_78
    · exact hs3_79
    · exact hs3_80
    · exact hs3_81
    · exact hs3_82
  have hs4_7 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_7.cell_013_sub_s4_t7) = 0 := by
    rw [← N3F103Dag_013_sub_s4_7.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_7_0, hs4_7_1, add_zero]
  have hs4_8_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_8_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_8_0.half_fs N3F103Dag_013_sub_s4_8_0.half_gs N3F103Dag_013_sub_s4_8_0.h N3F103Dag_013_sub_s4_8_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_8_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs3_8
  have hs4_8_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_8_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_8_1.half_fs N3F103Dag_013_sub_s4_8_1.half_gs N3F103Dag_013_sub_s4_8_1.h N3F103Dag_013_sub_s4_8_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_8_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hs4_8 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_8.cell_013_sub_s4_t8) = 0 := by
    rw [← N3F103Dag_013_sub_s4_8.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_8_0, hs4_8_1, add_zero]
  have hs4_9_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_9_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_9_0.half_fs N3F103Dag_013_sub_s4_9_0.half_gs N3F103Dag_013_sub_s4_9_0.h N3F103Dag_013_sub_s4_9_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_9_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs3_9
  have hs4_9_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_9_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_9_1.half_fs N3F103Dag_013_sub_s4_9_1.half_gs N3F103Dag_013_sub_s4_9_1.h N3F103Dag_013_sub_s4_9_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_9_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hs4_9 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_9.cell_013_sub_s4_t9) = 0 := by
    rw [← N3F103Dag_013_sub_s4_9.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_9_0, hs4_9_1, add_zero]
  have hs4_10_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_10_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_10_0.half_fs N3F103Dag_013_sub_s4_10_0.half_gs N3F103Dag_013_sub_s4_10_0.h N3F103Dag_013_sub_s4_10_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_10_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs3_14
  have hs4_10_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_10_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_10_1.half_fs N3F103Dag_013_sub_s4_10_1.half_gs N3F103Dag_013_sub_s4_10_1.h N3F103Dag_013_sub_s4_10_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_10_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hs4_10 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_10.cell_013_sub_s4_t10) = 0 := by
    rw [← N3F103Dag_013_sub_s4_10.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_10_0, hs4_10_1, add_zero]
  have hs4_11_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_11_0.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_11_0.half_fs N3F103Dag_013_sub_s4_11_0.half_gs N3F103Dag_013_sub_s4_11_0.h N3F103Dag_013_sub_s4_11_0.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_11_0.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf; exact hs3_16
  have hs4_11_1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_11_1.h) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s4_11_1.half_fs N3F103Dag_013_sub_s4_11_1.half_gs N3F103Dag_013_sub_s4_11_1.h N3F103Dag_013_sub_s4_11_1.half_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s4_11_1.half_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hs4_11 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s4_11.cell_013_sub_s4_t11) = 0 := by
    rw [← N3F103Dag_013_sub_s4_11.join_ok, toPoly103_polyAdd103, MvPolynomial.eval₂_add, hs4_11_0, hs4_11_1, add_zero]
  have hs5_0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_013_sub_s5_0.cell_013_sub_s5_t0) = 0 := by
    refine checkPolyComb103_eval_zero φ x N3F103Dag_013_sub_s5_0.cell_013_sub_s5_c0_fs N3F103Dag_013_sub_s5_0.cell_013_sub_s5_c0_gs N3F103Dag_013_sub_s5_0.cell_013_sub_s5_t0 N3F103Dag_013_sub_s5_0.cell_013_sub_s5_c0_ok ?_
    intro f hf; simp only [N3F103Dag_013_sub_s5_0.cell_013_sub_s5_c0_fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hs4_0
    · exact hs4_1
    · exact hs4_2
    · exact hs4_3
    · exact hs4_4
    · exact hs4_5
    · exact hs4_6
    · exact hs4_7
    · exact hs4_8
    · exact hs4_9
    · exact hs4_10
    · exact hs4_11
  exact unsat_of_one_eval_zero φ x hs5_0

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub
