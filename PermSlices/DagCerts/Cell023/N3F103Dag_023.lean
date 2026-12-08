import PermSlices.N3F103DagCore
import PermSlices.DagCerts.Cell023.N3F103Dag_023_init
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s0_0
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s1_0
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s1_1
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s1_2
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s2_0
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s2_1
import PermSlices.DagCerts.Cell023.N3F103Dag_023_s2_2

namespace PermSlices.DagCerts.Cell023.N3F103Dag_023
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

abbrev cell_023_fs : List Poly103 := N3F103Dag_023_init.cell_023_fs

private def stage0_batch : DagBatch cell_023_fs := [
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t0, .comb N3F103Dag_023_s0_0.cell_023_s0_c0_fs N3F103Dag_023_s0_0.cell_023_s0_c0_gs [17] rfl N3F103Dag_023_s0_0.cell_023_s0_c0_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t1, .comb N3F103Dag_023_s0_0.cell_023_s0_c1_fs N3F103Dag_023_s0_0.cell_023_s0_c1_gs [0] rfl N3F103Dag_023_s0_0.cell_023_s0_c1_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t2, .comb N3F103Dag_023_s0_0.cell_023_s0_c2_fs N3F103Dag_023_s0_0.cell_023_s0_c2_gs [1] rfl N3F103Dag_023_s0_0.cell_023_s0_c2_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t3, .comb N3F103Dag_023_s0_0.cell_023_s0_c3_fs N3F103Dag_023_s0_0.cell_023_s0_c3_gs [2] rfl N3F103Dag_023_s0_0.cell_023_s0_c3_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t4, .comb N3F103Dag_023_s0_0.cell_023_s0_c4_fs N3F103Dag_023_s0_0.cell_023_s0_c4_gs [3] rfl N3F103Dag_023_s0_0.cell_023_s0_c4_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t5, .comb N3F103Dag_023_s0_0.cell_023_s0_c5_fs N3F103Dag_023_s0_0.cell_023_s0_c5_gs [4] rfl N3F103Dag_023_s0_0.cell_023_s0_c5_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t6, .comb N3F103Dag_023_s0_0.cell_023_s0_c6_fs N3F103Dag_023_s0_0.cell_023_s0_c6_gs [5] rfl N3F103Dag_023_s0_0.cell_023_s0_c6_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t7, .comb N3F103Dag_023_s0_0.cell_023_s0_c7_fs N3F103Dag_023_s0_0.cell_023_s0_c7_gs [13] rfl N3F103Dag_023_s0_0.cell_023_s0_c7_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t8, .comb N3F103Dag_023_s0_0.cell_023_s0_c8_fs N3F103Dag_023_s0_0.cell_023_s0_c8_gs [14] rfl N3F103Dag_023_s0_0.cell_023_s0_c8_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t9, .comb N3F103Dag_023_s0_0.cell_023_s0_c9_fs N3F103Dag_023_s0_0.cell_023_s0_c9_gs [15] rfl N3F103Dag_023_s0_0.cell_023_s0_c9_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t10, .copy 19 rfl⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t11, .comb N3F103Dag_023_s0_0.cell_023_s0_c11_fs N3F103Dag_023_s0_0.cell_023_s0_c11_gs [6] rfl N3F103Dag_023_s0_0.cell_023_s0_c11_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t12, .comb N3F103Dag_023_s0_0.cell_023_s0_c12_fs N3F103Dag_023_s0_0.cell_023_s0_c12_gs [7] rfl N3F103Dag_023_s0_0.cell_023_s0_c12_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t13, .comb N3F103Dag_023_s0_0.cell_023_s0_c13_fs N3F103Dag_023_s0_0.cell_023_s0_c13_gs [8] rfl N3F103Dag_023_s0_0.cell_023_s0_c13_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t14, .copy 10 rfl⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t15, .comb N3F103Dag_023_s0_0.cell_023_s0_c15_fs N3F103Dag_023_s0_0.cell_023_s0_c15_gs [11] rfl N3F103Dag_023_s0_0.cell_023_s0_c15_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t16, .comb N3F103Dag_023_s0_0.cell_023_s0_c16_fs N3F103Dag_023_s0_0.cell_023_s0_c16_gs [1, 2, 13, 16] rfl N3F103Dag_023_s0_0.cell_023_s0_c16_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t17, .comb N3F103Dag_023_s0_0.cell_023_s0_c17_fs N3F103Dag_023_s0_0.cell_023_s0_c17_gs [3, 9, 12, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c17_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t18, .comb N3F103Dag_023_s0_0.cell_023_s0_c18_fs N3F103Dag_023_s0_0.cell_023_s0_c18_gs [13, 14, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c18_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t19, .comb N3F103Dag_023_s0_0.cell_023_s0_c19_fs N3F103Dag_023_s0_0.cell_023_s0_c19_gs [5, 11, 14] rfl N3F103Dag_023_s0_0.cell_023_s0_c19_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t20, .comb N3F103Dag_023_s0_0.cell_023_s0_c20_fs N3F103Dag_023_s0_0.cell_023_s0_c20_gs [5, 11, 14] rfl N3F103Dag_023_s0_0.cell_023_s0_c20_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t21, .comb N3F103Dag_023_s0_0.cell_023_s0_c21_fs N3F103Dag_023_s0_0.cell_023_s0_c21_gs [0, 1, 6, 7, 15, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c21_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t22, .comb N3F103Dag_023_s0_0.cell_023_s0_c22_fs N3F103Dag_023_s0_0.cell_023_s0_c22_gs [0, 1, 6, 7, 15, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c22_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t23, .comb N3F103Dag_023_s0_0.cell_023_s0_c23_fs N3F103Dag_023_s0_0.cell_023_s0_c23_gs [1, 2, 7, 8, 10, 15, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c23_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t24, .comb N3F103Dag_023_s0_0.cell_023_s0_c24_fs N3F103Dag_023_s0_0.cell_023_s0_c24_gs [1, 4, 7, 10, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c24_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t25, .comb N3F103Dag_023_s0_0.cell_023_s0_c25_fs N3F103Dag_023_s0_0.cell_023_s0_c25_gs [0, 1, 4, 7, 10, 13, 15, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c25_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t26, .comb N3F103Dag_023_s0_0.cell_023_s0_c26_fs N3F103Dag_023_s0_0.cell_023_s0_c26_gs [3, 9, 12, 13, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c26_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t27, .comb N3F103Dag_023_s0_0.cell_023_s0_c27_fs N3F103Dag_023_s0_0.cell_023_s0_c27_gs [3, 4, 9, 10, 12, 13, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c27_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t28, .comb N3F103Dag_023_s0_0.cell_023_s0_c28_fs N3F103Dag_023_s0_0.cell_023_s0_c28_gs [1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 15, 16, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c28_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t29, .comb N3F103Dag_023_s0_0.cell_023_s0_c29_fs N3F103Dag_023_s0_0.cell_023_s0_c29_gs [4, 5, 10, 11, 13, 14, 17, 19] rfl N3F103Dag_023_s0_0.cell_023_s0_c29_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t30, .comb N3F103Dag_023_s0_0.cell_023_s0_c30_fs N3F103Dag_023_s0_0.cell_023_s0_c30_gs [4, 5, 10, 11, 13, 14, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c30_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t31, .comb N3F103Dag_023_s0_0.cell_023_s0_c31_fs N3F103Dag_023_s0_0.cell_023_s0_c31_gs [4, 5, 11, 13, 14, 17, 18] rfl N3F103Dag_023_s0_0.cell_023_s0_c31_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t32, .comb N3F103Dag_023_s0_0.cell_023_s0_c32_fs N3F103Dag_023_s0_0.cell_023_s0_c32_gs [2, 4, 5, 10, 11, 13, 14, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c32_ok⟩,
  ⟨N3F103Dag_023_s0_0.cell_023_s0_t33, .comb N3F103Dag_023_s0_0.cell_023_s0_c33_fs N3F103Dag_023_s0_0.cell_023_s0_c33_gs [1, 2, 3, 4, 9, 10, 12, 13, 15, 16, 17] rfl N3F103Dag_023_s0_0.cell_023_s0_c33_ok⟩
]
private abbrev stage0_pool : List Poly103 := stage0_batch.map Sigma.fst

private def stage1_batch : DagBatch stage0_pool := [
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t0, .copy 0 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t1, .copy 1 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t2, .copy 2 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t3, .copy 3 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t4, .copy 4 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t5, .copy 5 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t6, .copy 6 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t7, .copy 7 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t8, .copy 8 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t9, .copy 9 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t10, .copy 10 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t11, .copy 17 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t12, .copy 18 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t13, .copy 26 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t14, .copy 11 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t15, .copy 12 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t16, .copy 13 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t17, .comb N3F103Dag_023_s1_0.cell_023_s1_c17_fs N3F103Dag_023_s1_0.cell_023_s1_c17_gs [0, 14] rfl N3F103Dag_023_s1_0.cell_023_s1_c17_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t18, .copy 15 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t19, .comb N3F103Dag_023_s1_0.cell_023_s1_c19_fs N3F103Dag_023_s1_0.cell_023_s1_c19_gs [0, 2, 3, 9, 16] rfl N3F103Dag_023_s1_0.cell_023_s1_c19_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t20, .copy 19 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t21, .copy 20 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t22, .copy 21 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t23, .copy 22 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t24, .comb N3F103Dag_023_s1_0.cell_023_s1_c24_fs N3F103Dag_023_s1_0.cell_023_s1_c24_gs [17, 23] rfl N3F103Dag_023_s1_0.cell_023_s1_c24_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t25, .copy 24 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t26, .copy 25 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t27, .copy 27 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t28, .comb N3F103Dag_023_s1_0.cell_023_s1_c28_fs N3F103Dag_023_s1_0.cell_023_s1_c28_gs [0, 2, 3, 5, 7, 9, 16, 17, 18, 23, 26, 28] rfl N3F103Dag_023_s1_0.cell_023_s1_c28_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t29, .copy 29 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t30, .copy 30 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t31, .copy 31 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t32, .copy 32 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t33, .copy 33 rfl⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t34, .comb N3F103Dag_023_s1_0.cell_023_s1_c34_fs N3F103Dag_023_s1_0.cell_023_s1_c34_gs [0, 1, 2, 11, 17] rfl N3F103Dag_023_s1_0.cell_023_s1_c34_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t35, .comb N3F103Dag_023_s1_0.cell_023_s1_c35_fs N3F103Dag_023_s1_0.cell_023_s1_c35_gs [0, 1, 3, 5, 6, 7, 8, 11, 13, 17, 18, 26, 31] rfl N3F103Dag_023_s1_0.cell_023_s1_c35_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t36, .comb N3F103Dag_023_s1_0.cell_023_s1_c36_fs N3F103Dag_023_s1_0.cell_023_s1_c36_gs [0, 2, 3, 4, 5, 7, 16, 17, 18, 26] rfl N3F103Dag_023_s1_0.cell_023_s1_c36_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t37, .comb N3F103Dag_023_s1_0.cell_023_s1_c37_fs N3F103Dag_023_s1_0.cell_023_s1_c37_gs [0, 1, 2, 3, 4, 5, 7, 9, 10, 16, 17, 18, 23, 26, 28, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c37_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t38, .comb N3F103Dag_023_s1_0.cell_023_s1_c38_fs N3F103Dag_023_s1_0.cell_023_s1_c38_gs [0, 2, 3, 5, 6, 7, 8, 9, 10, 14, 18, 26, 32] rfl N3F103Dag_023_s1_0.cell_023_s1_c38_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t39, .comb N3F103Dag_023_s1_0.cell_023_s1_c39_fs N3F103Dag_023_s1_0.cell_023_s1_c39_gs [0, 2, 3, 4, 5, 7, 9, 10, 16, 18] rfl N3F103Dag_023_s1_0.cell_023_s1_c39_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t40, .comb N3F103Dag_023_s1_0.cell_023_s1_c40_fs N3F103Dag_023_s1_0.cell_023_s1_c40_gs [0, 2, 3, 5, 6, 7, 8, 9, 10, 14, 18, 26, 29, 32] rfl N3F103Dag_023_s1_0.cell_023_s1_c40_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t41, .comb N3F103Dag_023_s1_0.cell_023_s1_c41_fs N3F103Dag_023_s1_0.cell_023_s1_c41_gs [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 26, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c41_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t42, .comb N3F103Dag_023_s1_0.cell_023_s1_c42_fs N3F103Dag_023_s1_0.cell_023_s1_c42_gs [0, 4, 5, 6, 7, 8, 18] rfl N3F103Dag_023_s1_0.cell_023_s1_c42_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t43, .comb N3F103Dag_023_s1_0.cell_023_s1_c43_fs N3F103Dag_023_s1_0.cell_023_s1_c43_gs [3, 6, 8, 10, 13, 15, 19, 29, 30, 32] rfl N3F103Dag_023_s1_0.cell_023_s1_c43_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t44, .comb N3F103Dag_023_s1_0.cell_023_s1_c44_fs N3F103Dag_023_s1_0.cell_023_s1_c44_gs [0, 2, 3, 5, 6, 7, 8, 9, 10, 14, 16, 18, 19, 20] rfl N3F103Dag_023_s1_0.cell_023_s1_c44_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t45, .comb N3F103Dag_023_s1_0.cell_023_s1_c45_fs N3F103Dag_023_s1_0.cell_023_s1_c45_gs [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14, 16, 17, 18, 23, 24, 26] rfl N3F103Dag_023_s1_0.cell_023_s1_c45_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t46, .comb N3F103Dag_023_s1_0.cell_023_s1_c46_fs N3F103Dag_023_s1_0.cell_023_s1_c46_gs [0, 1, 2, 3, 5, 7, 11, 12, 13, 17, 18, 26] rfl N3F103Dag_023_s1_0.cell_023_s1_c46_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t47, .comb N3F103Dag_023_s1_0.cell_023_s1_c47_fs N3F103Dag_023_s1_0.cell_023_s1_c47_gs [0, 1, 2, 3, 5, 7, 9, 11, 12, 13, 14, 17, 18, 25, 26] rfl N3F103Dag_023_s1_0.cell_023_s1_c47_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t48, .comb N3F103Dag_023_s1_0.cell_023_s1_c48_fs N3F103Dag_023_s1_0.cell_023_s1_c48_gs [0, 1, 3, 5, 6, 7, 8, 11, 13, 14, 15, 17, 18, 26, 30, 31, 32] rfl N3F103Dag_023_s1_0.cell_023_s1_c48_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t49, .comb N3F103Dag_023_s1_0.cell_023_s1_c49_fs N3F103Dag_023_s1_0.cell_023_s1_c49_gs [0, 2, 5, 7, 8, 10, 12, 14, 24, 26, 32] rfl N3F103Dag_023_s1_0.cell_023_s1_c49_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t50, .comb N3F103Dag_023_s1_0.cell_023_s1_c50_fs N3F103Dag_023_s1_0.cell_023_s1_c50_gs [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23, 25, 26, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c50_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t51, .comb N3F103Dag_023_s1_0.cell_023_s1_c51_fs N3F103Dag_023_s1_0.cell_023_s1_c51_gs [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 23, 25, 26, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c51_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t52, .comb N3F103Dag_023_s1_0.cell_023_s1_c52_fs N3F103Dag_023_s1_0.cell_023_s1_c52_gs [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 16, 17, 18, 23, 26] rfl N3F103Dag_023_s1_0.cell_023_s1_c52_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t53, .comb N3F103Dag_023_s1_0.cell_023_s1_c53_fs N3F103Dag_023_s1_0.cell_023_s1_c53_gs [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 29, 30, 32] rfl N3F103Dag_023_s1_0.cell_023_s1_c53_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t54, .comb N3F103Dag_023_s1_0.cell_023_s1_c54_fs N3F103Dag_023_s1_0.cell_023_s1_c54_gs [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 28, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c54_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t55, .comb N3F103Dag_023_s1_0.cell_023_s1_c55_fs N3F103Dag_023_s1_0.cell_023_s1_c55_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c55_ok⟩,
  ⟨N3F103Dag_023_s1_0.cell_023_s1_t56, .comb N3F103Dag_023_s1_0.cell_023_s1_c56_fs N3F103Dag_023_s1_0.cell_023_s1_c56_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 28, 30, 32, 33] rfl N3F103Dag_023_s1_0.cell_023_s1_c56_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t57, .comb N3F103Dag_023_s1_1.cell_023_s1_c57_fs N3F103Dag_023_s1_1.cell_023_s1_c57_gs [0, 2, 3, 5, 6, 7, 8, 16, 17, 18, 26] rfl N3F103Dag_023_s1_1.cell_023_s1_c57_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t58, .comb N3F103Dag_023_s1_1.cell_023_s1_c58_fs N3F103Dag_023_s1_1.cell_023_s1_c58_gs [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 33] rfl N3F103Dag_023_s1_1.cell_023_s1_c58_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t59, .comb N3F103Dag_023_s1_1.cell_023_s1_c59_fs N3F103Dag_023_s1_1.cell_023_s1_c59_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33] rfl N3F103Dag_023_s1_1.cell_023_s1_c59_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t60, .comb N3F103Dag_023_s1_1.cell_023_s1_c60_fs N3F103Dag_023_s1_1.cell_023_s1_c60_gs [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 33] rfl N3F103Dag_023_s1_1.cell_023_s1_c60_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t61, .comb N3F103Dag_023_s1_1.cell_023_s1_c61_fs N3F103Dag_023_s1_1.cell_023_s1_c61_gs [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 21, 22, 23, 24, 25, 29, 30, 31] rfl N3F103Dag_023_s1_1.cell_023_s1_c61_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t62, .comb N3F103Dag_023_s1_1.cell_023_s1_c62_fs N3F103Dag_023_s1_1.cell_023_s1_c62_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 29] rfl N3F103Dag_023_s1_1.cell_023_s1_c62_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t63, .comb N3F103Dag_023_s1_1.cell_023_s1_c63_fs N3F103Dag_023_s1_1.cell_023_s1_c63_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 32] rfl N3F103Dag_023_s1_1.cell_023_s1_c63_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t64, .comb N3F103Dag_023_s1_1.cell_023_s1_c64_fs N3F103Dag_023_s1_1.cell_023_s1_c64_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 26, 29] rfl N3F103Dag_023_s1_1.cell_023_s1_c64_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t65, .comb N3F103Dag_023_s1_1.cell_023_s1_c65_fs N3F103Dag_023_s1_1.cell_023_s1_c65_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 23, 24, 26, 27, 30] rfl N3F103Dag_023_s1_1.cell_023_s1_c65_ok⟩,
  ⟨N3F103Dag_023_s1_1.cell_023_s1_t66, .comb N3F103Dag_023_s1_1.cell_023_s1_c66_fs N3F103Dag_023_s1_1.cell_023_s1_c66_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33] rfl N3F103Dag_023_s1_1.cell_023_s1_c66_ok⟩,
  ⟨N3F103Dag_023_s1_2.cell_023_s1_t67, .comb N3F103Dag_023_s1_2.cell_023_s1_c67_fs N3F103Dag_023_s1_2.cell_023_s1_c67_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] rfl N3F103Dag_023_s1_2.cell_023_s1_c67_ok⟩,
  ⟨N3F103Dag_023_s1_2.cell_023_s1_t68, .comb N3F103Dag_023_s1_2.cell_023_s1_c68_fs N3F103Dag_023_s1_2.cell_023_s1_c68_gs [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 23, 24, 26, 27, 28, 32] rfl N3F103Dag_023_s1_2.cell_023_s1_c68_ok⟩,
  ⟨N3F103Dag_023_s1_2.cell_023_s1_t69, .comb N3F103Dag_023_s1_2.cell_023_s1_c69_fs N3F103Dag_023_s1_2.cell_023_s1_c69_gs [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 23, 24, 26, 27, 28, 30, 32, 33] rfl N3F103Dag_023_s1_2.cell_023_s1_c69_ok⟩,
  ⟨N3F103Dag_023_s1_2.cell_023_s1_t70, .comb N3F103Dag_023_s1_2.cell_023_s1_c70_fs N3F103Dag_023_s1_2.cell_023_s1_c70_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 23, 24, 26, 27, 28, 33] rfl N3F103Dag_023_s1_2.cell_023_s1_c70_ok⟩
]
private abbrev stage1_pool : List Poly103 := stage1_batch.map Sigma.fst

private def final_batch : DagBatch stage1_pool := [
  ⟨N3F103Dag_023_s2_0.h0, .comb N3F103Dag_023_s2_0.half_fs N3F103Dag_023_s2_0.half_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] rfl N3F103Dag_023_s2_0.half_ok⟩,
  ⟨N3F103Dag_023_s2_1.h1, .comb N3F103Dag_023_s2_1.half_fs N3F103Dag_023_s2_1.half_gs [35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] rfl N3F103Dag_023_s2_1.half_ok⟩,
  ⟨N3F103Dag_023_s2_2.h2, .comb N3F103Dag_023_s2_2.half_fs N3F103Dag_023_s2_2.half_gs [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] rfl N3F103Dag_023_s2_2.half_ok⟩
]

theorem cell_023_unsat {K : Type*} [CommRing K] [Nontrivial K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_023_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  rintro ⟨x, hx⟩
  have hs0 := dagBatch_eval_zero φ x cell_023_fs stage0_batch hx
  have hs1 := dagBatch_eval_zero φ x stage0_pool stage1_batch hs0
  have hfinal := dagBatch_eval_zero φ x stage1_pool final_batch hs1
  have h_sum0 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_023_s2_0.h0) = 0 :=
    hfinal N3F103Dag_023_s2_0.h0 (List.mem_of_getElem? (i := 0) rfl)
  have h_sum1 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_023_s2_1.h1) = 0 :=
    hfinal N3F103Dag_023_s2_1.h1 (List.mem_of_getElem? (i := 1) rfl)
  have h_sum2 : MvPolynomial.eval₂ φ x (toPoly103 N3F103Dag_023_s2_2.h2) = 0 :=
    hfinal N3F103Dag_023_s2_2.h2 (List.mem_of_getElem? (i := 2) rfl)
  have h_add : polyAdd103 N3F103Dag_023_s2_0.h0 (polyAdd103 N3F103Dag_023_s2_1.h1 N3F103Dag_023_s2_2.h2) = [(0, 1)] := by decide +kernel
  have hone : MvPolynomial.eval₂ φ x (toPoly103 [(0, 1)]) = 0 := by
    rw [← h_add, toPoly103_polyAdd103, MvPolynomial.eval₂_add, toPoly103_polyAdd103, MvPolynomial.eval₂_add, h_sum0, h_sum1, h_sum2, add_zero, add_zero]
  exact unsat_of_one_eval_zero φ x hone

end PermSlices.DagCerts.Cell023.N3F103Dag_023
