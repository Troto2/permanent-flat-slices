import PermSlices.N3F103DagCore
import PermSlices.DagCerts.Cell014.N3F103Dag_014_b10_sub_init
import PermSlices.DagCerts.Cell014.N3F103Dag_014_b10_sub_s0_0
import PermSlices.DagCerts.Cell014.N3F103Dag_014_b10_sub_s1_0

namespace PermSlices.DagCerts.Cell014.N3F103Dag_014_b10_sub
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

abbrev cell_014_b10_sub_fs : List Poly103 := N3F103Dag_014_b10_sub_init.cell_014_b10_sub_fs

private def stage0_batch : DagBatch cell_014_b10_sub_fs := [
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t0, .copy 9 rfl⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t1, .copy 11 rfl⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t2, .copy 13 rfl⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t3, .copy 16 rfl⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t4, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c4_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c4_gs [5, 15] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c4_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t5, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c5_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c5_gs [2, 5, 15] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c5_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t6, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c6_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c6_gs [4, 5] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c6_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t7, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c7_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c7_gs [2, 5, 8] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c7_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t8, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c8_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c8_gs [2, 4, 5, 10, 15, 16] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c8_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t9, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c9_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c9_gs [0, 1, 2, 4, 5, 7, 8, 10, 13, 15, 16] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c9_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t10, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c10_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c10_gs [0, 2, 5, 8, 15] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c10_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t11, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c11_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c11_gs [0, 1, 2, 4, 5, 7, 8, 10, 13, 15, 16] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c11_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t12, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c12_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c12_gs [0, 2, 4, 5, 8, 10, 15, 16] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c12_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t13, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c13_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c13_gs [5, 12] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c13_ok⟩,
  ⟨N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_t14, .comb N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c14_fs N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c14_gs [3, 4, 5, 12] rfl N3F103Dag_014_b10_sub_s0_0.cell_014_b10_sub_s0_c14_ok⟩
]
private abbrev stage0_pool : List Poly103 := stage0_batch.map Sigma.fst

private def stage1_batch : DagBatch stage0_pool := [
  ⟨N3F103Dag_014_b10_sub_s1_0.cell_014_b10_sub_s1_t0, .comb N3F103Dag_014_b10_sub_s1_0.cell_014_b10_sub_s1_c0_fs N3F103Dag_014_b10_sub_s1_0.cell_014_b10_sub_s1_c0_gs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] rfl N3F103Dag_014_b10_sub_s1_0.cell_014_b10_sub_s1_c0_ok⟩
]
private abbrev stage1_pool : List Poly103 := stage1_batch.map Sigma.fst

theorem cell_014_b10_sub_unsat {K : Type*} [CommRing K] [Nontrivial K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_014_b10_sub_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  rintro ⟨x, hx⟩
  have hs0 := dagBatch_eval_zero φ x cell_014_b10_sub_fs stage0_batch hx
  have hs1 := dagBatch_eval_zero φ x stage0_pool stage1_batch hs0
  exact dagPool_unsat_at φ x stage1_pool 0 hs1 rfl

end PermSlices.DagCerts.Cell014.N3F103Dag_014_b10_sub
