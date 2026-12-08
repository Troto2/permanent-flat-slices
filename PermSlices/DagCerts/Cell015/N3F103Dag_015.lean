import PermSlices.DagCerts.Cell015.N3F103Dag_015_b0
import PermSlices.DagCerts.Cell015.N3F103Dag_015_b1

namespace PermSlices.DagCerts.Cell015.N3F103Dag_015
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_015_fs : List Poly103 := N3F103Dag_015_b0.cell_015_b0_fs.tail

theorem cell_015_unsat {K : Type*} [CommRing K] [IsDomain K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_015_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  have hfac : checkFactorSplit103 [(0, 27), (17592186044416, 65)] [(0, 71), (1099511627776, 36), (17592186044416, 1)] [(0, 63), (1099511627776, 45), (17592186044416, 7), (18691697672192, 74), (35184372088832, 65)] = true := by decide +kernel
  have hf : [(0, 63), (1099511627776, 45), (17592186044416, 7), (18691697672192, 74), (35184372088832, 65)] ∈ cell_015_fs := by decide
  have hb0 : ¬ ∃ x : Fin 15 → K, ∀ g ∈ [(0, 27), (17592186044416, 65)] :: cell_015_fs, MvPolynomial.eval₂ φ x (toPoly103 g) = 0 :=
    N3F103Dag_015_b0.cell_015_b0_unsat φ
  have hb1 : ¬ ∃ x : Fin 15 → K, ∀ g ∈ [(0, 71), (1099511627776, 36), (17592186044416, 1)] :: cell_015_fs, MvPolynomial.eval₂ φ x (toPoly103 g) = 0 :=
    N3F103Dag_015_b1.cell_015_b1_unsat φ
  exact factor_split_unsat φ cell_015_fs [(0, 27), (17592186044416, 65)] [(0, 71), (1099511627776, 36), (17592186044416, 1)] [(0, 63), (1099511627776, 45), (17592186044416, 7), (18691697672192, 74), (35184372088832, 65)] hf hfac hb0 hb1

end PermSlices.DagCerts.Cell015.N3F103Dag_015
