import PermSlices.DagCerts.Cell034.N3F103Dag_034_b0
import PermSlices.DagCerts.Cell034.N3F103Dag_034_b1

namespace PermSlices.DagCerts.Cell034.N3F103Dag_034
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_034_fs : List Poly103 := N3F103Dag_034_b0.cell_034_b0_fs.tail

theorem cell_034_unsat {K : Type*} [CommRing K] [IsDomain K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_034_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  have hfac : checkFactorSplit103 [(16, 102)] [(268435456, 1)] [(268435472, 102)] = true := by decide +kernel
  have hf : [(268435472, 102)] ∈ cell_034_fs := by decide
  have hb0 : ¬ ∃ x : Fin 15 → K, ∀ g ∈ [(16, 102)] :: cell_034_fs, MvPolynomial.eval₂ φ x (toPoly103 g) = 0 :=
    N3F103Dag_034_b0.cell_034_b0_unsat φ
  have hb1 : ¬ ∃ x : Fin 15 → K, ∀ g ∈ [(268435456, 1)] :: cell_034_fs, MvPolynomial.eval₂ φ x (toPoly103 g) = 0 :=
    N3F103Dag_034_b1.cell_034_b1_unsat φ
  exact factor_split_unsat φ cell_034_fs [(16, 102)] [(268435456, 1)] [(268435472, 102)] hf hfac hb0 hb1

end PermSlices.DagCerts.Cell034.N3F103Dag_034
