import PermSlices.DagCerts.Cell016.N3F103Dag_016_b0
import PermSlices.DagCerts.Cell016.N3F103Dag_016_b1

namespace PermSlices.DagCerts.Cell016.N3F103Dag_016
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_016_fs : List Poly103 := N3F103Dag_016_b0.cell_016_b0_fs.tail

theorem cell_016_unsat {K : Type*} [CommRing K] [IsDomain K] (φ : ZMod 103 →+* K) :
    ¬ ∃ x : Fin 15 → K, ∀ f ∈ cell_016_fs, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  have hfac : checkFactorSplit103 [(1099511627776, 65)] [(0, 36), (1099511627776, 1)] [(1099511627776, 74), (2199023255552, 65)] = true := by decide +kernel
  have hf : [(1099511627776, 74), (2199023255552, 65)] ∈ cell_016_fs := by decide
  have hb0 : ¬ ∃ x : Fin 15 → K, ∀ g ∈ [(1099511627776, 65)] :: cell_016_fs, MvPolynomial.eval₂ φ x (toPoly103 g) = 0 :=
    N3F103Dag_016_b0.cell_016_b0_unsat φ
  have hb1 : ¬ ∃ x : Fin 15 → K, ∀ g ∈ [(0, 36), (1099511627776, 1)] :: cell_016_fs, MvPolynomial.eval₂ φ x (toPoly103 g) = 0 :=
    N3F103Dag_016_b1.cell_016_b1_unsat φ
  exact factor_split_unsat φ cell_016_fs [(1099511627776, 65)] [(0, 36), (1099511627776, 1)] [(1099511627776, 74), (2199023255552, 65)] hf hfac hb0 hb1

end PermSlices.DagCerts.Cell016.N3F103Dag_016
