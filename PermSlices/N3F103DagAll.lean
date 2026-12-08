import PermSlices.N3F103DagCore
import PermSlices.DagCerts.Cell024.N3F103Dag_024
import PermSlices.DagCerts.Cell034.N3F103Dag_034
import PermSlices.DagCerts.Cell016.N3F103Dag_016
import PermSlices.DagCerts.Cell023.N3F103Dag_023
import PermSlices.DagCerts.Cell015.N3F103Dag_015

/-!
# `PermSlices.N3F103DagAll`: Unified Entry Point for Multi-Stage Macaulay DAG Cell Certificates (`n = 3, 𝔽₁₀₃`)

Collects all verified top-level `N3F103Dag_*` Schubert-cell unsatisfiability theorems under a
single clean namespace so downstream modules only need `import PermSlices.N3F103DagAll`
instead of importing individual shard aggregators.

Currently unified & compiled:
- `cell_015_unsat` (`015`: factor split `b0` + `b1`)
- `cell_016_unsat` (`016`: factor split `b0` + `b1`)
- `cell_023_unsat` (`023`: zero-Mathlib shards + compact `DagBatch` aggregator)
- `cell_024_unsat` (`024`)
- `cell_034_unsat` (`034`: factor split `b0` + `b1`)

Once the remaining `013` and `014` compute shards finish building, add
`import PermSlices.DagCerts.Cell013.N3F103Dag_013` and `import PermSlices.DagCerts.Cell014.N3F103Dag_014` here to expose
all 7 big cells from this single module.
-/

namespace PermSlices.N3F103DagAll

open PermSlices.N3F103Certificates PermSlices.N3F103DagCore
open PermSlices.DagCerts.Cell015 PermSlices.DagCerts.Cell016 PermSlices.DagCerts.Cell023
open PermSlices.DagCerts.Cell024 PermSlices.DagCerts.Cell034

/-- Unified list of the 5 currently built big-cell polynomial systems. -/
def allBuiltDagSystems : List (String × List Poly103) := [
  ("015", N3F103Dag_015.cell_015_fs),
  ("016", N3F103Dag_016.cell_016_fs),
  ("023", N3F103Dag_023.cell_023_fs),
  ("024", N3F103Dag_024.cell_024_fs),
  ("034", N3F103Dag_034.cell_034_fs)
]

/-- **Unified Unsatisfiability Theorem for all built `N3F103Dag` big cells** over any integral
    domain `K` equipped with a ring homomorphism `φ : ZMod 103 →+* K`. -/
theorem allBuiltDagSystems_unsat {K : Type*} [CommRing K] [IsDomain K] (φ : ZMod 103 →+* K) :
    ∀ entry ∈ allBuiltDagSystems,
      ¬ ∃ x : Fin 15 → K, ∀ f ∈ entry.2, MvPolynomial.eval₂ φ x (toPoly103 f) = 0 := by
  intro entry hentry
  simp only [allBuiltDagSystems, List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl
  · exact N3F103Dag_015.cell_015_unsat φ
  · exact N3F103Dag_016.cell_016_unsat φ
  · exact N3F103Dag_023.cell_023_unsat φ
  · exact N3F103Dag_024.cell_024_unsat φ
  · exact N3F103Dag_034.cell_034_unsat φ

end PermSlices.N3F103DagAll
