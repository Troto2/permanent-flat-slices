import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t0 : Poly103 := [(0, 19), (1, 41), (16, 67), (16777216, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_0_0.h N3F103Dag_013_sub_s4_0_1.h = cell_013_sub_s4_t0 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0
