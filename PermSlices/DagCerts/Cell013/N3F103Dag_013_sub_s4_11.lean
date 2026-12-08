import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t11 : Poly103 := [(4785074604081152, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_11_0.h N3F103Dag_013_sub_s4_11_1.h = cell_013_sub_s4_t11 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11
