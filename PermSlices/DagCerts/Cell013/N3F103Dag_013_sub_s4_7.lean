import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t7 : Poly103 := [(0, 8), (1, 78), (16, 91), (17, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_7_0.h N3F103Dag_013_sub_s4_7_1.h = cell_013_sub_s4_t7 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7
