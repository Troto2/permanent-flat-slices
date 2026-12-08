import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t3 : Poly103 := [(0, 7), (1, 49), (16, 100), (1099511627776, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_3_0.h N3F103Dag_013_sub_s4_3_1.h = cell_013_sub_s4_t3 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3
