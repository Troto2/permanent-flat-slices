import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t1 : Poly103 := [(0, 74), (1, 79), (16, 71), (4294967296, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_1_0.h N3F103Dag_013_sub_s4_1_1.h = cell_013_sub_s4_t1 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1
