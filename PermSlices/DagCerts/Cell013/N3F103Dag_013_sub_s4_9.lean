import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t9 : Poly103 := [(68736253952, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_9_0.h N3F103Dag_013_sub_s4_9_1.h = cell_013_sub_s4_t9 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9
