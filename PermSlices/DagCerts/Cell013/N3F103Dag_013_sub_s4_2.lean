import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t2 : Poly103 := [(0, 91), (1, 36), (16, 102), (68719476736, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_2_0.h N3F103Dag_013_sub_s4_2_1.h = cell_013_sub_s4_t2 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2
