import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t6 : Poly103 := [(0, 52), (1, 81), (2, 1), (16, 58)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_6_0.h N3F103Dag_013_sub_s4_6_1.h = cell_013_sub_s4_t6 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6
