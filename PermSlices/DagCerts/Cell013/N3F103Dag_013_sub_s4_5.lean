import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t5 : Poly103 := [(0, 35), (1, 14), (16, 34), (4503599627370496, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_5_0.h N3F103Dag_013_sub_s4_5_1.h = cell_013_sub_s4_t5 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5
