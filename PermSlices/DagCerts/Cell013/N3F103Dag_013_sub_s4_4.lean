import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t4 : Poly103 := [(0, 6), (1, 69), (16, 88), (281474976710656, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_4_0.h N3F103Dag_013_sub_s4_4_1.h = cell_013_sub_s4_t4 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4
