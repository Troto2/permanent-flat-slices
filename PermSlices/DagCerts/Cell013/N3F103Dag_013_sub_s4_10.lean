import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10_1

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t10 : Poly103 := [(282574488338432, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_10_0.h N3F103Dag_013_sub_s4_10_1.h = cell_013_sub_s4_t10 := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10
