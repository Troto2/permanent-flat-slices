import PermSlices.N3F103Dag_013_sub_s4_8_0
import PermSlices.N3F103Dag_013_sub_s4_8_1

namespace PermSlices.N3F103Dag_013_sub_s4_8
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s4_t8 : Poly103 := [(4311744512, 1)]
theorem join_ok : polyAdd103 N3F103Dag_013_sub_s4_8_0.h N3F103Dag_013_sub_s4_8_1.h = cell_013_sub_s4_t8 := by decide +kernel

end PermSlices.N3F103Dag_013_sub_s4_8
