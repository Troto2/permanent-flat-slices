import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s3_0

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11_0
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def h : Poly103 := [(4785074604081152, 1)]
def half_fs : List Poly103 := [N3F103Dag_013_sub_s3_0.cell_013_sub_s3_t16]
def half_gs : List Poly103 := [[(0, 1)]]
theorem half_ok : checkPolyComb103 half_fs half_gs h = true := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11_0
