import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_0
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_1
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_10
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_11
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_2
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_3
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_4
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_5
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_6
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_7
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_8
import PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s4_9

namespace PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s5_0
open PermSlices.N3F103Certificates PermSlices.N3F103DagCore

def cell_013_sub_s5_t0 : Poly103 := [(0, 1)]
def cell_013_sub_s5_c0_fs : List Poly103 := [N3F103Dag_013_sub_s4_0.cell_013_sub_s4_t0, N3F103Dag_013_sub_s4_1.cell_013_sub_s4_t1, N3F103Dag_013_sub_s4_2.cell_013_sub_s4_t2, N3F103Dag_013_sub_s4_3.cell_013_sub_s4_t3, N3F103Dag_013_sub_s4_4.cell_013_sub_s4_t4, N3F103Dag_013_sub_s4_5.cell_013_sub_s4_t5, N3F103Dag_013_sub_s4_6.cell_013_sub_s4_t6, N3F103Dag_013_sub_s4_7.cell_013_sub_s4_t7, N3F103Dag_013_sub_s4_8.cell_013_sub_s4_t8, N3F103Dag_013_sub_s4_9.cell_013_sub_s4_t9, N3F103Dag_013_sub_s4_10.cell_013_sub_s4_t10, N3F103Dag_013_sub_s4_11.cell_013_sub_s4_t11]
def cell_013_sub_s5_c0_gs : List Poly103 := [[(4294967296, 77), (68719476736, 77)], [(0, 82), (1, 36), (16, 94)], [(0, 82), (1, 36), (16, 94)], [(281474976710656, 83)], [(0, 37), (1, 53), (16, 43), (4503599627370496, 54)], [(0, 88), (1, 85), (16, 89)], [(0, 77)], [(0, 35)], [(0, 26)], [(0, 26)], [(0, 20)], [(0, 49)]]
theorem cell_013_sub_s5_c0_ok : checkPolyComb103 cell_013_sub_s5_c0_fs cell_013_sub_s5_c0_gs cell_013_sub_s5_t0 = true := by decide +kernel

end PermSlices.DagCerts.Cell013.N3F103Dag_013_sub_s5_0
