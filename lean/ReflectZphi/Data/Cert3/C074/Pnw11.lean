import ReflectZphi.Data.Cert3.C074.Base

namespace ReflectZphi.Data.Cert3.C074

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem nw1100 : winRows 3 0 D2 195 1 7821 (1 * 1100) 1 = winCsL.getD 1100 [] := by decide +kernel
theorem nw1101 : winRows 3 0 D2 195 1 7821 (1 * 1101) 1 = winCsL.getD 1101 [] := by decide +kernel
theorem nw1102 : winRows 3 0 D2 195 1 7821 (1 * 1102) 1 = winCsL.getD 1102 [] := by decide +kernel
theorem nw1103 : winRows 3 0 D2 195 1 7821 (1 * 1103) 1 = winCsL.getD 1103 [] := by decide +kernel
theorem nw1104 : winRows 3 0 D2 195 1 7821 (1 * 1104) 1 = winCsL.getD 1104 [] := by decide +kernel
theorem nw1105 : winRows 3 0 D2 195 1 7821 (1 * 1105) 1 = winCsL.getD 1105 [] := by decide +kernel
theorem nw1106 : winRows 3 0 D2 195 1 7821 (1 * 1106) 1 = winCsL.getD 1106 [] := by decide +kernel
theorem nw1107 : winRows 3 0 D2 195 1 7821 (1 * 1107) 1 = winCsL.getD 1107 [] := by decide +kernel
theorem nw1108 : winRows 3 0 D2 195 1 7821 (1 * 1108) 1 = winCsL.getD 1108 [] := by decide +kernel
theorem nw1109 : winRows 3 0 D2 195 1 7821 (1 * 1109) 1 = winCsL.getD 1109 [] := by decide +kernel
theorem nw1110 : winRows 3 0 D2 195 1 7821 (1 * 1110) 1 = winCsL.getD 1110 [] := by decide +kernel
theorem nw1111 : winRows 3 0 D2 195 1 7821 (1 * 1111) 1 = winCsL.getD 1111 [] := by decide +kernel
theorem nw1112 : winRows 3 0 D2 195 1 7821 (1 * 1112) 1 = winCsL.getD 1112 [] := by decide +kernel
theorem nw1113 : winRows 3 0 D2 195 1 7821 (1 * 1113) 1 = winCsL.getD 1113 [] := by decide +kernel
theorem nw1114 : winRows 3 0 D2 195 1 7821 (1 * 1114) 1 = winCsL.getD 1114 [] := by decide +kernel
theorem nw1115 : winRows 3 0 D2 195 1 7821 (1 * 1115) 1 = winCsL.getD 1115 [] := by decide +kernel
theorem nw1116 : winRows 3 0 D2 195 1 7821 (1 * 1116) 1 = winCsL.getD 1116 [] := by decide +kernel
theorem nw1117 : winRows 3 0 D2 195 1 7821 (1 * 1117) 1 = winCsL.getD 1117 [] := by decide +kernel
theorem nw1118 : winRows 3 0 D2 195 1 7821 (1 * 1118) 1 = winCsL.getD 1118 [] := by decide +kernel
theorem nw1119 : winRows 3 0 D2 195 1 7821 (1 * 1119) 1 = winCsL.getD 1119 [] := by decide +kernel
theorem nw1120 : winRows 3 0 D2 195 1 7821 (1 * 1120) 1 = winCsL.getD 1120 [] := by decide +kernel
theorem nw1121 : winRows 3 0 D2 195 1 7821 (1 * 1121) 1 = winCsL.getD 1121 [] := by decide +kernel
theorem nw1122 : winRows 3 0 D2 195 1 7821 (1 * 1122) 1 = winCsL.getD 1122 [] := by decide +kernel
theorem nw1123 : winRows 3 0 D2 195 1 7821 (1 * 1123) 1 = winCsL.getD 1123 [] := by decide +kernel
theorem nw1124 : winRows 3 0 D2 195 1 7821 (1 * 1124) 1 = winCsL.getD 1124 [] := by decide +kernel
theorem nw1125 : winRows 3 0 D2 195 1 7821 (1 * 1125) 1 = winCsL.getD 1125 [] := by decide +kernel
theorem nw1126 : winRows 3 0 D2 195 1 7821 (1 * 1126) 1 = winCsL.getD 1126 [] := by decide +kernel
theorem nw1127 : winRows 3 0 D2 195 1 7821 (1 * 1127) 1 = winCsL.getD 1127 [] := by decide +kernel
theorem nw1128 : winRows 3 0 D2 195 1 7821 (1 * 1128) 1 = winCsL.getD 1128 [] := by decide +kernel

theorem nwg11 : ∀ i, 1100 ≤ i → i < 1129 → winRows 3 0 D2 195 1 7821 (1 * i) 1 = winCsL.getD i [] := by
  intro i h1 h2
  interval_cases i
  exacts [nw1100, nw1101, nw1102, nw1103, nw1104, nw1105, nw1106, nw1107, nw1108, nw1109, nw1110, nw1111, nw1112, nw1113, nw1114, nw1115, nw1116, nw1117, nw1118, nw1119, nw1120, nw1121, nw1122, nw1123, nw1124, nw1125, nw1126, nw1127, nw1128]

end ReflectZphi.Data.Cert3.C074
