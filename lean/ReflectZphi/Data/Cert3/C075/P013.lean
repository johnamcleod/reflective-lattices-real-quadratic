import ReflectZphi.Data.Cert3.C075.Base

namespace ReflectZphi.Data.Cert3.C075

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd8_2 : ldCheck G d8_2.U d8_2.ms ldd8_2 = true := by decide +kernel
theorem pre_okd8_2 : subPre G cell8 d8_2 = true := by decide +kernel
theorem subd8_2_0 : subd8_2 [] = true := by decide +kernel
theorem sbd8_2_0 : ∀ q ∈ blkd8_2_0, subd8_2 q = true := by
  unfold blkd8_2_0
  exact List.forall_mem_cons.2 ⟨subd8_2_0, List.forall_mem_nil _⟩
theorem ld_okd8_3 : ldCheck G d8_3.U d8_3.ms ldd8_3 = true := by decide +kernel
theorem pre_okd8_3 : subPre G cell8 d8_3 = true := by decide +kernel
theorem subd8_3_0 : subd8_3 [] = true := by decide +kernel
theorem sbd8_3_0 : ∀ q ∈ blkd8_3_0, subd8_3 q = true := by
  unfold blkd8_3_0
  exact List.forall_mem_cons.2 ⟨subd8_3_0, List.forall_mem_nil _⟩
theorem ld_okd8_4 : ldCheck G d8_4.U d8_4.ms ldd8_4 = true := by decide +kernel
theorem pre_okd8_4 : subPre G cell8 d8_4 = true := by decide +kernel
theorem subd8_4_0 : subd8_4 [] = true := by decide +kernel
theorem sbd8_4_0 : ∀ q ∈ blkd8_4_0, subd8_4 q = true := by
  unfold blkd8_4_0
  exact List.forall_mem_cons.2 ⟨subd8_4_0, List.forall_mem_nil _⟩
theorem ld_okd8_5 : ldCheck G d8_5.U d8_5.ms ldd8_5 = true := by decide +kernel
theorem pre_okd8_5 : subPre G cell8 d8_5 = true := by decide +kernel
theorem subd8_5_0 : subd8_5 [] = true := by decide +kernel
theorem sbd8_5_0 : ∀ q ∈ blkd8_5_0, subd8_5 q = true := by
  unfold blkd8_5_0
  exact List.forall_mem_cons.2 ⟨subd8_5_0, List.forall_mem_nil _⟩
theorem ld_okd8_6 : ldCheck G d8_6.U d8_6.ms ldd8_6 = true := by decide +kernel
theorem pre_okd8_6 : subPre G cell8 d8_6 = true := by decide +kernel
theorem subd8_6_0 : subd8_6 [-3] = true := by decide +kernel
theorem subd8_6_1 : subd8_6 [-2] = true := by decide +kernel
theorem subd8_6_2 : subd8_6 [-1] = true := by decide +kernel
theorem subd8_6_3 : subd8_6 [0, -3] = true := by decide +kernel
theorem subd8_6_4 : subd8_6 [0, -2] = true := by decide +kernel
theorem subd8_6_5 : subd8_6 [0, -1] = true := by decide +kernel
theorem subd8_6_6 : subd8_6 [0, 0] = true := by decide +kernel
theorem subd8_6_7 : subd8_6 [0, 1] = true := by decide +kernel
theorem subd8_6_8 : subd8_6 [0, 2] = true := by decide +kernel
theorem subd8_6_9 : subd8_6 [1] = true := by decide +kernel
theorem subd8_6_10 : subd8_6 [2] = true := by decide +kernel
theorem subd8_6_11 : subd8_6 [3] = true := by decide +kernel
theorem sbd8_6_0 : ∀ q ∈ blkd8_6_0, subd8_6 q = true := by
  unfold blkd8_6_0
  exact List.forall_mem_cons.2 ⟨subd8_6_0, List.forall_mem_cons.2 ⟨subd8_6_1, List.forall_mem_cons.2 ⟨subd8_6_2, List.forall_mem_cons.2 ⟨subd8_6_3, List.forall_mem_cons.2 ⟨subd8_6_4, List.forall_mem_cons.2 ⟨subd8_6_5, List.forall_mem_cons.2 ⟨subd8_6_6, List.forall_mem_cons.2 ⟨subd8_6_7, List.forall_mem_cons.2 ⟨subd8_6_8, List.forall_mem_cons.2 ⟨subd8_6_9, List.forall_mem_cons.2 ⟨subd8_6_10, List.forall_mem_cons.2 ⟨subd8_6_11, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd8_7 : ldCheck G d8_7.U d8_7.ms ldd8_7 = true := by decide +kernel
theorem pre_okd8_7 : subPre G cell8 d8_7 = true := by decide +kernel
theorem subd8_7_0 : subd8_7 [] = true := by decide +kernel
theorem sbd8_7_0 : ∀ q ∈ blkd8_7_0, subd8_7 q = true := by
  unfold blkd8_7_0
  exact List.forall_mem_cons.2 ⟨subd8_7_0, List.forall_mem_nil _⟩
theorem ld_okd8_8 : ldCheck G d8_8.U d8_8.ms ldd8_8 = true := by decide +kernel
theorem pre_okd8_8 : subPre G cell8 d8_8 = true := by decide +kernel
theorem subd8_8_0 : subd8_8 [] = true := by decide +kernel
theorem sbd8_8_0 : ∀ q ∈ blkd8_8_0, subd8_8 q = true := by
  unfold blkd8_8_0
  exact List.forall_mem_cons.2 ⟨subd8_8_0, List.forall_mem_nil _⟩
theorem ld_okd8_9 : ldCheck G d8_9.U d8_9.ms ldd8_9 = true := by decide +kernel
theorem pre_okd8_9 : subPre G cell8 d8_9 = true := by decide +kernel
theorem subd8_9_0 : subd8_9 [-2] = true := by decide +kernel
theorem subd8_9_1 : subd8_9 [-1] = true := by decide +kernel
theorem subd8_9_2 : subd8_9 [0] = true := by decide +kernel
theorem subd8_9_3 : subd8_9 [1] = true := by decide +kernel
theorem subd8_9_4 : subd8_9 [2] = true := by decide +kernel
theorem sbd8_9_0 : ∀ q ∈ blkd8_9_0, subd8_9 q = true := by
  unfold blkd8_9_0
  exact List.forall_mem_cons.2 ⟨subd8_9_0, List.forall_mem_cons.2 ⟨subd8_9_1, List.forall_mem_cons.2 ⟨subd8_9_2, List.forall_mem_cons.2 ⟨subd8_9_3, List.forall_mem_cons.2 ⟨subd8_9_4, List.forall_mem_nil _⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C075
