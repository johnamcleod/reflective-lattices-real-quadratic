import ReflectZphi.Data.Cert3.C085.Base

namespace ReflectZphi.Data.Cert3.C085

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd7_0 : ldCheck G d7_0.U d7_0.ms ldd7_0 = true := by decide +kernel
theorem pre_okd7_0 : subPre G cell7 d7_0 = true := by decide +kernel
theorem subd7_0_0 : subd7_0 [-1] = true := by decide +kernel
theorem subd7_0_1 : subd7_0 [0, -4] = true := by decide +kernel
theorem subd7_0_2 : subd7_0 [0, -3] = true := by decide +kernel
theorem subd7_0_3 : subd7_0 [0, -2] = true := by decide +kernel
theorem subd7_0_4 : subd7_0 [0, -1] = true := by decide +kernel
theorem subd7_0_5 : subd7_0 [0, 0] = true := by decide +kernel
theorem subd7_0_6 : subd7_0 [0, 1] = true := by decide +kernel
theorem subd7_0_7 : subd7_0 [0, 2] = true := by decide +kernel
theorem subd7_0_8 : subd7_0 [0, 3] = true := by decide +kernel
theorem subd7_0_9 : subd7_0 [1] = true := by decide +kernel
theorem sbd7_0_0 : ∀ q ∈ blkd7_0_0, subd7_0 q = true := by
  unfold blkd7_0_0
  exact List.forall_mem_cons.2 ⟨subd7_0_0, List.forall_mem_cons.2 ⟨subd7_0_1, List.forall_mem_cons.2 ⟨subd7_0_2, List.forall_mem_cons.2 ⟨subd7_0_3, List.forall_mem_cons.2 ⟨subd7_0_4, List.forall_mem_cons.2 ⟨subd7_0_5, List.forall_mem_cons.2 ⟨subd7_0_6, List.forall_mem_cons.2 ⟨subd7_0_7, List.forall_mem_cons.2 ⟨subd7_0_8, List.forall_mem_cons.2 ⟨subd7_0_9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd7_1 : ldCheck G d7_1.U d7_1.ms ldd7_1 = true := by decide +kernel
theorem pre_okd7_1 : subPre G cell7 d7_1 = true := by decide +kernel
theorem subd7_1_0 : subd7_1 [] = true := by decide +kernel
theorem sbd7_1_0 : ∀ q ∈ blkd7_1_0, subd7_1 q = true := by
  unfold blkd7_1_0
  exact List.forall_mem_cons.2 ⟨subd7_1_0, List.forall_mem_nil _⟩
theorem ld_okd8_0 : ldCheck G d8_0.U d8_0.ms ldd8_0 = true := by decide +kernel
theorem pre_okd8_0 : subPre G cell8 d8_0 = true := by decide +kernel
theorem subd8_0_0 : subd8_0 [-2] = true := by decide +kernel
theorem subd8_0_1 : subd8_0 [-1, -3] = true := by decide +kernel
theorem subd8_0_2 : subd8_0 [-1, -2] = true := by decide +kernel
theorem subd8_0_3 : subd8_0 [-1, -1] = true := by decide +kernel
theorem subd8_0_4 : subd8_0 [-1, 0] = true := by decide +kernel
theorem subd8_0_5 : subd8_0 [-1, 1] = true := by decide +kernel
theorem subd8_0_6 : subd8_0 [-1, 2] = true := by decide +kernel
theorem subd8_0_7 : subd8_0 [0, -4] = true := by decide +kernel
theorem subd8_0_8 : subd8_0 [0, -3] = true := by decide +kernel
theorem subd8_0_9 : subd8_0 [0, -2] = true := by decide +kernel
theorem subd8_0_10 : subd8_0 [0, -1] = true := by decide +kernel
theorem subd8_0_11 : subd8_0 [0, 0] = true := by decide +kernel
theorem subd8_0_12 : subd8_0 [0, 1] = true := by decide +kernel
theorem subd8_0_13 : subd8_0 [0, 2] = true := by decide +kernel
theorem subd8_0_14 : subd8_0 [0, 3] = true := by decide +kernel
theorem subd8_0_15 : subd8_0 [1, -3] = true := by decide +kernel
theorem subd8_0_16 : subd8_0 [1, -2] = true := by decide +kernel
theorem subd8_0_17 : subd8_0 [1, -1] = true := by decide +kernel
theorem subd8_0_18 : subd8_0 [1, 0] = true := by decide +kernel
theorem subd8_0_19 : subd8_0 [1, 1] = true := by decide +kernel
theorem subd8_0_20 : subd8_0 [1, 2] = true := by decide +kernel
theorem subd8_0_21 : subd8_0 [2] = true := by decide +kernel
theorem sbd8_0_0 : ∀ q ∈ blkd8_0_0, subd8_0 q = true := by
  unfold blkd8_0_0
  exact List.forall_mem_cons.2 ⟨subd8_0_0, List.forall_mem_cons.2 ⟨subd8_0_1, List.forall_mem_cons.2 ⟨subd8_0_2, List.forall_mem_cons.2 ⟨subd8_0_3, List.forall_mem_cons.2 ⟨subd8_0_4, List.forall_mem_cons.2 ⟨subd8_0_5, List.forall_mem_cons.2 ⟨subd8_0_6, List.forall_mem_cons.2 ⟨subd8_0_7, List.forall_mem_cons.2 ⟨subd8_0_8, List.forall_mem_cons.2 ⟨subd8_0_9, List.forall_mem_cons.2 ⟨subd8_0_10, List.forall_mem_cons.2 ⟨subd8_0_11, List.forall_mem_cons.2 ⟨subd8_0_12, List.forall_mem_cons.2 ⟨subd8_0_13, List.forall_mem_cons.2 ⟨subd8_0_14, List.forall_mem_cons.2 ⟨subd8_0_15, List.forall_mem_cons.2 ⟨subd8_0_16, List.forall_mem_cons.2 ⟨subd8_0_17, List.forall_mem_cons.2 ⟨subd8_0_18, List.forall_mem_cons.2 ⟨subd8_0_19, List.forall_mem_cons.2 ⟨subd8_0_20, List.forall_mem_cons.2 ⟨subd8_0_21, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem ld_okd8_1 : ldCheck G d8_1.U d8_1.ms ldd8_1 = true := by decide +kernel
theorem pre_okd8_1 : subPre G cell8 d8_1 = true := by decide +kernel
theorem subd8_1_0 : subd8_1 [-1] = true := by decide +kernel
theorem subd8_1_1 : subd8_1 [0] = true := by decide +kernel
theorem subd8_1_2 : subd8_1 [1] = true := by decide +kernel
theorem sbd8_1_0 : ∀ q ∈ blkd8_1_0, subd8_1 q = true := by
  unfold blkd8_1_0
  exact List.forall_mem_cons.2 ⟨subd8_1_0, List.forall_mem_cons.2 ⟨subd8_1_1, List.forall_mem_cons.2 ⟨subd8_1_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd9_0 : ldCheck G d9_0.U d9_0.ms ldd9_0 = true := by decide +kernel
theorem pre_okd9_0 : subPre G cell9 d9_0 = true := by decide +kernel
theorem subd9_0_0 : subd9_0 [] = true := by decide +kernel
theorem sbd9_0_0 : ∀ q ∈ blkd9_0_0, subd9_0 q = true := by
  unfold blkd9_0_0
  exact List.forall_mem_cons.2 ⟨subd9_0_0, List.forall_mem_nil _⟩
theorem ld_okd9_1 : ldCheck G d9_1.U d9_1.ms ldd9_1 = true := by decide +kernel
theorem pre_okd9_1 : subPre G cell9 d9_1 = true := by decide +kernel
theorem subd9_1_0 : subd9_1 [] = true := by decide +kernel
theorem sbd9_1_0 : ∀ q ∈ blkd9_1_0, subd9_1 q = true := by
  unfold blkd9_1_0
  exact List.forall_mem_cons.2 ⟨subd9_1_0, List.forall_mem_nil _⟩

end ReflectZphi.Data.Cert3.C085
