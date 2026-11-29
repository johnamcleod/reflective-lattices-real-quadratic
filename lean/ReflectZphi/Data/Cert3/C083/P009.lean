import ReflectZphi.Data.Cert3.C083.Base

namespace ReflectZphi.Data.Cert3.C083

open ReflectZphi ReflectZphi.Lattice ReflectZphi.PolyEnum ReflectZphi.RootNorms
  ReflectZphi.Enum ReflectZphi.Cells ReflectZphi.Check ReflectZphi.Split
  ReflectZphi.FastLeaf ReflectZphi.Sublat

theorem ld_okd7_6 : ldCheck G d7_6.U d7_6.ms ldd7_6 = true := by decide +kernel
theorem pre_okd7_6 : subPre G cell7 d7_6 = true := by decide +kernel
theorem subd7_6_0 : subd7_6 [-1] = true := by decide +kernel
theorem subd7_6_1 : subd7_6 [0] = true := by decide +kernel
theorem subd7_6_2 : subd7_6 [1] = true := by decide +kernel
theorem sbd7_6_0 : ∀ q ∈ blkd7_6_0, subd7_6 q = true := by
  unfold blkd7_6_0
  exact List.forall_mem_cons.2 ⟨subd7_6_0, List.forall_mem_cons.2 ⟨subd7_6_1, List.forall_mem_cons.2 ⟨subd7_6_2, List.forall_mem_nil _⟩⟩⟩
theorem ld_okd7_7 : ldCheck G d7_7.U d7_7.ms ldd7_7 = true := by decide +kernel
theorem pre_okd7_7 : subPre G cell7 d7_7 = true := by decide +kernel
theorem subd7_7_0 : subd7_7 [-5] = true := by decide +kernel
theorem subd7_7_1 : subd7_7 [-4, -5] = true := by decide +kernel
theorem subd7_7_2 : subd7_7 [-4, -4] = true := by decide +kernel
theorem subd7_7_3 : subd7_7 [-4, -3] = true := by decide +kernel
theorem subd7_7_4 : subd7_7 [-4, -2] = true := by decide +kernel
theorem subd7_7_5 : subd7_7 [-4, -1] = true := by decide +kernel
theorem subd7_7_6 : subd7_7 [-4, 0] = true := by decide +kernel
theorem subd7_7_7 : subd7_7 [-4, 1] = true := by decide +kernel
theorem subd7_7_8 : subd7_7 [-4, 2] = true := by decide +kernel
theorem subd7_7_9 : subd7_7 [-4, 3] = true := by decide +kernel
theorem subd7_7_10 : subd7_7 [-4, 4] = true := by decide +kernel
theorem subd7_7_11 : subd7_7 [-3, -6] = true := by decide +kernel
theorem subd7_7_12 : subd7_7 [-3, -5] = true := by decide +kernel
theorem subd7_7_13 : subd7_7 [-3, -4] = true := by decide +kernel
theorem subd7_7_14 : subd7_7 [-3, -3] = true := by decide +kernel
theorem subd7_7_15 : subd7_7 [-3, -2] = true := by decide +kernel
theorem subd7_7_16 : subd7_7 [-3, -1] = true := by decide +kernel
theorem subd7_7_17 : subd7_7 [-3, 0] = true := by decide +kernel
theorem subd7_7_18 : subd7_7 [-3, 1] = true := by decide +kernel
theorem subd7_7_19 : subd7_7 [-3, 2] = true := by decide +kernel
theorem subd7_7_20 : subd7_7 [-3, 3] = true := by decide +kernel
theorem subd7_7_21 : subd7_7 [-3, 4] = true := by decide +kernel
theorem subd7_7_22 : subd7_7 [-3, 5] = true := by decide +kernel
theorem subd7_7_23 : subd7_7 [-2, -6] = true := by decide +kernel
theorem subd7_7_24 : subd7_7 [-2, -5] = true := by decide +kernel
theorem subd7_7_25 : subd7_7 [-2, -4] = true := by decide +kernel
theorem subd7_7_26 : subd7_7 [-2, -3] = true := by decide +kernel
theorem subd7_7_27 : subd7_7 [-2, -2] = true := by decide +kernel
theorem subd7_7_28 : subd7_7 [-2, -1, -7] = true := by decide +kernel
theorem subd7_7_29 : subd7_7 [-2, -1, -6] = true := by decide +kernel
theorem subd7_7_30 : subd7_7 [-2, -1, -5] = true := by decide +kernel
theorem subd7_7_31 : subd7_7 [-2, -1, -4] = true := by decide +kernel
theorem sbd7_7_0 : ∀ q ∈ blkd7_7_0, subd7_7 q = true := by
  unfold blkd7_7_0
  exact List.forall_mem_cons.2 ⟨subd7_7_0, List.forall_mem_cons.2 ⟨subd7_7_1, List.forall_mem_cons.2 ⟨subd7_7_2, List.forall_mem_cons.2 ⟨subd7_7_3, List.forall_mem_cons.2 ⟨subd7_7_4, List.forall_mem_cons.2 ⟨subd7_7_5, List.forall_mem_cons.2 ⟨subd7_7_6, List.forall_mem_cons.2 ⟨subd7_7_7, List.forall_mem_cons.2 ⟨subd7_7_8, List.forall_mem_cons.2 ⟨subd7_7_9, List.forall_mem_cons.2 ⟨subd7_7_10, List.forall_mem_cons.2 ⟨subd7_7_11, List.forall_mem_cons.2 ⟨subd7_7_12, List.forall_mem_cons.2 ⟨subd7_7_13, List.forall_mem_cons.2 ⟨subd7_7_14, List.forall_mem_cons.2 ⟨subd7_7_15, List.forall_mem_cons.2 ⟨subd7_7_16, List.forall_mem_cons.2 ⟨subd7_7_17, List.forall_mem_cons.2 ⟨subd7_7_18, List.forall_mem_cons.2 ⟨subd7_7_19, List.forall_mem_cons.2 ⟨subd7_7_20, List.forall_mem_cons.2 ⟨subd7_7_21, List.forall_mem_cons.2 ⟨subd7_7_22, List.forall_mem_cons.2 ⟨subd7_7_23, List.forall_mem_cons.2 ⟨subd7_7_24, List.forall_mem_cons.2 ⟨subd7_7_25, List.forall_mem_cons.2 ⟨subd7_7_26, List.forall_mem_cons.2 ⟨subd7_7_27, List.forall_mem_cons.2 ⟨subd7_7_28, List.forall_mem_cons.2 ⟨subd7_7_29, List.forall_mem_cons.2 ⟨subd7_7_30, List.forall_mem_cons.2 ⟨subd7_7_31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_32 : subd7_7 [-2, -1, -3] = true := by decide +kernel
theorem subd7_7_33 : subd7_7 [-2, -1, -2] = true := by decide +kernel
theorem subd7_7_34 : subd7_7 [-2, -1, -1] = true := by decide +kernel
theorem subd7_7_35 : subd7_7 [-2, -1, 0] = true := by decide +kernel
theorem subd7_7_36 : subd7_7 [-2, -1, 1] = true := by decide +kernel
theorem subd7_7_37 : subd7_7 [-2, -1, 2] = true := by decide +kernel
theorem subd7_7_38 : subd7_7 [-2, -1, 3] = true := by decide +kernel
theorem subd7_7_39 : subd7_7 [-2, -1, 4] = true := by decide +kernel
theorem subd7_7_40 : subd7_7 [-2, -1, 5] = true := by decide +kernel
theorem subd7_7_41 : subd7_7 [-2, -1, 6] = true := by decide +kernel
theorem subd7_7_42 : subd7_7 [-2, -1, 7] = true := by decide +kernel
theorem subd7_7_43 : subd7_7 [-2, -1, 8] = true := by decide +kernel
theorem subd7_7_44 : subd7_7 [-2, 0, -7] = true := by decide +kernel
theorem subd7_7_45 : subd7_7 [-2, 0, -6] = true := by decide +kernel
theorem subd7_7_46 : subd7_7 [-2, 0, -5] = true := by decide +kernel
theorem subd7_7_47 : subd7_7 [-2, 0, -4] = true := by decide +kernel
theorem subd7_7_48 : subd7_7 [-2, 0, -3] = true := by decide +kernel
theorem subd7_7_49 : subd7_7 [-2, 0, -2] = true := by decide +kernel
theorem subd7_7_50 : subd7_7 [-2, 0, -1] = true := by decide +kernel
theorem subd7_7_51 : subd7_7 [-2, 0, 0] = true := by decide +kernel
theorem subd7_7_52 : subd7_7 [-2, 0, 1] = true := by decide +kernel
theorem subd7_7_53 : subd7_7 [-2, 0, 2] = true := by decide +kernel
theorem subd7_7_54 : subd7_7 [-2, 0, 3] = true := by decide +kernel
theorem subd7_7_55 : subd7_7 [-2, 0, 4] = true := by decide +kernel
theorem subd7_7_56 : subd7_7 [-2, 0, 5] = true := by decide +kernel
theorem subd7_7_57 : subd7_7 [-2, 0, 6] = true := by decide +kernel
theorem subd7_7_58 : subd7_7 [-2, 0, 7] = true := by decide +kernel
theorem subd7_7_59 : subd7_7 [-2, 0, 8] = true := by decide +kernel
theorem subd7_7_60 : subd7_7 [-2, 1, -8] = true := by decide +kernel
theorem subd7_7_61 : subd7_7 [-2, 1, -7] = true := by decide +kernel
theorem subd7_7_62 : subd7_7 [-2, 1, -6] = true := by decide +kernel
theorem subd7_7_63 : subd7_7 [-2, 1, -5] = true := by decide +kernel
theorem sbd7_7_1 : ∀ q ∈ blkd7_7_1, subd7_7 q = true := by
  unfold blkd7_7_1
  exact List.forall_mem_cons.2 ⟨subd7_7_32, List.forall_mem_cons.2 ⟨subd7_7_33, List.forall_mem_cons.2 ⟨subd7_7_34, List.forall_mem_cons.2 ⟨subd7_7_35, List.forall_mem_cons.2 ⟨subd7_7_36, List.forall_mem_cons.2 ⟨subd7_7_37, List.forall_mem_cons.2 ⟨subd7_7_38, List.forall_mem_cons.2 ⟨subd7_7_39, List.forall_mem_cons.2 ⟨subd7_7_40, List.forall_mem_cons.2 ⟨subd7_7_41, List.forall_mem_cons.2 ⟨subd7_7_42, List.forall_mem_cons.2 ⟨subd7_7_43, List.forall_mem_cons.2 ⟨subd7_7_44, List.forall_mem_cons.2 ⟨subd7_7_45, List.forall_mem_cons.2 ⟨subd7_7_46, List.forall_mem_cons.2 ⟨subd7_7_47, List.forall_mem_cons.2 ⟨subd7_7_48, List.forall_mem_cons.2 ⟨subd7_7_49, List.forall_mem_cons.2 ⟨subd7_7_50, List.forall_mem_cons.2 ⟨subd7_7_51, List.forall_mem_cons.2 ⟨subd7_7_52, List.forall_mem_cons.2 ⟨subd7_7_53, List.forall_mem_cons.2 ⟨subd7_7_54, List.forall_mem_cons.2 ⟨subd7_7_55, List.forall_mem_cons.2 ⟨subd7_7_56, List.forall_mem_cons.2 ⟨subd7_7_57, List.forall_mem_cons.2 ⟨subd7_7_58, List.forall_mem_cons.2 ⟨subd7_7_59, List.forall_mem_cons.2 ⟨subd7_7_60, List.forall_mem_cons.2 ⟨subd7_7_61, List.forall_mem_cons.2 ⟨subd7_7_62, List.forall_mem_cons.2 ⟨subd7_7_63, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_64 : subd7_7 [-2, 1, -4] = true := by decide +kernel
theorem subd7_7_65 : subd7_7 [-2, 1, -3] = true := by decide +kernel
theorem subd7_7_66 : subd7_7 [-2, 1, -2] = true := by decide +kernel
theorem subd7_7_67 : subd7_7 [-2, 1, -1] = true := by decide +kernel
theorem subd7_7_68 : subd7_7 [-2, 1, 0] = true := by decide +kernel
theorem subd7_7_69 : subd7_7 [-2, 1, 1] = true := by decide +kernel
theorem subd7_7_70 : subd7_7 [-2, 1, 2] = true := by decide +kernel
theorem subd7_7_71 : subd7_7 [-2, 1, 3] = true := by decide +kernel
theorem subd7_7_72 : subd7_7 [-2, 1, 4] = true := by decide +kernel
theorem subd7_7_73 : subd7_7 [-2, 1, 5] = true := by decide +kernel
theorem subd7_7_74 : subd7_7 [-2, 1, 6] = true := by decide +kernel
theorem subd7_7_75 : subd7_7 [-2, 1, 7] = true := by decide +kernel
theorem subd7_7_76 : subd7_7 [-2, 2] = true := by decide +kernel
theorem subd7_7_77 : subd7_7 [-2, 3] = true := by decide +kernel
theorem subd7_7_78 : subd7_7 [-2, 4] = true := by decide +kernel
theorem subd7_7_79 : subd7_7 [-2, 5] = true := by decide +kernel
theorem subd7_7_80 : subd7_7 [-1, -7] = true := by decide +kernel
theorem subd7_7_81 : subd7_7 [-1, -6] = true := by decide +kernel
theorem subd7_7_82 : subd7_7 [-1, -5] = true := by decide +kernel
theorem subd7_7_83 : subd7_7 [-1, -4] = true := by decide +kernel
theorem subd7_7_84 : subd7_7 [-1, -3] = true := by decide +kernel
theorem subd7_7_85 : subd7_7 [-1, -2, -7] = true := by decide +kernel
theorem subd7_7_86 : subd7_7 [-1, -2, -6] = true := by decide +kernel
theorem subd7_7_87 : subd7_7 [-1, -2, -5] = true := by decide +kernel
theorem subd7_7_88 : subd7_7 [-1, -2, -4] = true := by decide +kernel
theorem subd7_7_89 : subd7_7 [-1, -2, -3] = true := by decide +kernel
theorem subd7_7_90 : subd7_7 [-1, -2, -2] = true := by decide +kernel
theorem subd7_7_91 : subd7_7 [-1, -2, -1] = true := by decide +kernel
theorem subd7_7_92 : subd7_7 [-1, -2, 0] = true := by decide +kernel
theorem subd7_7_93 : subd7_7 [-1, -2, 1] = true := by decide +kernel
theorem subd7_7_94 : subd7_7 [-1, -2, 2] = true := by decide +kernel
theorem subd7_7_95 : subd7_7 [-1, -2, 3] = true := by decide +kernel
theorem sbd7_7_2 : ∀ q ∈ blkd7_7_2, subd7_7 q = true := by
  unfold blkd7_7_2
  exact List.forall_mem_cons.2 ⟨subd7_7_64, List.forall_mem_cons.2 ⟨subd7_7_65, List.forall_mem_cons.2 ⟨subd7_7_66, List.forall_mem_cons.2 ⟨subd7_7_67, List.forall_mem_cons.2 ⟨subd7_7_68, List.forall_mem_cons.2 ⟨subd7_7_69, List.forall_mem_cons.2 ⟨subd7_7_70, List.forall_mem_cons.2 ⟨subd7_7_71, List.forall_mem_cons.2 ⟨subd7_7_72, List.forall_mem_cons.2 ⟨subd7_7_73, List.forall_mem_cons.2 ⟨subd7_7_74, List.forall_mem_cons.2 ⟨subd7_7_75, List.forall_mem_cons.2 ⟨subd7_7_76, List.forall_mem_cons.2 ⟨subd7_7_77, List.forall_mem_cons.2 ⟨subd7_7_78, List.forall_mem_cons.2 ⟨subd7_7_79, List.forall_mem_cons.2 ⟨subd7_7_80, List.forall_mem_cons.2 ⟨subd7_7_81, List.forall_mem_cons.2 ⟨subd7_7_82, List.forall_mem_cons.2 ⟨subd7_7_83, List.forall_mem_cons.2 ⟨subd7_7_84, List.forall_mem_cons.2 ⟨subd7_7_85, List.forall_mem_cons.2 ⟨subd7_7_86, List.forall_mem_cons.2 ⟨subd7_7_87, List.forall_mem_cons.2 ⟨subd7_7_88, List.forall_mem_cons.2 ⟨subd7_7_89, List.forall_mem_cons.2 ⟨subd7_7_90, List.forall_mem_cons.2 ⟨subd7_7_91, List.forall_mem_cons.2 ⟨subd7_7_92, List.forall_mem_cons.2 ⟨subd7_7_93, List.forall_mem_cons.2 ⟨subd7_7_94, List.forall_mem_cons.2 ⟨subd7_7_95, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_96 : subd7_7 [-1, -2, 4] = true := by decide +kernel
theorem subd7_7_97 : subd7_7 [-1, -2, 5] = true := by decide +kernel
theorem subd7_7_98 : subd7_7 [-1, -2, 6] = true := by decide +kernel
theorem subd7_7_99 : subd7_7 [-1, -2, 7] = true := by decide +kernel
theorem subd7_7_100 : subd7_7 [-1, -2, 8] = true := by decide +kernel
theorem subd7_7_101 : subd7_7 [-1, -1, -8] = true := by decide +kernel
theorem subd7_7_102 : subd7_7 [-1, -1, -7] = true := by decide +kernel
theorem subd7_7_103 : subd7_7 [-1, -1, -6] = true := by decide +kernel
theorem subd7_7_104 : subd7_7 [-1, -1, -5] = true := by decide +kernel
theorem subd7_7_105 : subd7_7 [-1, -1, -4] = true := by decide +kernel
theorem subd7_7_106 : subd7_7 [-1, -1, -3] = true := by decide +kernel
theorem subd7_7_107 : subd7_7 [-1, -1, -2] = true := by decide +kernel
theorem subd7_7_108 : subd7_7 [-1, -1, -1] = true := by decide +kernel
theorem subd7_7_109 : subd7_7 [-1, -1, 0] = true := by decide +kernel
theorem subd7_7_110 : subd7_7 [-1, -1, 1] = true := by decide +kernel
theorem subd7_7_111 : subd7_7 [-1, -1, 2] = true := by decide +kernel
theorem subd7_7_112 : subd7_7 [-1, -1, 3] = true := by decide +kernel
theorem subd7_7_113 : subd7_7 [-1, -1, 4] = true := by decide +kernel
theorem subd7_7_114 : subd7_7 [-1, -1, 5] = true := by decide +kernel
theorem subd7_7_115 : subd7_7 [-1, -1, 6] = true := by decide +kernel
theorem subd7_7_116 : subd7_7 [-1, -1, 7] = true := by decide +kernel
theorem subd7_7_117 : subd7_7 [-1, -1, 8] = true := by decide +kernel
theorem subd7_7_118 : subd7_7 [-1, 0, -8] = true := by decide +kernel
theorem subd7_7_119 : subd7_7 [-1, 0, -7] = true := by decide +kernel
theorem subd7_7_120 : subd7_7 [-1, 0, -6] = true := by decide +kernel
theorem subd7_7_121 : subd7_7 [-1, 0, -5] = true := by decide +kernel
theorem subd7_7_122 : subd7_7 [-1, 0, -4] = true := by decide +kernel
theorem subd7_7_123 : subd7_7 [-1, 0, -3] = true := by decide +kernel
theorem subd7_7_124 : subd7_7 [-1, 0, -2] = true := by decide +kernel
theorem subd7_7_125 : subd7_7 [-1, 0, -1] = true := by decide +kernel
theorem subd7_7_126 : subd7_7 [-1, 0, 0] = true := by decide +kernel
theorem subd7_7_127 : subd7_7 [-1, 0, 1] = true := by decide +kernel
theorem sbd7_7_3 : ∀ q ∈ blkd7_7_3, subd7_7 q = true := by
  unfold blkd7_7_3
  exact List.forall_mem_cons.2 ⟨subd7_7_96, List.forall_mem_cons.2 ⟨subd7_7_97, List.forall_mem_cons.2 ⟨subd7_7_98, List.forall_mem_cons.2 ⟨subd7_7_99, List.forall_mem_cons.2 ⟨subd7_7_100, List.forall_mem_cons.2 ⟨subd7_7_101, List.forall_mem_cons.2 ⟨subd7_7_102, List.forall_mem_cons.2 ⟨subd7_7_103, List.forall_mem_cons.2 ⟨subd7_7_104, List.forall_mem_cons.2 ⟨subd7_7_105, List.forall_mem_cons.2 ⟨subd7_7_106, List.forall_mem_cons.2 ⟨subd7_7_107, List.forall_mem_cons.2 ⟨subd7_7_108, List.forall_mem_cons.2 ⟨subd7_7_109, List.forall_mem_cons.2 ⟨subd7_7_110, List.forall_mem_cons.2 ⟨subd7_7_111, List.forall_mem_cons.2 ⟨subd7_7_112, List.forall_mem_cons.2 ⟨subd7_7_113, List.forall_mem_cons.2 ⟨subd7_7_114, List.forall_mem_cons.2 ⟨subd7_7_115, List.forall_mem_cons.2 ⟨subd7_7_116, List.forall_mem_cons.2 ⟨subd7_7_117, List.forall_mem_cons.2 ⟨subd7_7_118, List.forall_mem_cons.2 ⟨subd7_7_119, List.forall_mem_cons.2 ⟨subd7_7_120, List.forall_mem_cons.2 ⟨subd7_7_121, List.forall_mem_cons.2 ⟨subd7_7_122, List.forall_mem_cons.2 ⟨subd7_7_123, List.forall_mem_cons.2 ⟨subd7_7_124, List.forall_mem_cons.2 ⟨subd7_7_125, List.forall_mem_cons.2 ⟨subd7_7_126, List.forall_mem_cons.2 ⟨subd7_7_127, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_128 : subd7_7 [-1, 0, 2] = true := by decide +kernel
theorem subd7_7_129 : subd7_7 [-1, 0, 3] = true := by decide +kernel
theorem subd7_7_130 : subd7_7 [-1, 0, 4] = true := by decide +kernel
theorem subd7_7_131 : subd7_7 [-1, 0, 5] = true := by decide +kernel
theorem subd7_7_132 : subd7_7 [-1, 0, 6] = true := by decide +kernel
theorem subd7_7_133 : subd7_7 [-1, 0, 7] = true := by decide +kernel
theorem subd7_7_134 : subd7_7 [-1, 0, 8] = true := by decide +kernel
theorem subd7_7_135 : subd7_7 [-1, 1, -9] = true := by decide +kernel
theorem subd7_7_136 : subd7_7 [-1, 1, -8] = true := by decide +kernel
theorem subd7_7_137 : subd7_7 [-1, 1, -7] = true := by decide +kernel
theorem subd7_7_138 : subd7_7 [-1, 1, -6] = true := by decide +kernel
theorem subd7_7_139 : subd7_7 [-1, 1, -5] = true := by decide +kernel
theorem subd7_7_140 : subd7_7 [-1, 1, -4] = true := by decide +kernel
theorem subd7_7_141 : subd7_7 [-1, 1, -3] = true := by decide +kernel
theorem subd7_7_142 : subd7_7 [-1, 1, -2] = true := by decide +kernel
theorem subd7_7_143 : subd7_7 [-1, 1, -1] = true := by decide +kernel
theorem subd7_7_144 : subd7_7 [-1, 1, 0] = true := by decide +kernel
theorem subd7_7_145 : subd7_7 [-1, 1, 1] = true := by decide +kernel
theorem subd7_7_146 : subd7_7 [-1, 1, 2] = true := by decide +kernel
theorem subd7_7_147 : subd7_7 [-1, 1, 3] = true := by decide +kernel
theorem subd7_7_148 : subd7_7 [-1, 1, 4] = true := by decide +kernel
theorem subd7_7_149 : subd7_7 [-1, 1, 5] = true := by decide +kernel
theorem subd7_7_150 : subd7_7 [-1, 1, 6] = true := by decide +kernel
theorem subd7_7_151 : subd7_7 [-1, 1, 7] = true := by decide +kernel
theorem subd7_7_152 : subd7_7 [-1, 2, -9] = true := by decide +kernel
theorem subd7_7_153 : subd7_7 [-1, 2, -8] = true := by decide +kernel
theorem subd7_7_154 : subd7_7 [-1, 2, -7] = true := by decide +kernel
theorem subd7_7_155 : subd7_7 [-1, 2, -6] = true := by decide +kernel
theorem subd7_7_156 : subd7_7 [-1, 2, -5] = true := by decide +kernel
theorem subd7_7_157 : subd7_7 [-1, 2, -4] = true := by decide +kernel
theorem subd7_7_158 : subd7_7 [-1, 2, -3] = true := by decide +kernel
theorem subd7_7_159 : subd7_7 [-1, 2, -2] = true := by decide +kernel
theorem sbd7_7_4 : ∀ q ∈ blkd7_7_4, subd7_7 q = true := by
  unfold blkd7_7_4
  exact List.forall_mem_cons.2 ⟨subd7_7_128, List.forall_mem_cons.2 ⟨subd7_7_129, List.forall_mem_cons.2 ⟨subd7_7_130, List.forall_mem_cons.2 ⟨subd7_7_131, List.forall_mem_cons.2 ⟨subd7_7_132, List.forall_mem_cons.2 ⟨subd7_7_133, List.forall_mem_cons.2 ⟨subd7_7_134, List.forall_mem_cons.2 ⟨subd7_7_135, List.forall_mem_cons.2 ⟨subd7_7_136, List.forall_mem_cons.2 ⟨subd7_7_137, List.forall_mem_cons.2 ⟨subd7_7_138, List.forall_mem_cons.2 ⟨subd7_7_139, List.forall_mem_cons.2 ⟨subd7_7_140, List.forall_mem_cons.2 ⟨subd7_7_141, List.forall_mem_cons.2 ⟨subd7_7_142, List.forall_mem_cons.2 ⟨subd7_7_143, List.forall_mem_cons.2 ⟨subd7_7_144, List.forall_mem_cons.2 ⟨subd7_7_145, List.forall_mem_cons.2 ⟨subd7_7_146, List.forall_mem_cons.2 ⟨subd7_7_147, List.forall_mem_cons.2 ⟨subd7_7_148, List.forall_mem_cons.2 ⟨subd7_7_149, List.forall_mem_cons.2 ⟨subd7_7_150, List.forall_mem_cons.2 ⟨subd7_7_151, List.forall_mem_cons.2 ⟨subd7_7_152, List.forall_mem_cons.2 ⟨subd7_7_153, List.forall_mem_cons.2 ⟨subd7_7_154, List.forall_mem_cons.2 ⟨subd7_7_155, List.forall_mem_cons.2 ⟨subd7_7_156, List.forall_mem_cons.2 ⟨subd7_7_157, List.forall_mem_cons.2 ⟨subd7_7_158, List.forall_mem_cons.2 ⟨subd7_7_159, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_160 : subd7_7 [-1, 2, -1] = true := by decide +kernel
theorem subd7_7_161 : subd7_7 [-1, 2, 0] = true := by decide +kernel
theorem subd7_7_162 : subd7_7 [-1, 2, 1] = true := by decide +kernel
theorem subd7_7_163 : subd7_7 [-1, 2, 2] = true := by decide +kernel
theorem subd7_7_164 : subd7_7 [-1, 2, 3] = true := by decide +kernel
theorem subd7_7_165 : subd7_7 [-1, 2, 4] = true := by decide +kernel
theorem subd7_7_166 : subd7_7 [-1, 2, 5] = true := by decide +kernel
theorem subd7_7_167 : subd7_7 [-1, 2, 6] = true := by decide +kernel
theorem subd7_7_168 : subd7_7 [-1, 2, 7] = true := by decide +kernel
theorem subd7_7_169 : subd7_7 [-1, 3] = true := by decide +kernel
theorem subd7_7_170 : subd7_7 [-1, 4] = true := by decide +kernel
theorem subd7_7_171 : subd7_7 [-1, 5] = true := by decide +kernel
theorem subd7_7_172 : subd7_7 [-1, 6] = true := by decide +kernel
theorem subd7_7_173 : subd7_7 [0, -7] = true := by decide +kernel
theorem subd7_7_174 : subd7_7 [0, -6] = true := by decide +kernel
theorem subd7_7_175 : subd7_7 [0, -5] = true := by decide +kernel
theorem subd7_7_176 : subd7_7 [0, -4] = true := by decide +kernel
theorem subd7_7_177 : subd7_7 [0, -3] = true := by decide +kernel
theorem subd7_7_178 : subd7_7 [0, -2, -7] = true := by decide +kernel
theorem subd7_7_179 : subd7_7 [0, -2, -6] = true := by decide +kernel
theorem subd7_7_180 : subd7_7 [0, -2, -5] = true := by decide +kernel
theorem subd7_7_181 : subd7_7 [0, -2, -4] = true := by decide +kernel
theorem subd7_7_182 : subd7_7 [0, -2, -3] = true := by decide +kernel
theorem subd7_7_183 : subd7_7 [0, -2, -2] = true := by decide +kernel
theorem subd7_7_184 : subd7_7 [0, -2, -1] = true := by decide +kernel
theorem subd7_7_185 : subd7_7 [0, -2, 0] = true := by decide +kernel
theorem subd7_7_186 : subd7_7 [0, -2, 1] = true := by decide +kernel
theorem subd7_7_187 : subd7_7 [0, -2, 2] = true := by decide +kernel
theorem subd7_7_188 : subd7_7 [0, -2, 3] = true := by decide +kernel
theorem subd7_7_189 : subd7_7 [0, -2, 4] = true := by decide +kernel
theorem subd7_7_190 : subd7_7 [0, -2, 5] = true := by decide +kernel
theorem subd7_7_191 : subd7_7 [0, -2, 6] = true := by decide +kernel
theorem sbd7_7_5 : ∀ q ∈ blkd7_7_5, subd7_7 q = true := by
  unfold blkd7_7_5
  exact List.forall_mem_cons.2 ⟨subd7_7_160, List.forall_mem_cons.2 ⟨subd7_7_161, List.forall_mem_cons.2 ⟨subd7_7_162, List.forall_mem_cons.2 ⟨subd7_7_163, List.forall_mem_cons.2 ⟨subd7_7_164, List.forall_mem_cons.2 ⟨subd7_7_165, List.forall_mem_cons.2 ⟨subd7_7_166, List.forall_mem_cons.2 ⟨subd7_7_167, List.forall_mem_cons.2 ⟨subd7_7_168, List.forall_mem_cons.2 ⟨subd7_7_169, List.forall_mem_cons.2 ⟨subd7_7_170, List.forall_mem_cons.2 ⟨subd7_7_171, List.forall_mem_cons.2 ⟨subd7_7_172, List.forall_mem_cons.2 ⟨subd7_7_173, List.forall_mem_cons.2 ⟨subd7_7_174, List.forall_mem_cons.2 ⟨subd7_7_175, List.forall_mem_cons.2 ⟨subd7_7_176, List.forall_mem_cons.2 ⟨subd7_7_177, List.forall_mem_cons.2 ⟨subd7_7_178, List.forall_mem_cons.2 ⟨subd7_7_179, List.forall_mem_cons.2 ⟨subd7_7_180, List.forall_mem_cons.2 ⟨subd7_7_181, List.forall_mem_cons.2 ⟨subd7_7_182, List.forall_mem_cons.2 ⟨subd7_7_183, List.forall_mem_cons.2 ⟨subd7_7_184, List.forall_mem_cons.2 ⟨subd7_7_185, List.forall_mem_cons.2 ⟨subd7_7_186, List.forall_mem_cons.2 ⟨subd7_7_187, List.forall_mem_cons.2 ⟨subd7_7_188, List.forall_mem_cons.2 ⟨subd7_7_189, List.forall_mem_cons.2 ⟨subd7_7_190, List.forall_mem_cons.2 ⟨subd7_7_191, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_192 : subd7_7 [0, -2, 7] = true := by decide +kernel
theorem subd7_7_193 : subd7_7 [0, -2, 8] = true := by decide +kernel
theorem subd7_7_194 : subd7_7 [0, -1, -8] = true := by decide +kernel
theorem subd7_7_195 : subd7_7 [0, -1, -7] = true := by decide +kernel
theorem subd7_7_196 : subd7_7 [0, -1, -6] = true := by decide +kernel
theorem subd7_7_197 : subd7_7 [0, -1, -5] = true := by decide +kernel
theorem subd7_7_198 : subd7_7 [0, -1, -4] = true := by decide +kernel
theorem subd7_7_199 : subd7_7 [0, -1, -3] = true := by decide +kernel
theorem subd7_7_200 : subd7_7 [0, -1, -2] = true := by decide +kernel
theorem subd7_7_201 : subd7_7 [0, -1, -1] = true := by decide +kernel
theorem subd7_7_202 : subd7_7 [0, -1, 0] = true := by decide +kernel
theorem subd7_7_203 : subd7_7 [0, -1, 1] = true := by decide +kernel
theorem subd7_7_204 : subd7_7 [0, -1, 2] = true := by decide +kernel
theorem subd7_7_205 : subd7_7 [0, -1, 3] = true := by decide +kernel
theorem subd7_7_206 : subd7_7 [0, -1, 4] = true := by decide +kernel
theorem subd7_7_207 : subd7_7 [0, -1, 5] = true := by decide +kernel
theorem subd7_7_208 : subd7_7 [0, -1, 6] = true := by decide +kernel
theorem subd7_7_209 : subd7_7 [0, -1, 7] = true := by decide +kernel
theorem subd7_7_210 : subd7_7 [0, -1, 8] = true := by decide +kernel
theorem subd7_7_211 : subd7_7 [0, 0, -9] = true := by decide +kernel
theorem subd7_7_212 : subd7_7 [0, 0, -8] = true := by decide +kernel
theorem subd7_7_213 : subd7_7 [0, 0, -7] = true := by decide +kernel
theorem subd7_7_214 : subd7_7 [0, 0, -6] = true := by decide +kernel
theorem subd7_7_215 : subd7_7 [0, 0, -5] = true := by decide +kernel
theorem subd7_7_216 : subd7_7 [0, 0, -4] = true := by decide +kernel
theorem subd7_7_217 : subd7_7 [0, 0, -3] = true := by decide +kernel
theorem subd7_7_218 : subd7_7 [0, 0, -2] = true := by decide +kernel
theorem subd7_7_219 : subd7_7 [0, 0, -1] = true := by decide +kernel
theorem subd7_7_220 : subd7_7 [0, 0, 0] = true := by decide +kernel
theorem subd7_7_221 : subd7_7 [0, 0, 1] = true := by decide +kernel
theorem subd7_7_222 : subd7_7 [0, 0, 2] = true := by decide +kernel
theorem subd7_7_223 : subd7_7 [0, 0, 3] = true := by decide +kernel
theorem sbd7_7_6 : ∀ q ∈ blkd7_7_6, subd7_7 q = true := by
  unfold blkd7_7_6
  exact List.forall_mem_cons.2 ⟨subd7_7_192, List.forall_mem_cons.2 ⟨subd7_7_193, List.forall_mem_cons.2 ⟨subd7_7_194, List.forall_mem_cons.2 ⟨subd7_7_195, List.forall_mem_cons.2 ⟨subd7_7_196, List.forall_mem_cons.2 ⟨subd7_7_197, List.forall_mem_cons.2 ⟨subd7_7_198, List.forall_mem_cons.2 ⟨subd7_7_199, List.forall_mem_cons.2 ⟨subd7_7_200, List.forall_mem_cons.2 ⟨subd7_7_201, List.forall_mem_cons.2 ⟨subd7_7_202, List.forall_mem_cons.2 ⟨subd7_7_203, List.forall_mem_cons.2 ⟨subd7_7_204, List.forall_mem_cons.2 ⟨subd7_7_205, List.forall_mem_cons.2 ⟨subd7_7_206, List.forall_mem_cons.2 ⟨subd7_7_207, List.forall_mem_cons.2 ⟨subd7_7_208, List.forall_mem_cons.2 ⟨subd7_7_209, List.forall_mem_cons.2 ⟨subd7_7_210, List.forall_mem_cons.2 ⟨subd7_7_211, List.forall_mem_cons.2 ⟨subd7_7_212, List.forall_mem_cons.2 ⟨subd7_7_213, List.forall_mem_cons.2 ⟨subd7_7_214, List.forall_mem_cons.2 ⟨subd7_7_215, List.forall_mem_cons.2 ⟨subd7_7_216, List.forall_mem_cons.2 ⟨subd7_7_217, List.forall_mem_cons.2 ⟨subd7_7_218, List.forall_mem_cons.2 ⟨subd7_7_219, List.forall_mem_cons.2 ⟨subd7_7_220, List.forall_mem_cons.2 ⟨subd7_7_221, List.forall_mem_cons.2 ⟨subd7_7_222, List.forall_mem_cons.2 ⟨subd7_7_223, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subd7_7_224 : subd7_7 [0, 0, 4] = true := by decide +kernel
theorem subd7_7_225 : subd7_7 [0, 0, 5] = true := by decide +kernel
theorem subd7_7_226 : subd7_7 [0, 0, 6] = true := by decide +kernel
theorem subd7_7_227 : subd7_7 [0, 0, 7] = true := by decide +kernel
theorem subd7_7_228 : subd7_7 [0, 0, 8] = true := by decide +kernel
theorem subd7_7_229 : subd7_7 [0, 1, -9] = true := by decide +kernel
theorem subd7_7_230 : subd7_7 [0, 1, -8] = true := by decide +kernel
theorem subd7_7_231 : subd7_7 [0, 1, -7] = true := by decide +kernel
theorem subd7_7_232 : subd7_7 [0, 1, -6] = true := by decide +kernel
theorem subd7_7_233 : subd7_7 [0, 1, -5] = true := by decide +kernel
theorem subd7_7_234 : subd7_7 [0, 1, -4] = true := by decide +kernel
theorem subd7_7_235 : subd7_7 [0, 1, -3] = true := by decide +kernel
theorem subd7_7_236 : subd7_7 [0, 1, -2] = true := by decide +kernel
theorem subd7_7_237 : subd7_7 [0, 1, -1] = true := by decide +kernel
theorem subd7_7_238 : subd7_7 [0, 1, 0] = true := by decide +kernel
theorem subd7_7_239 : subd7_7 [0, 1, 1] = true := by decide +kernel
theorem subd7_7_240 : subd7_7 [0, 1, 2] = true := by decide +kernel
theorem subd7_7_241 : subd7_7 [0, 1, 3] = true := by decide +kernel
theorem subd7_7_242 : subd7_7 [0, 1, 4] = true := by decide +kernel
theorem subd7_7_243 : subd7_7 [0, 1, 5] = true := by decide +kernel
theorem subd7_7_244 : subd7_7 [0, 1, 6] = true := by decide +kernel
theorem subd7_7_245 : subd7_7 [0, 1, 7] = true := by decide +kernel
theorem subd7_7_246 : subd7_7 [0, 2, -9] = true := by decide +kernel
theorem subd7_7_247 : subd7_7 [0, 2, -8] = true := by decide +kernel
theorem subd7_7_248 : subd7_7 [0, 2, -7] = true := by decide +kernel
theorem subd7_7_249 : subd7_7 [0, 2, -6] = true := by decide +kernel
theorem subd7_7_250 : subd7_7 [0, 2, -5] = true := by decide +kernel
theorem subd7_7_251 : subd7_7 [0, 2, -4] = true := by decide +kernel
theorem subd7_7_252 : subd7_7 [0, 2, -3] = true := by decide +kernel
theorem subd7_7_253 : subd7_7 [0, 2, -2] = true := by decide +kernel
theorem subd7_7_254 : subd7_7 [0, 2, -1] = true := by decide +kernel
theorem subd7_7_255 : subd7_7 [0, 2, 0] = true := by decide +kernel
theorem sbd7_7_7 : ∀ q ∈ blkd7_7_7, subd7_7 q = true := by
  unfold blkd7_7_7
  exact List.forall_mem_cons.2 ⟨subd7_7_224, List.forall_mem_cons.2 ⟨subd7_7_225, List.forall_mem_cons.2 ⟨subd7_7_226, List.forall_mem_cons.2 ⟨subd7_7_227, List.forall_mem_cons.2 ⟨subd7_7_228, List.forall_mem_cons.2 ⟨subd7_7_229, List.forall_mem_cons.2 ⟨subd7_7_230, List.forall_mem_cons.2 ⟨subd7_7_231, List.forall_mem_cons.2 ⟨subd7_7_232, List.forall_mem_cons.2 ⟨subd7_7_233, List.forall_mem_cons.2 ⟨subd7_7_234, List.forall_mem_cons.2 ⟨subd7_7_235, List.forall_mem_cons.2 ⟨subd7_7_236, List.forall_mem_cons.2 ⟨subd7_7_237, List.forall_mem_cons.2 ⟨subd7_7_238, List.forall_mem_cons.2 ⟨subd7_7_239, List.forall_mem_cons.2 ⟨subd7_7_240, List.forall_mem_cons.2 ⟨subd7_7_241, List.forall_mem_cons.2 ⟨subd7_7_242, List.forall_mem_cons.2 ⟨subd7_7_243, List.forall_mem_cons.2 ⟨subd7_7_244, List.forall_mem_cons.2 ⟨subd7_7_245, List.forall_mem_cons.2 ⟨subd7_7_246, List.forall_mem_cons.2 ⟨subd7_7_247, List.forall_mem_cons.2 ⟨subd7_7_248, List.forall_mem_cons.2 ⟨subd7_7_249, List.forall_mem_cons.2 ⟨subd7_7_250, List.forall_mem_cons.2 ⟨subd7_7_251, List.forall_mem_cons.2 ⟨subd7_7_252, List.forall_mem_cons.2 ⟨subd7_7_253, List.forall_mem_cons.2 ⟨subd7_7_254, List.forall_mem_cons.2 ⟨subd7_7_255, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end ReflectZphi.Data.Cert3.C083
