import Owl2Verify.SemWeb.Full.Bfo.Checks

/-!
# BFO 2020: summary of the OWL entailment results

`bfo_core_owl_entailed`: in the OWL interpretation induced by any model of the first-order theory
with the temporalized-relations profile, every logical axiom of `bfo-core.ofn` holds except
the one at position 30, `ObjectPropertyDomain(exists at, entity)`, which is not proved.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

/-- The positions (from 0) of the axioms of `bfo-core.ofn` proved `Entailed`. -/
def provedPositions : List Nat := (List.range 192).filter (· != 30)

theorem provedPositions_length : provedPositions.length = 191 := by decide +kernel

/-- Every axiom of `bfo-core.ofn` except position 30 holds in `owlOf M` for every model `M`
    of the core theory and the temporalized-relations profile. -/
theorem bfo_core_owl_entailed (D : Type) (M : TInterp D) (h : BFO2020T M) :
    ∀ i, i < 192 → i ≠ 30 → (owlAx i).sat (owlOf M) :=
  fun i hi hne => match i, hi, hne with
  | 0, _, _ => owl_0 D M h
  | 1, _, _ => owl_1 D M h
  | 2, _, _ => owl_2 D M h
  | 3, _, _ => owl_3 D M h
  | 4, _, _ => owl_4 D M h
  | 5, _, _ => owl_5 D M h
  | 6, _, _ => owl_6 D M h
  | 7, _, _ => owl_7 D M h
  | 8, _, _ => owl_8 D M h
  | 9, _, _ => owl_9 D M h
  | 10, _, _ => owl_10 D M h
  | 11, _, _ => owl_11 D M h
  | 12, _, _ => owl_12 D M h
  | 13, _, _ => owl_13 D M h
  | 14, _, _ => owl_14 D M h
  | 15, _, _ => owl_15 D M h
  | 16, _, _ => owl_16 D M h
  | 17, _, _ => owl_17 D M h
  | 18, _, _ => owl_18 D M h
  | 19, _, _ => owl_19 D M h
  | 20, _, _ => owl_20 D M h
  | 21, _, _ => owl_21 D M h
  | 22, _, _ => owl_22 D M h
  | 23, _, _ => owl_23 D M h
  | 24, _, _ => owl_24 D M h
  | 25, _, _ => owl_25 D M h
  | 26, _, _ => owl_26 D M h
  | 27, _, _ => owl_27 D M h
  | 28, _, _ => owl_28 D M h
  | 29, _, _ => owl_29 D M h
  | 30, _, hne => absurd rfl hne
  | 31, _, _ => owl_31 D M h
  | 32, _, _ => owl_32 D M h
  | 33, _, _ => owl_33 D M h
  | 34, _, _ => owl_34 D M h
  | 35, _, _ => owl_35 D M h
  | 36, _, _ => owl_36 D M h
  | 37, _, _ => owl_37 D M h
  | 38, _, _ => owl_38 D M h
  | 39, _, _ => owl_39 D M h
  | 40, _, _ => owl_40 D M h
  | 41, _, _ => owl_41 D M h
  | 42, _, _ => owl_42 D M h
  | 43, _, _ => owl_43 D M h
  | 44, _, _ => owl_44 D M h
  | 45, _, _ => owl_45 D M h
  | 46, _, _ => owl_46 D M h
  | 47, _, _ => owl_47 D M h
  | 48, _, _ => owl_48 D M h
  | 49, _, _ => owl_49 D M h
  | 50, _, _ => owl_50 D M h
  | 51, _, _ => owl_51 D M h
  | 52, _, _ => owl_52 D M h
  | 53, _, _ => owl_53 D M h
  | 54, _, _ => owl_54 D M h
  | 55, _, _ => owl_55 D M h
  | 56, _, _ => owl_56 D M h
  | 57, _, _ => owl_57 D M h
  | 58, _, _ => owl_58 D M h
  | 59, _, _ => owl_59 D M h
  | 60, _, _ => owl_60 D M h
  | 61, _, _ => owl_61 D M h
  | 62, _, _ => owl_62 D M h
  | 63, _, _ => owl_63 D M h
  | 64, _, _ => owl_64 D M h
  | 65, _, _ => owl_65 D M h
  | 66, _, _ => owl_66 D M h
  | 67, _, _ => owl_67 D M h
  | 68, _, _ => owl_68 D M h
  | 69, _, _ => owl_69 D M h
  | 70, _, _ => owl_70 D M h
  | 71, _, _ => owl_71 D M h
  | 72, _, _ => owl_72 D M h
  | 73, _, _ => owl_73 D M h
  | 74, _, _ => owl_74 D M h
  | 75, _, _ => owl_75 D M h
  | 76, _, _ => owl_76 D M h
  | 77, _, _ => owl_77 D M h
  | 78, _, _ => owl_78 D M h
  | 79, _, _ => owl_79 D M h
  | 80, _, _ => owl_80 D M h
  | 81, _, _ => owl_81 D M h
  | 82, _, _ => owl_82 D M h
  | 83, _, _ => owl_83 D M h
  | 84, _, _ => owl_84 D M h
  | 85, _, _ => owl_85 D M h
  | 86, _, _ => owl_86 D M h
  | 87, _, _ => owl_87 D M h
  | 88, _, _ => owl_88 D M h
  | 89, _, _ => owl_89 D M h
  | 90, _, _ => owl_90 D M h
  | 91, _, _ => owl_91 D M h
  | 92, _, _ => owl_92 D M h
  | 93, _, _ => owl_93 D M h
  | 94, _, _ => owl_94 D M h
  | 95, _, _ => owl_95 D M h
  | 96, _, _ => owl_96 D M h
  | 97, _, _ => owl_97 D M h
  | 98, _, _ => owl_98 D M h
  | 99, _, _ => owl_99 D M h
  | 100, _, _ => owl_100 D M h
  | 101, _, _ => owl_101 D M h
  | 102, _, _ => owl_102 D M h
  | 103, _, _ => owl_103 D M h
  | 104, _, _ => owl_104 D M h
  | 105, _, _ => owl_105 D M h
  | 106, _, _ => owl_106 D M h
  | 107, _, _ => owl_107 D M h
  | 108, _, _ => owl_108 D M h
  | 109, _, _ => owl_109 D M h
  | 110, _, _ => owl_110 D M h
  | 111, _, _ => owl_111 D M h
  | 112, _, _ => owl_112 D M h
  | 113, _, _ => owl_113 D M h
  | 114, _, _ => owl_114 D M h
  | 115, _, _ => owl_115 D M h
  | 116, _, _ => owl_116 D M h
  | 117, _, _ => owl_117 D M h
  | 118, _, _ => owl_118 D M h
  | 119, _, _ => owl_119 D M h
  | 120, _, _ => owl_120 D M h
  | 121, _, _ => owl_121 D M h
  | 122, _, _ => owl_122 D M h
  | 123, _, _ => owl_123 D M h
  | 124, _, _ => owl_124 D M h
  | 125, _, _ => owl_125 D M h
  | 126, _, _ => owl_126 D M h
  | 127, _, _ => owl_127 D M h
  | 128, _, _ => owl_128 D M h
  | 129, _, _ => owl_129 D M h
  | 130, _, _ => owl_130 D M h
  | 131, _, _ => owl_131 D M h
  | 132, _, _ => owl_132 D M h
  | 133, _, _ => owl_133 D M h
  | 134, _, _ => owl_134 D M h
  | 135, _, _ => owl_135 D M h
  | 136, _, _ => owl_136 D M h
  | 137, _, _ => owl_137 D M h
  | 138, _, _ => owl_138 D M h
  | 139, _, _ => owl_139 D M h
  | 140, _, _ => owl_140 D M h
  | 141, _, _ => owl_141 D M h
  | 142, _, _ => owl_142 D M h
  | 143, _, _ => owl_143 D M h
  | 144, _, _ => owl_144 D M h
  | 145, _, _ => owl_145 D M h
  | 146, _, _ => owl_146 D M h
  | 147, _, _ => owl_147 D M h
  | 148, _, _ => owl_148 D M h
  | 149, _, _ => owl_149 D M h
  | 150, _, _ => owl_150 D M h
  | 151, _, _ => owl_151 D M h
  | 152, _, _ => owl_152 D M h
  | 153, _, _ => owl_153 D M h
  | 154, _, _ => owl_154 D M h
  | 155, _, _ => owl_155 D M h
  | 156, _, _ => owl_156 D M h
  | 157, _, _ => owl_157 D M h
  | 158, _, _ => owl_158 D M h
  | 159, _, _ => owl_159 D M h
  | 160, _, _ => owl_160 D M h
  | 161, _, _ => owl_161 D M h
  | 162, _, _ => owl_162 D M h
  | 163, _, _ => owl_163 D M h
  | 164, _, _ => owl_164 D M h
  | 165, _, _ => owl_165 D M h
  | 166, _, _ => owl_166 D M h
  | 167, _, _ => owl_167 D M h
  | 168, _, _ => owl_168 D M h
  | 169, _, _ => owl_169 D M h
  | 170, _, _ => owl_170 D M h
  | 171, _, _ => owl_171 D M h
  | 172, _, _ => owl_172 D M h
  | 173, _, _ => owl_173 D M h
  | 174, _, _ => owl_174 D M h
  | 175, _, _ => owl_175 D M h
  | 176, _, _ => owl_176 D M h
  | 177, _, _ => owl_177 D M h
  | 178, _, _ => owl_178 D M h
  | 179, _, _ => owl_179 D M h
  | 180, _, _ => owl_180 D M h
  | 181, _, _ => owl_181 D M h
  | 182, _, _ => owl_182 D M h
  | 183, _, _ => owl_183 D M h
  | 184, _, _ => owl_184 D M h
  | 185, _, _ => owl_185 D M h
  | 186, _, _ => owl_186 D M h
  | 187, _, _ => owl_187 D M h
  | 188, _, _ => owl_188 D M h
  | 189, _, _ => owl_189 D M h
  | 190, _, _ => owl_190 D M h
  | 191, _, _ => owl_191 D M h
  | n + 192, hi, _ => absurd hi (by omega)

end Owl2Verify.SemWeb.Full.Bfo
