module

public import OAI.NumberTheory.Langlands.Param.Sp
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.SU2.Classification
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-! # Symmetric growth of reeds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

def grow (P : Param G) (n : ℕ) : Param G :=
  (P.rep.sym n).toParam (P.isContinuous_rep.sym n)

lemma grow_comp {P : Param G} (h : P.Unitary) (f : H →ₜ* G) (n : ℕ) :
    (grow P n).comp f = grow (P.comp f) n := by
  apply Param.ext
  exact ((h.rep_comp f).sym n).symm.char

lemma grow_sym (n : ℕ) : grow (Param.sym 1) n = Param.sym n := by
  have : (Param.sym 1).rep.Iso SU2.std := by
    apply Param.rep_iso
    · exact SU2.isContinuous_std.unitary.semisimple
    · funext u
      rw [Param.char_sym, SU2.char_sym_one, SU2.char_std]
  exact Param.ext (this.sym n).char

lemma grow_sp (n : ℕ) : grow ((1 : Param G).sp 1) n = (1 : Param G).sp n := by
  have eq (m) : (1 : Param G).sp m = (Param.sym m).comp (.snd ..) := by
    ext
    simp
  rw [eq, eq, ← grow_comp (Param.unitary_of_compact _), grow_sym]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
