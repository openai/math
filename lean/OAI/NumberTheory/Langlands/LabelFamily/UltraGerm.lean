module

public import OAI.NumberTheory.Langlands.UltraBasic
public import OAI.NumberTheory.Langlands.UFrame.Germ

/-!
# Labels by germ types
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {I : Type}

namespace LabelFamily

/-- Canonical choice of ultraproduct label. -/
abbrev germ (F : LabelFamily I) (A : (i : I) → Lab (F.K i)) (h : F.ok A) : Lab F.kit :=
  ⟨F.U.Germ (fun i => A i), (⟨A, h, F.U.cls, F.U.cls_surjective, F.U.cls_eq⟩ : F.LabRep _)⟩

end LabelFamily

end OAI.NumberTheory.Langlands
