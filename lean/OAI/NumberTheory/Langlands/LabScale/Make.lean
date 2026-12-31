module

public import OAI.NumberTheory.Langlands.LabelScale
public import OAI.NumberTheory.Langlands.UFrame.Ring

/-!
# Canonical additive label
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LabScale

/-- A replica with underlying type the ultrapower of the given families. -/
abbrev make {I : Type} (s : LabScale I) (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (h : s.Regular X) :
    Replica s.family where
  seq i := ALab.ofFinite (X i)
  ok := h
  carrier := s.U.Germ X
  cls := s.U.cls
  surjective_cls := s.U.cls_surjective
  cls_eq_iff := s.U.cls_eq
  cls_add _ _ := rfl

end OAI.NumberTheory.Langlands.LabScale
