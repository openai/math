module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.ReduceOps

/-!
# Fidelity on the right too
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

theorem lensReduction_right {K : Sky} {S : Static} {F : Surface K S}
    (hs : F.SlotLaw) (hl : F.LensLaw)
    {X Y : Shape K} {d : Shot} (h : d.On X Y) :
    ((F.right d X Y).comp (F.reduce Y)).Fidelity := by
  have m := hs.lensReduction hl h.flip
  unfold Surface.left at m
  rw [hl.lens_flip] at m
  exact m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
