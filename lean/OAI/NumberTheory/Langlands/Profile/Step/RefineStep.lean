module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine
public import OAI.NumberTheory.Langlands.Profile.Step

/-!
# Refining step profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

theorem _root_.OAI.NumberTheory.Langlands.Profile.Step.by_refine {F K : GField} (le : F ≤ K)
    {f : Profile F.G} (hf : f.Step) : (refineSlot le f).Step :=
  hf.step.map (fun x g => x (GField.res le g))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
