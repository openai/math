module

public import OAI.SetTheory.Langlands.SmallIndex.SmallBorel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Small tape indices
-/

@[expose] public section

noncomputable section

namespace OAI.SetTheory.Langlands.SmallIndex

open NumberTheory.Langlands

open ArithmeticIntersections

theorem band (L) : SmallIndex (FBand L) := by
  refine (real.prod real).inj (fun x => (x.lo,x.hi)) ?_
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
  cases e
  rfl

theorem box (L) : SmallIndex (Box L) := by
  refine ((band L).prod real).inj (fun x => (x.band,x.age)) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
  cases e
  rfl

theorem profile (G : Type) [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [PolishSpace G] : SmallIndex (Profile G) := by
  refine (measurableMaps (TimeGroup G) ℝ).inj (fun f => ⟨_, f.measurable⟩) ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
  cases e
  rfl

end OAI.SetTheory.Langlands.SmallIndex
