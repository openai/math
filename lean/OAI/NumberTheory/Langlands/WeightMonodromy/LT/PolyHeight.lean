module

public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.WeilHeight

/-!
# A priori first-trace height bound
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open Filter

/-- Polynomial a priori height bound for first traces. -/
def PolyHeight {p : ℕ} [Fact p.Prime] (f : AbsGal ℚ → QpBar p) : Prop :=
  ∃ (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ)),
    FiniteDimensional ℚ E ∧ ∃ C : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite,
      (∃ x ∈ E, f v.aFrob = ι x) ∧
      weilHeight (f v.aFrob) ≤ Real.log v.q ^ C

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
