module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.FinPlace.Phase

/-!
# Restriction diagrams (including wild laws)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

def Result.Wild {Ω K P} {r : Request K P} {c rate} (D : Result Ω r c rate) : Prop :=
  ∀ v, (D.diagram.loc v).Wild r.world v (r.place v).phaseData (r.world.n v)

def WildRestrictionThm : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ {K P : GField} (r : Request K P), r.Valid →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        ∃ D : Result Ω r c rate, D.Wild

lemma WildRestrictionThm.basic : WildRestrictionThm → RestrictionThm := by
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro K P r hr Ω _ _ rate hrate
  obtain ⟨D,_⟩ := h r hr Ω rate hrate
  exact ⟨D⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
