module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TensorProjectors
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Presentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Operations

/-!
# Compatible closure: horizontality and filtrations
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Panel

private lemma sound {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type}
    [DecidableEq n] [Fintype n] {X : Panel p H n} {ω}
    (fit : X.Fits ω) (hor : X.toHodgeSystem.Horizontal)
    (proj : ∀ i, ∃ f, X.Projector i f) : X.Sound :=
  ⟨fit.cont, ⟨_,fit⟩, proj, hor.griff⟩

public theorem HorizontalClosure.of_prerequisites [GeometricPeriods.Tin] [Clarity] : HorizontalClosure where
  fusion X Y := {
    sum h k := sound (h.conn.sum k.conn) (h.horizontal.sum k.horizontal) (fun i =>
      ⟨_, (h.alg i).choose_spec.sum (k.alg i).choose_spec⟩)
    dual h := sound h.conn.dual h.horizontal.dual (fun i =>
      ⟨_, (h.alg (1-i)).choose_spec.dual⟩)
    tensor h k := sound (h.conn.tensor k.conn) (h.horizontal.tensor k.horizontal) (by
      choose r hr using h.alg
      choose s hs using k.alg
      obtain ⟨_,_,le,b⟩ := Projector.bounds hr
      exact fun i => ⟨_, Projector.tensor i hr hs le b⟩)
    mono f e h := by
      obtain ⟨g,hg⟩ := f.rankFacts.left e
      have hr := h.horizontal.mono e
      refine sound (h.conn.mono f g hg) hr (fun i => ?_)
      exact (h.alg i).choose_spec.mono f e (fun _ _ => hr.dual.rank_F ..)
    epi f e h := by
      obtain ⟨g,hg⟩ := f.rankFacts.right e
      have hr := h.horizontal.epi e
      refine sound (h.conn.epi f g hg) hr (fun i => ?_)
      obtain ⟨_,u⟩ := (h.alg i).choose_spec.epi f e (fun _ _ => hr.rank_F ..)
      exact ⟨_,u⟩
  }
  powers p _ H n _ _ i :=
    sound (Fits.powers _) (HodgeSystem.Horizontal.powers ..) (fun _ => ⟨_, Projector.powers ..⟩)

public theorem MarkedBaseChange.of_prerequisites [GeometricFamilies.MarkedGeneratorLaws] : MarkedBaseChange where
  pull := GeometricFamilies.MarkedGeneratorLaws.geo

public theorem HodgeEstimate.of_prerequisites [GeometricFamilies.GriffithsVariation] [HorizontalClosure] : HodgeEstimate where
  sound h := by
    induction h with
    | geo h => exact GeometricFamilies.GriffithsVariation.geo_sound _ h
    | tate i => exact Panel.Sound.powers ..
    | tensor _ _ ih ik => exact ih.tensor ik
    | sum _ _ ih ik => exact ih.sum ik
    | mono f e _ ih => exact Panel.Sound.mono f e ih
    | epi f e _ ih => exact Panel.Sound.epi f e ih

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
