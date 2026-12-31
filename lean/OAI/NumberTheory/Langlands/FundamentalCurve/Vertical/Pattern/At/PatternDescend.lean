module

import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pattern.ProfileLevel

/-!
# Patterns at a level descend to that quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open Analysis.Langlands

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} {T : Tower B} [SecondCountableTopology T.K]
    {J : Type} {y : J} {L : T.Level} {p : Pattern T y}

theorem Pattern.At.descend (h : p.At L) (i) :
    ∃ q : L.Z → ℝ, IsSignal q ∧ q ∘ TimeGroup.map L.proj = p.val i := by
  have : PolishSpace T.Z := by
    let := TopologicalSpace.metrizableSpaceMetric T.K
    exact inferInstanceAs (PolishSpace (ℝ × T.K))
  let f := TimeGroup.map L.proj
  have cont : Continuous f := map_continuous _
  have surj : Function.Surjective f := by
    rintro ⟨v,g⟩
    obtain ⟨k,rfl⟩ := L.proj_surjective g
    exact ⟨(v,k),rfl⟩
  let q := p.val i ∘ Function.surjInv surj
  have e : q ∘ f = p.val i := funext fun _ => h i _ _ (Function.surjInv_eq surj _)
  refine ⟨q, ⟨?_, ?_, ?_⟩, e⟩
  · rw [← cont.measurable.measurable_comp_iff_of_surjective surj,e]
    exact (p.good i).measurable
  · refine .of_support_subset_isCompact ((p.good i).hasCompactSupport.image cont) ?_
    intro z hz
    exact ⟨_,subset_closure (s := Function.support (p.val i)) hz,Function.surjInv_eq surj z⟩
  · obtain ⟨M,hM⟩ := (p.good i).bdd
    exact ⟨M,fun _ => hM _⟩
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
