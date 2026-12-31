module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs
public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.LMS.CloseShadow
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# Joint laws of random displacement measures

Arithmetic applications in P1, Q.
-/

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory Filter Set Topology

private theorem meas_of_call {α : Type*} [MeasurableSpace α] (m : α → Measure ℝ)
    [∀ x, IsProbabilityMeasure (m x)]
    (hi : ∀ x, Integrable id (m x)) (hc : ∀ a, Measurable fun x => callPayoff (m x) a) :
    Measurable m := by
  refine Measure.measurable_of_measurable_coe _ ?_
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter (borel_eq_generateFrom_Ioi ℝ)
    isPiSystem_Ioi with
  | empty => simp
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub ih
  | iUnion f hd hm ih =>
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum ih
  | basic _ ht =>
    obtain ⟨a, rfl⟩ := ht
    have h : Measurable fun x => -(m x).real (Ioi a) := by
      apply measurable_of_tendsto_metrizable' (f := fun t x => slope (callPayoff (m x)) a t)
        (𝓝[>] a)
      · intro i
        simp_rw [slope_def_field]
        exact ((hc i).sub (hc a)).div_const _
      rw [tendsto_pi_nhds]
      intro x
      exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
        ((callSecants_callPayoff (hi x)).right a)
    simpa using h.neg.ennreal_ofReal

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ}

namespace TwinLaw

/-- Allow modification on marginal null sets. -/
private def fill (t : TwinLaw μ ν) : TwinLaw μ ν where
  events := {
    MeasurableSet' := fun s => ∃ a, MeasurableSet[t.events] a ∧
      Sum.inl ⁻¹' s =ᵐ[μ] Sum.inl ⁻¹' a ∧ Sum.inr ⁻¹' s =ᵐ[ν] Sum.inr ⁻¹' a
    measurableSet_empty := ⟨_, @MeasurableSet.empty _ t.events, .rfl, .rfl⟩
    measurableSet_compl := by
      rintro s ⟨a,h,l,r⟩
      exact ⟨_, h.compl, l.compl, r.compl⟩
    measurableSet_iUnion := by
      intro s hs
      choose a h l r using hs
      refine ⟨_, .iUnion h, ?_, ?_⟩ <;> simp only [preimage_iUnion]
      · exact Filter.EventuallyEqSet.countable_iUnion l
      · exact Filter.EventuallyEqSet.countable_iUnion r
  }
  mass := by
    rintro s ⟨a,h,l,r⟩
    obtain ⟨hl,hr,e⟩ := t.mass h
    exact ⟨hl.congr l.symm, hr.congr r.symm, by rw [measure_congr l, measure_congr r, e]⟩

private theorem match_fill {t : TwinLaw μ ν} {f g f' g'} (h : t.Match f g)
    (l : f =ᵐ[μ] f') (r : g =ᵐ[ν] g') : t.fill.Match f' g' := by
  intro s hs
  exact ⟨_, h hs, l.symm.preimage _, r.symm.preimage _⟩

end TwinLaw

variable {C : Ac} [Tensor C] [Rows C] {S T : LMS C}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : Ω → LMS C} {K : Ξ → LMS C}
  (d : S.Disintegration μ L) (e : T.Disintegration ν K)

private theorem unit_mass {A} (x x' : S A) : IsProbabilityMeasure (displacement x x') := by
  constructor
  have h := congrArg ENNReal.ofReal (displacement_univ x x')
  rw [← ofReal_measureReal (measure_ne_top _ _), h]; simp

private theorem meas {R : S.Rel T} (j : JointLaw d e R) {A}
    {x x' : S A} {y y'} (h : R.has x y) (h' : R.has x' y') :
    Measurable[j.toTwinLaw.fill.events] (Sum.elim
      (fun ω => displacement (d.rep x ω) (d.rep x' ω))
      (fun ω => displacement (e.rep y ω) (e.rep y' ω))) := by
  let : MeasurableSpace (Ω ⊕ Ξ) := j.toTwinLaw.fill.events
  refine @meas_of_call _ _ _ ?_ ?_ ?_
  · rintro (_|_) <;> apply unit_mass
  · rintro (_|_) <;> apply integrable_displacement
  intro a
  rw [show (fun z => callPayoff _ a) = Sum.elim
    (fun ω => gap (d.rep x' ω) (shift (d.rep x ω) a))
    (fun ω => gap (e.rep y' ω) (shift (e.rep y ω) a)) from ?_]
  · apply TwinLaw.match_fill (j.match_gap h' (R.shift h a))
    · filter_upwards [(d.rel_rep x).shift a] with ω eq
      rw [eq]
    · filter_upwards [(e.rel_rep y).shift a] with ω eq
      rw [eq]
  · funext z; cases z <;> exact callPayoff_displacement ..

/-- Simultaneous comparison of random displacements along an isometric correspondence R.
`z z'` arbitrary lists of pairs of aggregate points, related pointwise by R to `w w'`.
The two lists of random displacement laws then have the same law. Here measurable sets
in measures use the usual evaluation sigma-algebra, and on the lists we use product
sigma-algebra. Probabilities and (null-)measurability directly for the events. -/
public theorem joint_displacement [∀ i, (L i).Pure] [∀ i, (K i).Pure]
    {R : S.Rel T} (h : R.Isometric) {ι : Type*} {A : ι → Row C}
    (z z' : ∀ i, S (A i)) (w w' : ∀ i, T (A i))
    (hz : ∀ i, R.has (z i) (w i)) (hz' : ∀ i, R.has (z' i) (w' i))
    {s : Set (ι → Measure ℝ)} (hs : MeasurableSet s) :
    let X := {ω | (fun i => displacement (d.rep (z i) ω) (d.rep (z' i) ω)) ∈ s}
    let Y := {ω | (fun i => displacement (e.rep (w i) ω) (e.rep (w' i) ω)) ∈ s}
    NullMeasurableSet X μ ∧ NullMeasurableSet Y ν ∧ μ X = ν Y := by
  obtain ⟨j⟩ := exists_jointLaw d e h
  let : MeasurableSpace (Ω ⊕ Ξ) := j.toTwinLaw.fill.events
  exact j.toTwinLaw.fill.mass
    ((Measurable.of_eval fun i => meas d e j (hz i) (hz' i)) hs)
