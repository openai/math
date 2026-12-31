module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.LocalCosts
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Defs
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
import OAI.NumberTheory.Langlands.Deduction
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.Prolong.RegField
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.RegBasic
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.UnlambdaLemmas

/-!
# Absolute defect control globally from local cost estimates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open MeasureTheory.Langlands Langlands
open _root_.MeasureTheory Langlands.TimeGroup Langlands.FundamentalCurve
open scoped NNReal ENNReal

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

local notation "iK" => incl (KF K (ClosureHom.id ℚ))

private lemma carry {G H : Type}
    [Monoid G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [Monoid H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (p : G →ₜ* H) {μ : Measure G} {c} (h : Absorbs μ c) : Absorbs (μ.map p) c := by
  intro E _ _ _ _ _ hd
  exact h.push p.toMonoidHom p.continuous p.continuous.measurable hd

private lemma via_field {v : Place ℚ} (P : Prolong K (.id ℚ) v)
    {s : Set (TimeGroup K)} (hs : MeasurableSet s) {c}
    (h : Absorbs ((unlambda P.fieldContact).restrict (iK ⁻¹' s)) c) :
    Absorbs (P.pt.symContact.restrict s) c := by
  have d : absDegree v.Comp = 1 := by
    have := v.weight_rat
    unfold Place.weight at this
    simpa using this
  have mp : (unlambda P.fieldContact).map iK = P.pt.symContact := by
    have e : Set.range iK = Set.univ := by
      exact Set.eq_univ_of_forall fun x => (mem_range_incl _ x).mpr (KF.rational_mem K (.id ℚ) x.2)
    simpa [d,e] using P.map_unlambda_fieldContact
  rw [← mp, Measure.restrict_map (f := iK) (iK).continuous.measurable hs]
  intro E _ _ _ _ _ hd
  exact carry (iK) h hd

private lemma erase {G : Type} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {μ : Measure G} {c} (h : Absorbs μ c) :
    Absorbs (μ.restrict {1}ᶜ) c := by
  apply h.congr
  intro g _ hg
  rw [← lintegral_indicator (by measurability)]
  congr 1
  ext x
  by_cases h : x = 1 <;> simp [h,hg]

variable [FullLocal K]

private lemma finite_abs [FullFiniteContact K] (b : FiniteCost) {p : FinPlace ℚ}
    {x : PlacePt K} (hx : x.rational = p.toPlace) :
    Absorbs (x.symContact.restrict (Energy.near K)) 0 := by
  let s : Set (TimeGroup K) := {z | z.1.toAdd = 0}
  have hs : MeasurableSet s := by unfold s; measurability
  have e : x.symContact.restrict (Energy.near K) = x.symContact.restrict s := by
    apply Measure.restrict_congr_set
    rw [x.ae_symContact]
    filter_upwards [x.good_contact.ae_mem] with z hz
    change (|z.1.toAdd| < 1/2) = (z.1.toAdd = 0)
    apply propext
    constructor
    · intro h
      by_contra hn
      exact h.not_ge (p.log_q_gt_half.le.trans (PlacePt.time_bound p hx hz hn))
    · simp +contextual
  rw [e]
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) p.toPlace x hx
  apply via_field P hs
  have te : (unlambda P.fieldContact).restrict (iK ⁻¹' s) =
      P.fieldContact.restrict (iK ⁻¹' s) := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    apply unlambda_time_zero _ (ht.inter (hs.preimage (iK).continuous.measurable))
    exact fun z hz => hz.2
  have formula : P.fieldContact.restrict (iK ⁻¹' s) =
      ENNReal.ofReal (Real.log p.q) • mapOffOne P.locFin (WeilDegree.kernelSlice P.W 0) := by
    simpa only [Nat.cast_zero, zero_mul] using! FullFiniteContact.formula P 0
  rw [te, formula]
  have h : Absorbs (mapOffOne P.locFin (WeilDegree.kernelSlice P.W 0)) 0 := by
    rw [mapOffOne, mapOrZero_eq_map (f := P.locFin) P.locFin.continuous.aemeasurable]
    exact erase (carry _ (show Absorbs _ _ from b P.W))
  have h' : Absorbs (ENNReal.ofReal (Real.log p.q) • _) (_ * 0) := h.smul _
  rw [mul_zero] at h'
  intro E _ _ _ _ _ hd
  exact h' hd

private lemma infinite_abs [FullArchContact K] [FullLocalBasic K] (b : InfiniteCost)
    (p : InfinitePlace ℚ) :
    ∃ c : ℝ≥0, ∀ x : PlacePt K, x.rational = p.toPlace →
      Absorbs (x.symContact.restrict (Energy.near K)) c := by
  obtain ⟨c,h⟩ := b p.Comp
  refine ⟨c, ?_⟩
  intro x hx
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) p.toPlace x hx
  have m : MeasurableSet (Energy.near K) := by unfold Energy.near Energy.x; measurability
  apply via_field P m
  rw [FullArchContact.formula P,
    Measure.restrict_map (s := iK ⁻¹' Energy.near K) (f := P.locInf) P.locInf.continuous.measurable
      (m.preimage (iK).continuous.measurable)]
  have e : P.locInf ⁻¹' (iK ⁻¹' Energy.near K) =
      {x | |(LocalWeil.ntime _ x).toAdd| < 1/2} := by
    ext x
    simp [Energy.near, Energy.x, P.time_locInf]
  rw [e]
  intro E _ _ _ _ _ hd
  exact carry P.locInf h hd

public theorem omega_abs [FullFiniteContact K] [FullArchContact K] [FullLocalBasic K]
    [Wave K] [WaveContact K]
    (b : FiniteCost) (a : InfiniteCost) :
    ∃ c : ℝ≥0, Absorbs ((Wave.omega K).restrict (Energy.near K)) c := by
  obtain ⟨c,hc⟩ := infinite_abs (K := K) a default
  let s := placeFiber K (.id ℚ) (.infinite default)
  have ms : MeasurableSet s := measurableSet_placeFiber ..
  let e := s.indicator (fun _ => (c : ℝ≥0∞))
  have ie : (∫⁻ x, e x ∂placeMeasure K) = c := by
    unfold e
    rw [lintegral_indicator ms, lintegral_const, Measure.restrict_apply_univ,
      placeMeasure_apply, mul_one]
  refine ⟨c, ?_⟩
  rw [← ie]
  apply Absorbs.mixture _ (fun x => x.symContact.restrict (Energy.near K))
  · have m : MeasurableSet (Energy.near K) := by unfold Energy.near Energy.x; measurability
    intro g hg _
    simp_rw [← lintegral_indicator m]
    exact WaveContact.omega_lintegral (hg.measurable.indicator m)
  · exact measurable_const.indicator ms
  · intro x E _ _ _ _ _ hd
    by_cases hx : x ∈ s
    · rw [show e x = _ from Set.indicator_of_mem hx _]
      exact hc x hx hd
    · cases h : x.rational with
      | finite p =>
        rw [show e x = _ from Set.indicator_of_notMem hx _]
        exact finite_abs b (p := p) h hd
      | infinite p =>
        rw [Subsingleton.elim p default] at h
        exact (hx h).elim

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
