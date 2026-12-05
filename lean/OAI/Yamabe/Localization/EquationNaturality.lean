module

public import OAI.Yamabe.Localization.EquationConstruction
public import OAI.Yamabe.Localization.GeometryPullback
public import OAI.Yamabe.Monopole.EquationPullbackDef
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Monopole.CurvaturePrescription
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Monopole.CalibrationExistence
import OAI.Yamabe.Manifolds.Solder.SolderRotations
import OAI.Yamabe.Manifolds.Solder.Orientation
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Monopole.GaugeActions
import OAI.Yamabe.Manifolds.Orientation.Basic

namespace OAI

/-! Naturality of synthesized equations on matched geometries. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
venues Y F
variable {a : HybridGeometry X} {b : HybridGeometry Y} {o : Orientation X} {o' : Orientation Y}
    {P : Bundle X SO4} {P' : Bundle Y SO4} {q : Equation X} {q' : Equation Y} {B t : ℝ}
    {s : Set X} {f : X → Y}

namespace CoefficientBounds
variable {x : X} {y : Y} {L : E →L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma α_sub_lc (h : a.AssociatedEquation o P q B t) (x : X) :
    q.rotationConnection x - q.solderForm.leviCivita P x = a.equationCutoff x • TwistedAlmostKahler.adjust (a.kahlerData x) (q.solderForm x) := by
  rw [sub_eq_iff_eq_add, add_comm]
  exact congrArg (fun z => z.rotationConnection x) h.equation

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
lemma α_sub_rot (h : a.AssociatedEquation o P q B t) (h' : b.AssociatedEquation o' P' q' B t)
    {r : SO4} (hL : L.IsInvertible) (hm : MatchesUnderLinearMap a b x y L)
    (hr : SO4.mat r ∘L q'.solderForm y ∘L L = q.solderForm x) :
    (Lie.Ad SO4 r).toContinuousLinearMap ∘L (q'.rotationConnection y - q'.solderForm.leviCivita P' y) ∘L L =
      q.rotationConnection x - q.solderForm.leviCivita P x := by
  have hmix : b.equationCutoff y = a.equationCutoff x := by rw [equationCutoff, equationCutoff, hm.σ]
  rw [α_sub_lc h, α_sub_lc h', hmix, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  rcases le_or_gt (a.σ x) 0 with hx | hx
  · rw [equationCutoff_zero (hx.trans (by norm_num)), zero_smul, zero_smul]
  · have hi := (h'.good.solder y (mem_univ _)).isInvertible
    rw [← hr, hm.almostKahler hx, TwistedAlmostKahler.adjust_rotate _ _ _ (hi.comp hL), TwistedAlmostKahler.adjust_pull _ _ _ hL hi]

lemma rotate_moment (r : SO4) :
    Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual r Spinor.moment = Spinor.moment :=
  Prescription.rotate_eq_self SpinGaugeGroup.moment_pos _

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma prescription_apply (h : a.AssociatedEquation o P q B t) (x : X) (v : Spinor) :
    q.prescription x v =
      (1 - a.equationCutoff x) • Spinor.moment v +
      a.equationCutoff x • TwistedAlmostKahler.prescription Calibration.coefficients t (weightFactor B) (a.kahlerData x) (q.solderForm x) v :=
  congrArg (fun z => z.prescription x v) h.equation

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y]
    [FiniteDimensional ℝ F] [RegularModel Y ⊤] in
lemma prescription_rot (h : a.AssociatedEquation o P q B t)
    (h' : b.AssociatedEquation o' P' q' B t) (hb : b.Regular o')
    {r : SO4} (hL : L.IsInvertible) (hm : MatchesUnderLinearMap a b x y L)
    (hr : SO4.mat r ∘L q'.solderForm y ∘L L = q.solderForm x) :
    Prescription.rotate SpinGaugeGroup.pos SpinGaugeGroup.selfDual r (q'.prescription y) = q.prescription x := by
  have hmix : b.equationCutoff y = a.equationCutoff x := by rw [equationCutoff, equationCutoff, hm.σ]
  funext v
  have ho := congrFun (rotate_moment r) v
  rw [Prescription.rotate] at ho ⊢
  rw [prescription_apply h, prescription_apply h', hmix, map_add, map_smul, map_smul, ho]
  rcases le_or_gt (a.σ x) 0 with hx | hx
  · rw [equationCutoff_zero (hx.trans (by norm_num)), zero_smul, zero_smul]
  · have hv := (h'.valid hb (hm.σ ▸ hx)).regular
      (h'.good.solder y (mem_univ _)).isInvertible
    rw [← hr, hm.almostKahler hx, ← ContinuousLinearMap.comp_assoc,
      TwistedAlmostKahler.prescription_pull _ _ _ _ _ _ hL, hv.prescription_rotate Calibration.coefficients_good]
    rfl

-- Naturality of the ordinary part.
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma gauge_lc
    {θ : Solder X E4} {θ' : Solder Y E4}
    (hp : P.Regular ⊤) (hp' : P'.Regular ⊤)
    (h : P.SmoothSolderOn ⊤ θ univ) (h' : P'.SmoothSolderOn ⊤ θ' univ)
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hf : SmoothWithin ⊤ f s x)
    (hi : (diffWithin f s x).IsInvertible)
    (hw : (P'.pull f).SmoothSolderOn ⊤ (θ'.pullWithin f s) s)
    {u : X → SO4} (hu : (P'.pull f).SmoothBundleMapOn P ⊤ u s)
    (he : EqOn ((θ'.pullWithin f s).rotate u) θ s) :
    (P'.pull f).gaugeWithin P u (Connection.pullWithin f s (θ'.leviCivita P')) s x = θ.leviCivita P x := by
  trans (P'.pull f).gaugeWithin P u ((θ'.pullWithin f s).leviCivitaWithin (P'.pull f) s) s x
  · apply Bundle.gaugeWithin_congr_right
    exact (Solder.leviCivitaWithin_pullWithin SO4.full hx hs uniqueDiffOnLeaves_univ (hf.of_le le_top)
      (.of_forall fun _ => mem_univ _) hi (hp'.regularWithin.of_le le_top)
      ((h' _ (mem_univ _)).of_le le_top)).symm
  rw [← Solder.leviCivitaWithin_rotate SO4.full hx hs
    ((hp'.regularWithin.pull hf (mapsTo_univ _ _)).of_le le_top) (hp.regularWithin.of_le le_top)
    ((hw x hx).of_le le_top) ((hu x hx).of_le le_top),
    Solder.leviCivitaWithin_congr hx .rfl (eventually_mem_nhdsWithin.mono he)]
  exact Solder.leviCivitaWithin_mono hx hs uniqueDiffOnLeaves_univ univ_mem ((h x (mem_univ _)).of_le le_top)

end CoefficientBounds

open CoefficientBounds in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Frame iso along a matching, with agreement of the entire equations. -/
public theorem AssociatedEquation.match_frame
    (h : a.AssociatedEquation o P q B t) (h' : b.AssociatedEquation o' P' q' B t)
    (_ha : a.Regular o) (hb : b.Regular o') (hp : P.Regular ⊤) (hp' : P'.Regular ⊤)
    (hs : UniqueDiffOnLeaves s) (hf : SmoothOn ⊤ f s) (ho : o.PreservesOrientationOn o' f s)
    (hm : ∀ x ∈ s, MatchesUnderLinearMap a b x (f x) (diffWithin f s x)) :
    ∃ u : X → SO4, (P'.pull f).SmoothBundleMapOn P ⊤ u s ∧
      ((q'.pullW f s).frameW (P'.pull f) P u s).AgreesOn q s := by
  have hi (x) (hx : x ∈ s) := (ho x hx).isInvertible
  have hθ := h.good.solder
  have hθ' := h'.good.solder
  have hw : (P'.pull f).SmoothSolderOn ⊤ (q'.solderForm.pullWithin f s) s := fun x hx =>
    (hθ' _ (mem_univ _)).solder_pullWithin hx hs ((hf x hx).of_le le_top)
      (.of_forall fun _ => mem_univ _) (hi x hx)
  have hg : EqOn (q'.solderForm.pullWithin f s).metric q.solderForm.metric s := by
    rw [Solder.metric_pullWithin]
    change EqOn (q'.metric.pullWithin f s) q.metric s
    rw [h.metric, h'.metric]
    exact fun x hx => (hm x hx).g.symm
  have ho' : EqOn (q'.solderForm.pullWithin f s).orient q.solderForm.orient s := by
    intro x hx
    rw [Solder.orient_pullWithin _ _ _ (hi x hx) (hθ' _ (mem_univ _)).isInvertible, h.orient, h'.orient]
    exact (ho.eqOn_pullWithin hx).symm
  obtain ⟨u, hu, he⟩ := hw.exists_rotate_eq (hθ.mono (subset_univ _)) hg ho'
  refine ⟨u, hu, he, ?_, fun x hx => prescription_rot h h' hb (hi x hx) (hm x hx) (he hx)⟩
  intro x hx
  rw [← sub_left_inj (a := q.solderForm.leviCivita P x)]
  conv_lhs =>
    rw [← gauge_lc hp hp' hθ hθ' hs hx (hf x hx) (hi x hx) hw hu he]
  simp only [Equation.frameW, Equation.pullW]
  rw [Bundle.gaugeWithin_sub_gaugeWithin]
  exact α_sub_rot h h' (hi x hx) (hm x hx) (he hx)

end Yamabe.Localization.HybridGeometry

end
end OAI
