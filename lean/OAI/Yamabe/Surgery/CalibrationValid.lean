module

public import OAI.Yamabe.Surgery.CalibrationRegularity
public import OAI.Yamabe.Surgery.CalibrationNondegeneracy
public import OAI.Yamabe.Manifolds.Gram.OrientationGram
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
import OAI.Yamabe.Manifolds.Orientation.VolumeForm
import OAI.Yamabe.Monopole.AlmostKahlerVolume
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.ChartCalculus
import Mathlib.Topology.LocallyConstant.Basic

namespace OAI

/-!
# Orientation and twisted almost Kähler validity

In four dimensions, once the orientation matches the volume, smooth local
presentations of recipes yield smooth local presentations for `TwistedAlmostKahler`.
Connected families need only nonvanishing volume: a suitable global
orientation then exists.
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.Surgery
open Manifolds Filter Topology

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {P Q X Y : Type}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace Q] [Space Q]
  [TopologicalSpace X] [Space X] [Model X E]
  [TopologicalSpace Y] [Space Y] [Model Y F]
  {p : P} {x : X}

set_option maxSynthPendingDepth 8
open Monopole Fredholm Module

variable [FiniteDimensional ℝ E]

lemma SignedCalibration.volForm_ofFrame {o : LinearOrientation E}
    {e f : Alternating E ℂ 1} (h : o.Pos (LinearOrientation.coordinateOrientation 4) (mkQuad e f))
    (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3) :
    (ofFrame e f q l n).metric.volForm o 4 = (ofFrame e f q l n).volume := by
  have ho : o = (LinearOrientation.cmap (mkQuad e f)).symm (LinearOrientation.coordinateOrientation 4) := by
    rw [← h.2, SignEquiv.symm_apply_apply]
  rw [ho, g_ofFrame, ← gram_mkQuad, TwistedAlmostKahler.volForm_gram h.isInvertible,
      volume, area_ofFrame, omega_mkQuad, one_div]

lemma SignedCalibration.posAlt_ofFrame_iff
    (hd : finrank ℝ E = 4) (o : LinearOrientation E)
    (e f : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 3) :
    o.PositiveForm (ofFrame e f q l n).volume ↔ o.Pos (LinearOrientation.coordinateOrientation 4) (mkQuad e f) := by
  have pos {o : LinearOrientation E} (h : o.Pos (LinearOrientation.coordinateOrientation 4) (mkQuad e f)) : o.PositiveForm (ofFrame e f q l n).volume := by
    rw [← volForm_ofFrame h]
    exact Gram.volForm_pos o hd ((isGram_ofFrame_iff ..).mpr h.1.1)
  refine ⟨fun hp => ?_, pos⟩
  have hi := (volume_ofFrame_ne_zero_iff_isInvertible e f q l n hd).mp (hp.ne_zero hd)
  have h := LinearOrientation.pos_cmap_symm (LinearOrientation.coordinateOrientation 4) hi.bijective
  rwa [hp.unique (pos h) hd]

lemma SignedCalibration.Representable.volForm {w : SignedCalibration E} (h : w.Representable)
    (hd : finrank ℝ E = 4)
    {o : LinearOrientation E} (ho : o.PositiveForm w.volume) :
    w.metric.volForm o 4 = w.volume := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  rw [posAlt_ofFrame_iff hd] at ho
  exact volForm_ofFrame ho ..

lemma CalibrationClass.Representable.volForm {w : CalibrationClass E} (h : w.Representable)
    (hd : finrank ℝ E = 4)
    {o : LinearOrientation E} (ho : o.PositiveForm w.volume) :
    w.metric.volForm o 4 = w.volume := by
  obtain ⟨_, h, rfl⟩ := h
  rw [SignedCalibration.volume_forgetSign] at ho ⊢
  exact h.volForm hd ho

variable [Manifolds.RegularModel X ⊤] {o : Orientation X}

lemma SmoothFormFamilyAt.eventually_posAlt {n : ℕ} {a : P → Form X ℝ n}
    (ha : SmoothFormFamilyAt a p x) (hd : finrank ℝ E = n)
    (ho : o.RegularWithin Set.univ x) (hp : (o x).PositiveForm (a p x)) :
    ∀ᶠ z in 𝓝 (p,x), (o z.2).PositiveForm (a z.1 z.2) := by
  subst n
  rw [Orientation.regularWithin_iff_frame, nhdsWithin_univ] at ho
  let L (y : X) := (tangentBundle X).frame x y
  have h : ∀ᶠ y in 𝓝 x, (o x).Pos (o y) (L y).toContinuousLinearMap :=
    ho.mono fun y hy => ⟨(L y).bijective, hy⟩
  filter_upwards [ha.fr.continuousAt.eventually (hp.pull h.self_of_nhds).eventually,
      continuous_snd.continuousAt.eventually h] with z hz hL
  convert hz.pull hL.symm using 1
  ext v
  change a z.1 z.2 v = a z.1 z.2 (fun i => L z.2 ((L z.2).symm (v i)))
  simp

lemma SmoothFormFamilyAt.exists_orien {n : ℕ} {s : Set P} {a : P → Form X ℝ n}
    (hd : finrank ℝ E = n) (hs : IsConnected s)
    (ha : ∀ p ∈ s, ∀ x, SmoothFormFamilyAt a p x)
    (hv : ∀ p ∈ s, ∀ x, a p x ≠ 0) :
    ∃ o : Orientation X, o.Regular ∧ ∀ p ∈ s, ∀ x, (o x).PositiveForm (a p x) := by
  have : ConnectedSpace s := isConnected_iff_connectedSpace.mp hs
  choose O pos using fun (p : s) x => LinearOrientation.exists_positiveForm hd (hv p p.property x)
  let q : s := Classical.ofNonempty
  refine ⟨O q, ?_, ?_⟩
  · exact Orientation.regularOn_of_posAlt hd (ν := a q)
      (fun x _ => Bundle.SmoothSectionAt.of_le (ha q q.property x).slice le_top) fun x _ => pos q x
  intro p hp x
  have h : IsLocallyConstant (fun t => O t x) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    have c := (ha t t.property x).point.continuousAt.tendsto.comp
      (continuous_subtype_val.tendsto t)
    filter_upwards [c.eventually (pos t x).eventually] with u hu
    exact (pos u x).unique hu hd
  rw [h.apply_eq_of_preconnectedSpace q ⟨p, hp⟩]
  exact pos ⟨p, hp⟩ x

lemma CalibrationClass.exists_orien {s : Set P} {w : P → X → CalibrationClass E}
    (hd : finrank ℝ E = 4) (hs : IsConnected s)
    (hr : ∀ p ∈ s, ∀ x, RegularAt w p x)
    (hv : ∀ p ∈ s, ∀ x, (w p x).volume ≠ 0) :
    ∃ o : Orientation X, o.Regular ∧ ∀ p ∈ s, ∀ x, (o x).PositiveForm (w p x).volume :=
  SmoothFormFamilyAt.exists_orien hd hs (fun p hp x => (hr p hp x).volume) hv

namespace SignedCalibration
variable {w w' : P → X → SignedCalibration E} {e f e' f' : P → Form X ℂ 1} {a a' : P → Form X ℝ 1}

lemma LocalFrame.ak_matches (h : LocalFrame w e f a p x) (hd : finrank ℝ E = 4)
    (hv : (o x).PositiveForm (w p x).volume) :
    TwistedAlmostKahler.Matches o (fun y => (w p y).metric) (fun y => (w p y).almostKahler)
      (fun y => mkQuad (e p y) (f p y)) (a p) x := by
  rw [h.law.frame, posAlt_ofFrame_iff hd] at hv
  refine ⟨h.law.weight_pos, hv.isInvertible, ?_, ?_, ?_, ?_⟩
  · change o x = (LinearOrientation.cmap (mkQuad _ _)).symm (LinearOrientation.coordinateOrientation 4)
    rw [← hv.2, SignEquiv.symm_apply_apply]
  · exact h.law.g.trans (gram_mkQuad _ _).symm
  · exact h.law.curvature.trans (h.law.area.trans (omega_mkQuad _ _).symm)
  · have hl : TwistedAlmostKahler.logDiff (fun y => (w p y).weight) x = (w p x).logDerivative := h.regular.l_eq'.symm
    simp only [TwistedAlmostKahler.ofPresentation, q_almostKahler, TwistedAlmostKahler.weighted, TwistedAlmostKahler.bare, beta_mkQuad, hl]
    rw [congrArg almostKahler h.law.frame, almostKahler_ofFrame]
    congr 1
    · apply (sub_eq_iff_eq_add).mpr
      exact add_right_comm _ _ _
    · exact add_right_comm _ _ _

lemma LocalFrame.framePresentation_of_localFrame (h : LocalFrame w e f a p x) (hd : finrank ℝ E = 4)
    (ho : o.RegularWithin Set.univ x) (hv : (o x).PositiveForm (w p x).volume) :
    TwistedAlmostKahler.FramePresentation o (fun p x => (w p x).metric) (fun p x => (w p x).almostKahler)
      (fun p x => mkQuad (e p x) (f p x)) a p x := by
  refine ⟨?_, h.smoothConnection, h.smoothWeight, ?_⟩
  · have h₁ {u : P → Form X ℂ 1} (hu : SmoothFormFamilyAt u p x) :
        SmoothAt ⊤ (fun z : P × X => (u z.1 z.2).to1 ∘L
          ((tangentBundle X).frame x z.2).toContinuousLinearMap) (p, x) := hu.to1
    have h₂ : SmoothAt ⊤ (fun _ : P × X => packQuad) (p, x) := smoothAt_const
    exact h₂.clm_comp ((h₁ h.smoothFirst).clm_prod (h₁ h.smoothSecond))
  · filter_upwards [h.eventually, h.regular.volume.eventually_posAlt hd ho hv] with z h' hv'
    exact h'.ak_matches hd hv'

lemma RegularAt.fvalid (h : RegularAt w p x) (hd : finrank ℝ E = 4)
    (ho : o.RegularWithin Set.univ x) (hv : (o x).PositiveForm (w p x).volume) :
    TwistedAlmostKahler.FrameValidity o (fun p x => (w p x).metric) (fun p x => (w p x).almostKahler) p x := by
  obtain ⟨_, _, _, h⟩ := h
  exact ⟨_, _, h.framePresentation_of_localFrame hd ho hv⟩

end SignedCalibration

lemma CalibrationClass.RegularAt.fvalid {w : P → X → CalibrationClass E} (h : RegularAt w p x)
    (hd : finrank ℝ E = 4)
    (ho : o.RegularWithin Set.univ x) (hv : (o x).PositiveForm (w p x).volume) :
    TwistedAlmostKahler.FrameValidity o (fun p x => (w p x).metric) (fun p x => (w p x).almostKahler) p x := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, SignedCalibration.RegularAt u p x ∧ w = fun p x => (u p x).forgetSign := by
    classical
    obtain ⟨v, hr, he⟩ := h
    refine ⟨fun p x => if (v p x).forgetSign = w p x then v p x else Quot.out (w p x),
      hr.congr (he.mono fun _ hz => ite_eq_left hz), ?_⟩
    funext p x
    dsimp only
    split
    · exact Eq.symm (by assumption)
    · exact (Quot.out_eq _).symm
  rw [SignedCalibration.volume_forgetSign] at hv
  exact hu.fvalid hd ho hv

end Yamabe.Surgery

end

end OAI
