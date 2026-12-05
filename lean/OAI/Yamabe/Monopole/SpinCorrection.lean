module

public import OAI.Yamabe.Monopole.SpinCorrectionDef
public import OAI.Yamabe.Monopole.AlmostKahlerFrames
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
import OAI.Yamabe.Monopole.AlmostKahlerAlternation
import OAI.Yamabe.Monopole.SpinPositive
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Manifolds.Solder.SolderRotations
import OAI.Yamabe.Manifolds.Lie.Bracket
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Solder.SolderConnection
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Bundle.AlternatingBundle
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections

namespace OAI

/-! Calibrated connection properties. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Filter Topology
open scoped Yamabe.NormedInstances

open Correction Set
open SO4 (posProj)

section Point
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem adjust_pull (L : F →L[ℝ] E) (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)
    (hL : L.IsInvertible) (hθ : θ.IsInvertible) :
    adjust (pull L a) (θ ∘L L) = adjust a θ ∘L L :=
  pull_natural hL hθ

theorem adjust_rotate (r : SO4) (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (hθ : θ.IsInvertible) :
    adjust a (SO4.mat r ∘L θ) =
      (Lie.Ad SO4 r).toContinuousLinearMap ∘L adjust a θ :=
  rotate_natural r hθ

end Point

/-- Universal pointwise norm bound; no smoothness of θ needed. -/
theorem norm_adjust_bound : ∃ K : ℝ, 0 < K ∧
    ∀ {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
      {θ : Solder X E4} {a : X → TwistedAlmostKahler E} {x : X},
      Valid θ.orient θ.metric a x → (θ x).IsInvertible →
      ‖adjust (a x) (θ x) ∘L (θ x).inverse‖ ≤ K * (torsion (θ.metric x) (a x)).bare := by
  obtain ⟨K, hK, hb⟩ := bound_base
  refine ⟨K, hK, ?_⟩
  intro X E _ _ _ _ _ _ _ θ a x h hθ
  obtain ⟨e, α, h⟩ := h
  let r := e.compare θ x
  have hr : SO4.mat r ∘L e x = θ x :=
    e.rotate_compare θ h.inv hθ h.metric.symm h.orient.symm
  have ha := adjust_rotate r (a x) (e x) h.inv
  rw [hr] at ha
  refine le_trans ?_ (hb h.represents)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  let v := (θ x).inverse u
  change ‖adjust (a x) (θ x) v‖ ≤ _
  have he : ‖e x v‖ = ‖u‖ := calc
    _ = ‖SO4.val r (e x v)‖ := by simp
    _ = ‖u‖ := congrArg norm ((DFunLike.congr_fun hr v).trans (hθ.self_apply_inverse u))
  rw [← he, ha, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, SO4.norm_Ad]
  refine le_trans ?_ ((adjust (a x) (e x) ∘L (e x).inverse).le_opNorm (e x v))
  rw [ContinuousLinearMap.comp_apply, h.inv.inverse_apply_self]

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}
variable {P : Bundle X SO4}

section Family
variable {S : Type} [TopologicalSpace S] [Space S] {s : S}
variable {o : Orientation X} {a : S → X → TwistedAlmostKahler E}
    {e : S → Solder X E4} {α : S → Form X ℝ 1}
    {θ : S → Solder X E4}

private theorem rej_alt {A B V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : VectorBundle A V) (f : B → A) :
    (P.alternatingTensors (1 : VectorBundle A ℝ) 1).pull f = (P.pull f).alternatingTensors 1 1 := rfl

private theorem fam_lc (hP : P.RegularAt ⊤ x) (hθ : P.SolderFamilyAt ⊤ θ s x) :
    P.ConnectionFamilyAt ⊤ (fun t => (θ t).leviCivita P) s x :=
  Solder.RegularFamilyWithin.cFam_leviCivitaWithin ⊤ hθ SO4.full (mem_univ _) uniqueDiffOnLeaves_univ hP

/-- In an adapted presentation, `adjust` is a linear combination of
the LC and canonical connection components, hence jointly smooth. -/
private theorem va_adjust_e {g : S → Riemannian X} (h : FramePresentation o g a e α s x) :
    (((tangentBundle X).pull Prod.snd).hom (1 : VectorBundle (S × X) (Lie SO4))).SmoothSectionAt ⊤
      (fun z => adjust (a z.1 z.2) (e z.1 z.2)) (s, x) := by
  have he : (1 : Bundle X SO4).SolderFamilyAt ⊤ e s x := h.goodFamA
  have hl := Bundle.connectionFamilyWithin_one_iff.mp (fam_lc Bundle.regularAt_one he)
  rw [← Bundle.hom_pull, Bundle.pull_one] at hl
  have ha := h.alpha
  rw [Bundle.forms, rej_alt] at ha
  have hu : ((1 : VectorBundle (S × X) ImaginaryQuaternion).hom 1).SmoothSectionAt ⊤ (fun _ => up) (s, x) := by
    rw [Bundle.hom_one_one, Bundle.smoothSectionAt_one]
    exact smoothAt_const
  have hg : ((1 : VectorBundle (S × X) ℝ).hom 1).SmoothSectionAt ⊤ (fun _ => gen) (s, x) := by
    rw [Bundle.hom_one_one, Bundle.smoothSectionAt_one]
    exact smoothAt_const
  have hp : ((1 : VectorBundle (S × X) (Lie SO4)).hom 1).SmoothSectionAt ⊤ (fun _ => posProj) (s, x) := by
    rw [Bundle.hom_one_one, Bundle.smoothSectionAt_one]
    exact smoothAt_const
  refine (hu.clm_comp ((hg.clm_comp ha.alternatingTensors_to1).sub (hp.clm_comp hl))).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually] with z hz
  exact hz.slice.solve

theorem FrameValidity.va_adjust (h : FrameValidity o (fun t => (θ t).metric) a s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2)
    (hP : P.RegularAt ⊤ x) (hθ : P.SolderFamilyAt ⊤ θ s x) :
    (((tangentBundle X).hom P.ad).pull Prod.snd).SmoothSectionAt ⊤
      (fun z : S × X => adjust (a z.1 z.2) (θ z.1 z.2)) (s, x) := by
  obtain ⟨e, α, h⟩ := h
  obtain ⟨r, hr, he⟩ := h.frame ho hP hθ
  rw [← Bundle.hom_pull, Bundle.ad, Bundle.pull_push]
  refine ((hr.push (Lie.Ad SO4)).smoothBundleMapAt.smoothSectionAt.clm_comp (va_adjust_e h)).congr_of_eventuallyEq ?_
  filter_upwards [h.local_match, he] with z hz he
  have eq : SO4.mat (r z) ∘L e z.1 z.2 = θ z.1 z.2 := by
    rw [← he, inFrame, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def,
      ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← eq]
  exact adjust_rotate _ _ _ hz.inv

theorem FrameValidity.cFamA_conn (h : FrameValidity o (fun t => (θ t).metric) a s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2)
    (hP : P.RegularAt ⊤ x) (hθ : P.SolderFamilyAt ⊤ θ s x) :
    P.ConnectionFamilyAt ⊤ (fun t => conn P (θ t) (a t)) s x := by
  unfold conn
  exact (fam_lc hP hθ).add (h.va_adjust ho hP hθ)

end Family

section Static
variable {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}
    {θ : Solder X E4}

theorem conn_rotate (a : X → TwistedAlmostKahler E) {Q : Bundle X SO4}
    (hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x)
    (hQ : Q.RegularAt ⊤ x) {k : X → SO4} (hk : P.SmoothBundleMapAt Q ⊤ k x) :
    conn Q (θ.rotate k) a x = P.gauge Q k (conn P θ a) x := by
  rw [conn, Pi.add_apply, Solder.leviCivita_rotate SO4.full (hP.of_le le_top)
      (hQ.of_le le_top) (hθ.of_le le_top) (hk.of_le le_top),
    conn, Bundle.gauge, Bundle.gauge, Bundle.gaugeWithin_add]
  exact congrArg (_ + ·) (adjust_rotate (k x) _ (θ x) hθ.isInvertible)

omit [FiniteDimensional ℝ E] in
theorem conn_congr {θ' : Solder X E4} {a' : X → TwistedAlmostKahler E}
    (he : θ =ᶠ[𝓝 x] θ') (ha : a x = a' x) :
    conn P θ a x = conn P θ' a' x := by
  rw [conn, conn, Pi.add_apply, Pi.add_apply, Solder.leviCivita_congr he, he.eq_of_nhds, ha]

theorem Valid.va_adjust (h : Valid θ.orient θ.metric a x)
    (hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x) :
    ((tangentBundle X).hom P.ad).SmoothSectionAt ⊤ (fun y => adjust (a y) (θ y)) x := by
  have hf : P.SolderFamilyAt ⊤ (fun _ => θ) x x := Solder.RegularFamilyWithin.const hθ
  have ha := (h.const x).va_adjust (.of_forall fun _ => rfl) hP hf
  have hs : SmoothAt ⊤ (Prod.mk x) x := smoothAt_const.prodMk smoothAt_id
  have ht := ha.pull hs
  rw [Bundle.pull_pull, show Prod.snd ∘ Prod.mk x = @id X from rfl, Bundle.pull_id] at ht
  exact ht

theorem Valid.ca_conn (h : Valid θ.orient θ.metric a x)
    (hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x) : P.SmoothConnectionAt ⊤ (conn P θ a) x :=
  (Solder.RegularAt.smoothConnectionAt_leviCivita ⊤ hθ SO4.full hP).add (h.va_adjust hP hθ)

theorem Presents.conn_one (h : Presents o g a e α x) (v : E) :
    SO4.posProj (conn 1 e a x v) =
      (-Alternating.to1 (α x) v / 2) • ImaginaryQuaternion.Z := by
  rw [conn, Pi.add_apply, h.solve]
  simp only [add_apply, map_add, ContinuousLinearMap.comp_apply, posProj_up,
    sub_apply, add_sub_cancel, gen_apply]

theorem Presents.pot_conn (h : Presents θ.orient θ.metric a e α x)
    (hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x)
    {r : X → SO4} (hr : P.SmoothFrameAt ⊤ r x)
    (he : ∀ᶠ y in 𝓝 x, inFrame (θ y) (r y) = e y) (v : E) :
    SO4.posProj (P.potential r (conn P θ a) x v) =
      (-Alternating.to1 (α x) v / 2) • ImaginaryQuaternion.Z := by
  have hc : conn 1 e a x = P.potential r (conn P θ a) x :=
    (conn_congr (θ := θ.rotate r⁻¹) (θ' := e) he rfl).symm.trans
      (conn_rotate a hP hθ Bundle.regularAt_one hr.smoothBundleMapAt.inv)
  rw [← hc]
  exact h.conn_one v

private theorem bracket (z w : Lie SO4) :
    posProj (Lie.ad SO4 z w) = Lie.ad Sp1 (posProj z) (posProj w) := by
  have hr := Spin4.rot.dLie_ad z w
  rw [Spin4.dLie_rot_apply, Spin4.dLie_rot_apply, Spin4.dLie_rot_apply] at hr
  rw [← hr]
  have hp := (SmoothGroupHom.fst Sp1 Sp1).dLie_ad z w
  rw [SmoothGroupHom.dLie_fst] at hp
  exact hp

omit [FiniteDimensional ℝ E] in
private theorem curv_pos {A : Connection X SO4}
    (hA : ((tangentBundle X).hom 1).SmoothSectionAt 1 A x) (ha : ((1 : VectorBundle X ℝ).forms 1).SmoothSectionAt 1 α x)
    (hp : ∀ᶠ y in 𝓝 x, ∀ u, posProj (A y u) = gen (Alternating.to1 (α y) u))
    (v : Fin 2 → E) :
    posProj ((1 : Bundle X SO4).curvature A x v) = gen (exteriorDerivative α x v) := by
  have hd : Alternating.map posProj (exteriorDerivative (fun y => Alternating.of1 (A y)) x) = Alternating.map gen (exteriorDerivative α x) := by
    rw [← exteriorDerivative_map_const hA.alternatingTensors_of1, ← exteriorDerivative_map_const ha]
    refine exteriorDerivative_congr (hp.mono fun y hy => ?_)
    ext v : 1
    rw [Alternating.map_apply, Alternating.of1_apply, hy, Alternating.map_apply]
    exact congrArg gen (DFunLike.congr_fun (Alternating.of1_to1 (α y)) v)
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl,
    Bundle.curvature, Bundle.one_curvatureWithin_apply, map_add, bracket, hp.self_of_nhds, hp.self_of_nhds]
  have hz (a b : ℝ) : Lie.ad Sp1 (gen a) (gen b) = 0 := by
    rw [gen_apply, gen_apply, map_smul, map_smul, smul_apply, Lie.ad_self, smul_zero, smul_zero]
  rw [hz, add_zero]
  exact DFunLike.congr_fun hd _

theorem Presents.curv_conn (h : Presents θ.orient θ.metric a e α x)
    (hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x)
    {r : X → SO4} (hr : P.SmoothFrameAt ⊤ r x)
    (he : ∀ᶠ y in 𝓝 x, inFrame (θ y) (r y) = e y) (v : Fin 2 → E) :
    SO4.posProj (Lie.Ad SO4 (r x)⁻¹ (P.curvature (conn P θ a) x v)) =
      (-omega (e x) v / 2) • ImaginaryQuaternion.Z := by
  have hA : P.SmoothConnectionWithin 1 (conn P θ a) univ x := (h.valid.ca_conn hP hθ).of_le le_top
  have hP₂ : P.RegularWithin 2 univ x := hP.of_le le_top
  have hr₂ : P.SmoothFrameWithin 2 r univ x := hr.of_le le_top
  rw [Lie.Ad_inv, ← h.dr_alpha, ← gen_apply]
  change posProj (Alternating.map (Lie.Ad SO4 (r x)).symm.toContinuousLinearMap
    (P.curvatureWithin (conn P θ a) univ x) v) = _
  rw [← Bundle.curvatureWithin_potentialWithin (mem_univ _) uniqueDiffOnLeaves_univ hP₂ hA hr₂]
  refine curv_pos (hA.potentialWithin (mem_univ _) uniqueDiffOnLeaves_univ hP₂ hr₂) (h.alpha.of_le le_top) ?_ v
  have hθ' := hθ.eventually (hP.push (OrthogonalAction.rot SO4 E4))
  rw [nhdsWithin_univ] at hθ'
  filter_upwards [h.eventually, hP.eventually, hθ', hr.eventually hP, he.eventually_nhds]
    with y hy hp hs hf he u
  rw [gen_apply]
  exact hy.pot_conn hp hs hf he u

variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [RegularModel Y ⊤]
    {φ : Y → X} {y : Y}

theorem conn_pull (a : X → TwistedAlmostKahler E) (hP : P.RegularAt ⊤ (φ y))
    (hθ : P.SmoothSolderAt ⊤ θ (φ y))
    (hφ : SmoothAt ⊤ φ y) (hL : (diff φ y).IsInvertible) :
    conn (P.pull φ) (θ.pull φ) (mpull φ a) y = Connection.pull φ (conn P θ a) y := by
  rw [conn, Pi.add_apply, Solder.leviCivita_pull SO4.full (hφ.of_le le_top)
      hL (hP.of_le le_top) (hθ.of_le le_top)]
  exact congrArg (_ + ·) (adjust_pull _ (a _) _ hL hθ.isInvertible)

end Static

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
