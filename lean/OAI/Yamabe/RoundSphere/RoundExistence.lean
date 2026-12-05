module

public import OAI.Yamabe.RoundSphere.RoundGeometry
import OAI.Yamabe.RoundSphere.InverseStereo
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Solder.VaryMetric
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.StrictProjection
import OAI.Yamabe.Manifolds.Bundle.Clutching

namespace OAI

/-!
# Existence of the round sphere package

Input: a solder structure on X and a diffeomorphism to the sphere.
We need not assume that this diffeomorphism preserves orientation.

* From the diffeomorphism produce stereographic coordinates and round metric.
  Move the solder to this metric by positive transport. The charts frame
  the solder upon rescaling by ρ. We calculate the rotation transition and
  its spin lift (the pair of inverse unit quaternions).
* Determinant parity of frames is locally constant even though the raw
  matrices need not be continuous: we have smoothness after dividing out
  bundle frames. Reindex the charts by linear isometries so as to align
  one frame at one point, while maintaining the same overlap map. We obtain
  even parity everywhere and thus legitimate rotation frames.
* Lift to spin by clutching and refitting, producing the package. Smoothness
  inputs collected at the end.

This argument allows the round metric in the contradiction to be paired
with access to explicit spin bundle topology on X; it is thus also useful
for other steps en route to that contradiction.
-/

noncomputable section

namespace Yamabe.RoundSphere.ConformalGeometry
open Set
open Manifolds

variable {X G H : Type} [TopologicalSpace X] [Space X]
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [Space G] [Space H] [SmoothGroup G] [SmoothGroup H]

/-- Lift a bundle using the lift of one overlap function. -/
theorem liftFrames (ρ : G →G H) {k : ℕ∞}
    (σ : H → G) (hr : ∀ b, ρ (σ b) = b) (h1 : σ 1 = 1) (hσ : SmoothAt k σ 1)
    {P : Bundle X H} (hP : P.Regular k)
    {s t : Set X} (hs : IsOpen s) (ht : IsOpen t) (hc : s ∪ t = univ)
    {a b : X → H} (ha : P.SmoothFrameOn k a s) (hb : P.SmoothFrameOn k b t)
    {u : X → G} (hu : SmoothOn k u (s ∩ t))
    (hu' : ∀ x ∈ s ∩ t, b x * ρ (u x) = a x) :
    ∃ (Q : Bundle X G) (A B : X → G), Q.Regular k ∧ Q.push ρ = P ∧
      Q.SmoothFrameOn k A s ∧ Q.SmoothFrameOn k B t ∧
      EqOn (ρ ∘ A) a s ∧ EqOn (ρ ∘ B) b t ∧
      (∀ x, (B x)⁻¹ * A x = u x) := by
  classical
  let R := Bundle.clutch s u
  have hR : R.Regular k := Bundle.clutch_regular hs ht hc hu
  have hL := Bundle.clutch_left (s := s) (u := u) (k := k)
  have hB := Bundle.clutch_right hs ht hu
  -- Identify projected clutch with P by a gauge, lifted arbitrarily to G.
  let v : X → G := fun x => σ (if x ∈ s then a x else b x * ρ (u x))
  have vl (x) (hx : x ∈ s) : ρ (v x) = a x := by simp [v, hr, hx]
  have vr (x) (hx : x ∈ t) : ρ (v x) = b x * ρ (u x) := by
    by_cases h : x ∈ s
    · rw [vl x h, hu' x ⟨h, hx⟩]
    · simp [v, hr, h]
  have hv : (R.push ρ).SmoothBundleMap P k (ρ ∘ v) := by
    intro x
    have : x ∈ s ∪ t := hc.symm ▸ mem_univ x
    rcases this with hx|hx
    · refine ((ha.mul_inv (hL.push ρ)).congr ?_).smoothBundleMapAt (hs.mem_nhds hx)
      intro y hy
      simpa using vl y hy
    · refine ((hb.mul_inv (hB.push ρ)).congr ?_).smoothBundleMapAt (ht.mem_nhds hx)
      intro y hy
      simpa using vr y hy
  -- Refit to make projection strict.
  have hh := hv.refit hR hP hσ
  refine ⟨_, _, _, hR.refit hP hv h1 hσ, R.push_refit ρ σ P v hr,
    hh.smoothBundleMapOn.act hL, hh.smoothBundleMapOn.act hB, ?_, ?_, ?_⟩
  · intro x hx
    simpa using vl x hx
  · intro x hx
    simp [vr x hx]
  · intro x
    simp

end Yamabe.RoundSphere.ConformalGeometry

/-! The underlying pair of stereographic charts. -/

namespace Yamabe.RoundSphere.ConformalGeometry
open Manifolds
open scoped Yamabe.NormedInstances RealInnerProductSpace

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]

def Conformal (g : Riemannian X) (p : StereographicCharts X) : Prop :=
  ∀ x v w, g (p.f x) (diff p.f x v) (diff p.f x w) = conformalFactor x ^ 2 * ⟪v, w⟫

structure Pair (g : Riemannian X) (p q : StereographicCharts X) : Prop where
  pos_zero : p.f 0 = q.pole
  neg_zero : q.f 0 = p.pole
  chartTransition_eq {x} (hx : x ≠ 0) : q.f (chartTransition x) = p.f x
  pos : Conformal g p
  neg : Conformal g q

variable {p q : StereographicCharts X} {g : Riemannian X}

theorem Pair.union (h : Pair g p q) : p.region ∪ q.region = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x = q.pole
  · rw [hx, ← h.pos_zero]
    exact .inl (p.mem _)
  · exact .inr hx

variable [RegularModel X ⊤]

abbrev pre (p : StereographicCharts X) (R : E4 ≃ₗᵢ[ℝ] E4) : StereographicCharts X :=
  p.pre R.toContinuousLinearEquiv

abbrev C := ChartTransition.conjug E4.quat

theorem diff_pre (p : StereographicCharts X) (R : E4 ≃ₗᵢ[ℝ] E4) (x v : E4) :
    diff (pre p R).f x v = diff p.f (R x) (R v) := by
  let e := R.toContinuousLinearEquiv
  change diff (p.f ∘ e) x v = _
  rw [diff_comp ((p.smooth _).of_le le_top) (SmoothAt.of_contDiff e.contDiff), diff_selfModel, e.fderiv]
  rfl

theorem Conformal.change (h : Conformal g p) (R : E4 ≃ₗᵢ[ℝ] E4) :
    Conformal g (pre p R) := by
  intro x v w
  rw [diff_pre, diff_pre]
  change g (p.f (R x)) _ _ = _
  rw [h, R.inner_map_map]
  simp [conformalFactor]

theorem Pair.change (h : Pair g p q) (R : E4 ≃ₗᵢ[ℝ] E4) :
    ∃ q', Pair g (pre p R) q' := by
  let S := (C.trans R).trans C
  refine ⟨pre q S, ?_, ?_, ?_, h.pos.change R, h.neg.change S⟩
  · change p.f (R 0) = q.pole; rw [map_zero, h.pos_zero]
  · change q.f (S 0) = p.pole; rw [map_zero, h.neg_zero]
  · intro x hx
    have he : C (R (C (chartTransition x))) = chartTransition (R x) := by
      unfold C chartTransition
      rw [ChartTransition.conjug_trans, map_smul, map_smul, ChartTransition.trans_eq, R.norm_map]
    change q.f (C (R (C (chartTransition x)))) = p.f (R x)
    rw [he, h.chartTransition_eq (show R x ≠ 0 by simpa using hx)]

def induced (F : X → R5) : Riemannian X :=
  fun x => (Gram.std R5).pull (diff F x)

variable {F : X → R5}

omit [RegularModel X ⊤] in
theorem immersion_of_conformal (hp : Conformal (induced F) p) (x : E4) :
    Function.Injective (diff F (p.f x)) := by
  let T := diff F (p.f x)
  let d := diff p.f x
  have hi : Function.Injective (T ∘L d) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h : ⟪(T ∘L d) v, (T ∘L d) v⟫ = _ := hp x v v
    rw [hv, inner_zero_left] at h
    exact inner_self_eq_zero.mp
      ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (conformalFactor_pos x).ne'))
  have hs : Function.Surjective d :=
    d.toLinearMap.injective_iff_surjective.mp (Function.Injective.of_comp (f := T) hi)
  intro a b
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact fun h => congrArg d (hi h)

omit [RegularModel X ⊤] in
theorem Pair.immersion (h : Pair (induced F) p q) (x : X) :
    Function.Injective (diff F x) := by
  have hx : x ∈ p.region ∪ q.region := h.union.symm ▸ Set.mem_univ _
  rw [← p.range, ← q.range] at hx
  rcases hx with ⟨_, rfl⟩|⟨_, rfl⟩
  · exact immersion_of_conformal h.pos _
  · exact immersion_of_conformal h.neg _

theorem induced_diff (hF : Smooth ⊤ F) (p : StereographicCharts X) (x v w : E4) :
    induced F (p.f x) (diff p.f x v) (diff p.f x w) =
      ⟪fderiv ℝ (F ∘ p.f) x v, fderiv ℝ (F ∘ p.f) x w⟫ := by
  rw [← diff_selfModel, diff_comp ((hF _).of_le le_top) ((p.smooth _).of_le le_top)]
  rfl

theorem exists_pair (h : DiffeomorphicSphere X) :
    ∃ (F : X → R5), Smooth ⊤ F ∧ ∃ p q, Pair (induced F) p q := by
  obtain ⟨e, hf, hb⟩ := h
  let F := Subtype.val ∘ e
  have hF : Smooth ⊤ F := smooth_subtype_iff.mp hf
  -- Transport the positive chart and its antipode.
  obtain ⟨o⟩ : Nonempty S4 := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  let N : S4 ≃ₜ S4 := Homeomorph.subtype (Homeomorph.neg R5) (fun x => by simp)
  have hN : Smooth ⊤ N :=
    smooth_subtype_iff.mpr ((Smooth.of_contDiff contDiff_id.neg).comp smooth_subtype_val)
  let p := (InverseChart.stereo o).pull e hf hb
  let p' := ((InverseChart.stereo o).pull N hN hN).pull e hf hb
  let A : E4 → R5 := Subtype.val ∘ (InverseChart.stereo o).f
  have cp : Conformal (induced F) p := by
    have he : F ∘ p.f = A := funext fun x => congrArg Subtype.val (e.apply_symm_apply _)
    intro x v w
    rw [induced_diff hF, he]
    exact InverseChart.fromCoordinates_iso o x v w
  have cp' : Conformal (induced F) p' := by
    have he : F ∘ p'.f = -A := funext fun x => congrArg Subtype.val (e.apply_symm_apply _)
    intro x v w
    rw [induced_diff hF, he, fderiv_neg, neg_apply,
      neg_apply, inner_neg_neg]
    exact InverseChart.fromCoordinates_iso o x v w
  refine ⟨F, hF, p, pre p' C, ?_, ?_, ?_, cp, cp'.change C⟩
  · change e.symm (InverseChart.fromCoordinates o 0) = e.symm (- -o)
    rw [neg_neg, InverseChart.fromCoordinates_zero]
  · change e.symm (-(InverseChart.stereo o).f (C 0)) = e.symm (-o)
    rw [map_zero, show (InverseChart.stereo o).f 0 = o from InverseChart.fromCoordinates_zero _]
  · intro x hx
    have hC : C (chartTransition x) = -(‖x‖ ^ 2)⁻¹ • x := ChartTransition.conjug_trans _ _
    change e.symm (-(InverseChart.stereo o).f (C (chartTransition x))) = e.symm ((InverseChart.stereo o).f x)
    have ha : (InverseChart.stereo o).f (-(‖x‖ ^ 2)⁻¹ • x) = -(InverseChart.stereo o).f x :=
      InverseChart.fromCoordinates_inv o hx
    rw [hC, ha, neg_neg]

end Yamabe.RoundSphere.ConformalGeometry

/-! Recover rotation frames from a conformal pair, choosing parity. -/

namespace Yamabe.RoundSphere.ConformalGeometry

open Manifolds Monopole Filter Topology
open scoped Yamabe.NormedInstances RealInnerProductSpace

theorem sa_spinTransition {x : E4} (hx : x ≠ 0) : SmoothAt ⊤ spinTransition x := by
  have h : SmoothAt ⊤ unitQuaternion x :=
    (smoothAt_induced_iff Sp1.isometry_coe.isEmbedding.isInducing).mpr
      (SmoothAt.of_contDiffOn contDiffOn_coe_unitQuaternion (isClosed_singleton.isOpen_compl.mem_nhds hx))
  exact h.prodMk h.ginv

theorem chartTransition_rot {x : E4} (hx : x ≠ 0) (v : E4) :
    conformalFactor (chartTransition x) • diff chartTransition x v =
      conformalFactor x • SO4.val (Spin4.rot (spinTransition x)) v := by
  rw [diff_selfModel]
  apply E4.quat.injective
  rw [map_smul, map_smul, Spin4.quat_rot]
  simp only [spinTransition, Sp1.coe_inv, coe_unitQuaternion hx]
  exact ChartTransition.trans_conformal _ hx v

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]

def N (θ : Solder X E4) (p : StereographicCharts X) (x : E4) : E4 →L[ℝ] E4 :=
  (conformalFactor x)⁻¹ • (θ (p.f x) ∘L diff p.f x)

theorem conformalFactor_N (θ : Solder X E4) (p : StereographicCharts X) (x v : E4) :
    conformalFactor x • N θ p x v = θ (p.f x) (diff p.f x v) :=
  smul_inv_smul₀ (conformalFactor_pos x).ne' _

def SmoothN (P : Bundle X SO4) (θ : Solder X E4) : Prop :=
  ∀ (p : StereographicCharts X) (x : E4),
    SmoothAt ⊤ (fun y => SO4.mat ((P.frame (p.f x) (p.f y))⁻¹) ∘L N θ p y) x

variable {P : Bundle X SO4} {θ : Solder X E4} {p q : StereographicCharts X}

theorem Pair.clutchN [RegularModel X ⊤] (h : Pair θ.metric p q) {x : E4} (hx : x ≠ 0) :
    N θ q (chartTransition x) ∘L SO4.mat (Spin4.rot (spinTransition x)) = N θ p x := by
  ext v : 1
  apply smul_right_injective _ (conformalFactor_pos x).ne'
  have hs : SmoothAt ⊤ chartTransition x :=
    SmoothAt.of_contDiffOn contDiffOn_chartTransition (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have he : q.f ∘ chartTransition =ᶠ[𝓝 x] p.f :=
    (eventually_ne_nhds hx).mono fun _ hy => h.chartTransition_eq hy
  dsimp only
  rw [ContinuousLinearMap.comp_apply, SO4.mat_apply, ← map_smul, ← chartTransition_rot hx, map_smul,
    conformalFactor_N, conformalFactor_N, h.chartTransition_eq hx, ← diff_congr he,
    diff_comp ((q.smooth _).of_le le_top) (hs.of_le le_top), ContinuousLinearMap.comp_apply]

def Conformal.iso (h : Conformal θ.metric p) (x : E4) : E4 ≃ₗᵢ[ℝ] E4 :=
  let f := (N θ p x).toLinearMap.isometryOfInner fun v w => by
    apply mul_left_cancel₀ (pow_ne_zero 2 (conformalFactor_pos x).ne')
    change conformalFactor x ^ 2 * ⟪N θ p x v, N θ p x w⟫ = _
    rw [← h x v w, pow_two, mul_assoc, ← real_inner_smul_right, ← real_inner_smul_left,
      conformalFactor_N, conformalFactor_N]
    rfl
  LinearIsometryEquiv.ofSurjective f
    (f.toLinearMap.injective_iff_surjective.mp f.injective)

theorem det_left (a : SO4) (L : E4 →L[ℝ] E4) :
    (SO4.mat a ∘L L).det = L.det :=
  (LinearMap.det_comp (SO4.val a).toLinearMap L.toLinearMap).trans
    (by rw [SO4.det, one_mul])

theorem det_right (a : SO4) (L : E4 →L[ℝ] E4) :
    (L ∘L SO4.mat a).det = L.det :=
  (LinearMap.det_comp L.toLinearMap (SO4.val a).toLinearMap).trans
    (by rw [SO4.det, mul_one])

def Positive (θ : Solder X E4) (p : StereographicCharts X) : Prop :=
  ∀ x, 0 < (N θ p x).det

theorem Conformal.positive (h : Conformal θ.metric p) (hs : SmoothN P θ)
    (x : E4) (hx : 0 < (N θ p x).det) : Positive θ p := by
  have hc : Continuous (fun x => (N θ p x).det) := by
    rw [continuous_iff_continuousAt]
    intro y
    simpa only [Function.comp_def, det_left] using
      ContinuousLinearMap.continuous_det.continuousAt.comp (hs p y).continuousAt
  intro y
  by_contra! hy
  obtain ⟨z, hz⟩ := intermediate_value_univ y x hc (show 0 ∈ Set.Icc _ _ from ⟨hy, hx.le⟩)
  have : |(N θ p z).det| = 1 := SO4.abs_determinant (h.iso z)
  dsimp only at hz
  rw [hz, abs_zero] at this
  exact zero_ne_one this

theorem Pair.positive [RegularModel X ⊤] (h : Pair θ.metric p q) (hs : SmoothN P θ) :
    ∃ p q, Pair θ.metric p q ∧ Positive θ p ∧ Positive θ q := by
  let R := (h.pos.iso 0).symm
  obtain ⟨q', h'⟩ := h.change R
  have hp : Positive θ (pre p R) := by
    apply h'.pos.positive hs 0
    have hid : N θ (pre p R) 0 = ContinuousLinearMap.id ℝ _ := by
      ext v : 1
      unfold N
      rw [smul_apply, ContinuousLinearMap.comp_apply, diff_pre]
      rw [show (pre p R).f 0 = p.f (R 0) from rfl, map_zero]
      exact (h.pos.iso 0).apply_symm_apply v
    rw [hid]
    change 0 < LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)
    simp
  obtain ⟨x, hx⟩ := exists_ne (0 : E4)
  refine ⟨_, _, h', hp, h'.neg.positive hs (chartTransition x) ?_⟩
  rw [← det_right (Spin4.rot (spinTransition x)), h'.clutchN hx]
  exact hp x

theorem Conformal.frame (h : Conformal θ.metric p) (hp : Positive θ p)
    (hs : SmoothN P θ) :
    ∃ a : X → SO4, P.SmoothFrameOn ⊤ a p.region ∧
      ∀ x, SO4.mat (a (p.f x)) = N θ p x := by
  let A (x : E4) := SO4.mk (h.iso x) (hp x)
  refine ⟨A ∘ p.inv, ?_, fun x => by rw [Function.comp_apply, p.left]; rfl⟩
  intro z hz
  apply SO4.sw_iff.mpr
  refine ((hs p (p.inv z)).comp (p.smooth_inv hz)).smoothWithin.congr_of_mem ?_ hz
  intro y hy
  simp only [Function.comp_apply, map_mul, p.right hy, p.right hz]
  rfl

end Yamabe.RoundSphere.ConformalGeometry

/-! Lifting the pair of frames to spin. -/

namespace Yamabe.RoundSphere.ConformalGeometry

open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]

theorem fromPair (hs : DiffeomorphicSphere X) {P : Bundle X SO4} {θ : Solder X E4}
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    {p q : StereographicCharts X} (h : Pair θ.metric p q)
    (hn : SmoothN P θ) :
    ∃ r : RoundGeometry P, r.solderForm = θ := by
  obtain ⟨p, q, h, hp, hq⟩ := h.positive hn
  obtain ⟨a, ha, ea⟩ := h.pos.frame hp hn
  obtain ⟨b, hb, eb⟩ := h.neg.frame hq hn

  let u := spinTransition ∘ p.inv
  have hov (z : X) (hz : z ∈ p.region ∩ q.region) : p.inv z ≠ 0 := by
    intro he
    apply hz.2
    change z = q.pole
    rw [← p.right hz.1, he, h.pos_zero]
  have hu : SmoothOn ⊤ u (p.region ∩ q.region) := fun z hz =>
    ((sa_spinTransition (hov z hz)).comp (p.smooth_inv hz.1)).smoothWithin

  have hu' (z : X) (hz : z ∈ p.region ∩ q.region) : b z * Spin4.rot (u z) = a z := by
    apply SO4.mat_injective
    have he := h.clutchN (hov z hz)
    rw [← eb, ← ea, h.chartTransition_eq (hov z hz), p.right hz.1] at he
    rw [map_mul]
    exact he
  obtain ⟨Q, A, B, hQ, eQ, hA, hB, eA, eB, eU⟩ :=
    liftFrames Spin4.rot Spin4.pick Spin4.rot_pick Spin4.pick_one Spin4.sa_pick
      hP p.isOpen q.isOpen h.union ha hb hu hu'
  refine ⟨⟨hs, θ, hP, hθ, p, q, h.pos_zero, h.neg_zero, h.chartTransition_eq, Q, hQ, eQ, A, B, hA, hB, ?_, ?_, ?_⟩, rfl⟩
  · intro x v
    have e : Spin4.rot (A (p.f x)) = _ := eA (p.mem x)
    rw [e, ← SO4.mat_apply, ea, conformalFactor_N]
  · intro x v
    have e : Spin4.rot (B (q.f x)) = _ := eB (q.mem x)
    rw [e, ← SO4.mat_apply, eb, conformalFactor_N]
  · intro x _
    rw [eU]
    exact congrArg spinTransition (p.left x)

end Yamabe.RoundSphere.ConformalGeometry

namespace Yamabe.RoundSphere.ConformalGeometry

open Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]

theorem smoothN_of {P : Bundle X SO4} {θ : Solder X E4} (hθ : P.SmoothSolder ⊤ θ) :
    SmoothN P θ := by
  intro p x
  let T := (tangentBundle X).pull p.f
  let Q := (P.push (OrthogonalAction.rot SO4 E4)).pull p.f
  have hθp : (T.hom Q).SmoothSectionAt ⊤ (θ ∘ p.f) x :=
    (Bundle.SmoothSectionAt.pull (hθ _).1 (p.smooth x) :)
  have hr : SmoothAt ⊤ (fun x => (conformalFactor x)⁻¹) x :=
    SmoothAt.of_contDiff (conformalFactor_contDiff.inv (fun x => (conformalFactor_pos x).ne'))
  have hd := p.smooth.smoothSection_diff (m := ⊤) le_top
  rw [tangentBundle_self] at hd
  have hn : (Bundle.hom 1 Q).SmoothSectionAt ⊤ (N θ p) x :=
    Bundle.SmoothSectionAt.smul hr (hθp.clm_comp (hd x))
  exact hn

public theorem roundGeometry
    (hs : DiffeomorphicSphere X) {P : Bundle X SO4} {θ : Solder X E4}
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) :
    ∃ r : RoundGeometry P, θ.vary r.g = r.solderForm := by
  obtain ⟨F, hF, p, q, hpq⟩ := exists_pair hs
  let g := induced F
  have hd : ((tangentBundle X).hom 1).SmoothSection ⊤ (diff F) := by
    have h := hF.smoothSection_diff (m := ⊤) le_top
    rw [tangentBundle_self] at h
    exact h
  have hg : g.SmoothMetric ⊤ := fun x =>
    (Bundle.smoothFiberMetricWithin_const (.std R5)).pull (hd x) (hpq.immersion x)
  have hv : P.SmoothSolder ⊤ (θ.vary g) := fun x => (hθ x).vary (hg x)
  have he : (θ.vary g).metric = g := by
    funext x
    have hi := (hθ x).2.self_of_nhdsWithin (Set.mem_insert _ _)
    exact θ.metric_vary hi (hg x).isGram
  obtain ⟨r, er⟩ := fromPair hs hP hv (show Pair _ p q by rw [he]; exact hpq) (smoothN_of hv)
  refine ⟨r, ?_⟩
  rw [RoundGeometry.g, er, he]

end Yamabe.RoundSphere.ConformalGeometry

end
end OAI

/-! A diffeomorphism to the standard sphere supplies round geometry compatible with the prescribed rotation bundle. -/

namespace OAI

public section

namespace Yamabe.RoundSphere

open Manifolds Monopole
open scoped Yamabe.NormedInstances

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]

/-- Given a solder structure and a hypersphere diffeomorphism, we can
vary the metric to obtain a round structure with the canonical stereographic
description. No assumption is made on the parity of the diffeomorphism. -/
theorem DiffeomorphicSphere.roundGeometry (h : DiffeomorphicSphere X) {P : Bundle X SO4}
    {θ : Solder X E4}
    (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ) :
    ∃ r : RoundGeometry P, θ.vary r.g = r.solderForm :=
  ConformalGeometry.roundGeometry h hP hθ

end Yamabe.RoundSphere

end

end OAI
