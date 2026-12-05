module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.HolonomyFrame
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Solder.Orientation
import OAI.Yamabe.Manifolds.Solder.SolderRotations
import OAI.Yamabe.Manifolds.Orientation.Basic
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Monopole.SpinOriented
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import OAI.Yamabe.Manifolds.Bundle.TransportDependence
import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

/-! # Reflections -/

namespace Yamabe.Localization.Holonomy.DistanceEstimates
open Module Submodule

/-- A positive orthogonal map fixing a hyperplane is identity. -/
theorem iso_fix_high_smallEnergy {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    (h : E ≃ₗᵢ[ℝ] E) (hdet : 0 < LinearMap.det h.toLinearMap)
    (a : F →ₗ[ℝ] E) (ha : Function.Injective a)
    (hdim : finrank ℝ E ≤ finrank ℝ F + 1) (hfix : ∀ v, h (a v) = a v) :
    h = 1 := by
  let K : Submodule ℝ E := (ContinuousLinearMap.id ℝ E - h).ker
  have hK : LinearMap.range a ≤ K := by
    rintro _ ⟨v, rfl⟩
    change a v - h (a v) = 0
    exact sub_eq_zero.mpr (hfix v).symm
  have hdim' : finrank ℝ Kᗮ ≤ 1 := by
    have hK' : finrank ℝ F ≤ finrank ℝ K :=
      (LinearMap.finrank_range_of_inj ha).symm.trans_le (Submodule.finrank_mono hK)
    have := K.finrank_add_finrank_orthogonal
    omega
  obtain ⟨_ | ⟨x, _ | ⟨y, l⟩⟩, hlen, rfl⟩ := h.reflections_generate_dim_aux hdim'
  · rfl
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdet ⊢
    by_cases hx : x = 0
    · ext z
      simp [hx, reflection_eq_self_iff]
    · rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hx] at hdet
      norm_num at hdet
  · simp at hlen

end Yamabe.Localization.Holonomy.DistanceEstimates

/-! # Extending frame tests along an interval -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Monopole Set

/-- A rotation fixing the angular directions is identity. -/
theorem fixing {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {m : ℝ × F →L[ℝ] E4} (hm : m.IsInvertible)
    {r : SO4} (he : ∀ v, SO4.gl r (m (0,v)) = m (0,v)) :
    r = 1 := by
  obtain ⟨e, rfl⟩ := hm
  have eq : SO4.val r = 1 := by
    refine DistanceEstimates.iso_fix_high_smallEnergy _ (SO4.det_pos r)
      (e.toLinearMap.comp (LinearMap.inr ℝ ℝ F)) ?_ ?_ he
    · exact e.injective.comp (fun v w h => congrArg Prod.snd h)
    · rw [← e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]
  exact Subtype.ext eq

venues X E
venues Y F

variable {a b : ℝ} {B : Bundle X SpinGaugeGroup} {f : ℝ × Y → X} {T : FrameTest X Y}

local notation "ℰ" => Set.prod (Icc a b) (univ : Set Y)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
theorem extend_plain
    (hab : a < b) (hf : SmoothOn ⊤ f ℰ)
    (hB : B.Regular ⊤)
    {A : Connection X SpinGaugeGroup} (hA : B.SmoothConnectionOn ⊤ A univ)
    (ht : T.Regular B) (hu : T.dom = univ)
    (htf : T.f = fun y => f (a,y)) :
    ∃ k : ℝ × Y → SpinGaugeGroup,
      let T' : FrameTest X (ℝ × Y) := ⟨ℰ, f, k⟩
      T'.Regular B ∧ T'.pull (Prod.mk a) = T := by
  let γ (x : ℝ × Y) (r : ℝ) := f (r,x.2)
  have hg : SmoothOn ⊤ (Function.uncurry γ) (ℰ ×ˢ Icc a b) :=
    hf.comp (smoothOn_snd.prodMk smoothOn_fst.snd) (fun _ hx => ⟨hx.2,hx.1.2⟩)
  have hr := hA.smoothBundleMapOn_parallelTransportAlong_var (γ := γ) (I := Icc a b) (S := ℰ)
    uniqueDiffOnLeaves_univ (by simpa using hB) (by simpa using hg) (mapsTo_univ ..)
    (convex_Icc ..) smoothOn_fst (smoothOn_const (y := a))
    (fun _ hx => hx.1) (fun _ _ => left_mem_Icc.mpr hab.le)
  have h0 := ht.ho
  rw [hu, htf] at h0
  refine ⟨fun x => T.k x.2 * B.parallelTransportAlong A (γ x) x.1 a,
    ⟨?_,hf,(h0.pull smoothOn_snd (mapsTo_univ ..)).mul hr⟩,?_⟩
  · exact (uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_Icc hab)).prod uniqueDiffOnLeaves_univ
  · exact FrameTest.ext hu.symm htf.symm (funext fun y => by
      change T.k y * B.parallelTransportAlong A _ a a = T.k y
      simp)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ E] in
/-- Correct a plain extension with a `SpinGaugeGroup.split` factor so as to have
the prescribed coframe exactly. To check that the endpoint frame is
unchanged, use that the coframes agree tangentially there. -/
theorem extend_correct
    (hab : a < b)
    {k : ℝ × Y → SpinGaugeGroup} {σ : Solder X E4} {τ : Solder (ℝ × Y) E4}
    (he : ∀ y v, T.θ σ y v = τ (a,y) (0,v))
    (hi : ∀ y, (τ (a,y)).IsInvertible)
    {r : ℝ × Y → SO4} (hr : SmoothOn ⊤ r ℰ) :
    let T' : FrameTest X (ℝ × Y) := ⟨ℰ, f, k⟩
    T'.Regular B → T'.pull (Prod.mk a) = T →
    (∀ x ∈ ℰ, ∀ v, SO4.gl (r x) (T'.θ σ x v) = τ x v) →
    ∃ l : ℝ × Y → SpinGaugeGroup,
      let T'' : FrameTest X (ℝ × Y) := ⟨ℰ, f, l⟩
      T''.Regular B ∧ EqOn (T''.θ σ) τ T''.dom ∧ T''.pull (Prod.mk a) = T := by
  intro T' ht hext hrθ
  have hm (y : Y) : (a,y) ∈ T'.dom := ⟨left_mem_Icc.mpr hab.le,trivial⟩
  have hrt (y : Y) : r (a,y) = 1 := by
    apply fixing (hi y)
    intro v
    conv_lhs => rw [← he y v, ← hext, ht.θ_pull (p := Prod.mk a)
      (smooth_const.prodMk smooth_id) hm]
    dsimp only [Solder.pull, Solder.pullWithin]
    rw [diffWithin_inr (mem_univ _) uniqueDiffOnLeaves_univ]
    exact hrθ _ (hm y) _
  let h := SpinGaugeGroup.split ∘ r
  refine ⟨(T'.reframe h).k, ht.reframe (SpinGaugeGroup.split.smooth.comp_smoothOn hr), ?_, ?_⟩
  · intro x hx
    change (T'.reframe h).θ σ x = τ x
    refine ContinuousLinearMap.ext fun v => ?_
    rw [FrameTest.θ_reframe, show SpinGaugeGroup.rot (h x) = r x by simp [h]]
    exact hrθ x hx v
  · rw [← hext]
    exact FrameTest.ext rfl rfl (funext fun y => by
      change h (a,y) * k (a,y) = k (a,y)
      simp [h,hrt])

end Yamabe.Localization.Holonomy.Transport

public section

/-! # Radial extension of annular frames -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

namespace FrameTest

venues X E
venues Y F

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
private theorem rotate_frame
    {B : Bundle X SpinGaugeGroup} {q : Equation X} (hq : Equation.RegularBackground B.rotationBundle q)
    {T : FrameTest X Y} (ht : T.Regular B)
    {τ : Solder Y E4} (hτ : τ.RegularOn 1 ⊤ T.dom)
    (hg : EqOn (Riemannian.pullWithin T.f T.dom q.metric) τ.metric T.dom)
    (hp : Orientation.PreservesOrientationOn τ.orient q.solderForm.orient T.f T.dom) :
    ∃ r : Y → SO4, SmoothOn ⊤ r T.dom ∧ EqOn ((T.θ q.solderForm).rotate r) τ T.dom := by
  have hθ : T.θ q.solderForm = (q.solderForm.pullWithin T.f T.dom).rotate (SpinGaugeGroup.rot ∘ T.k) := rfl
  have hi (y) (hy : y ∈ T.dom) := (hp y hy).isInvertible
  rw [hθ]
  refine Solder.RegularOn.exists_rotate_eq_one ?_ hτ ?_ ?_
  · intro y hy
    have hv : (B.rotationBundle.pull T.f).SmoothSolderWithin ⊤ (q.solderForm.pullWithin T.f T.dom) T.dom y :=
      (hq.solder _ (mem_univ (T.f y))).pullWithin hy ht.ud ((ht.so _ hy).of_le le_top)
        (Filter.Eventually.of_forall (fun _ => trivial)) (hi y hy)
    have hr := (ht.ho _ hy).push SpinGaugeGroup.rot
    rw [Bundle.push_one] at hr
    exact Solder.smoothSolderWithin_one.mp (hv.rotate hr)
  · rw [Solder.metric_rotate, Solder.metric_pullWithin]
    exact hg
  · rw [Solder.orient_rotate]
    exact fun y hy => (q.solderForm.orient_pullWithin _ _ (hi y hy)
      (hq.solder _ (mem_univ _)).isInvertible).trans (hp.eqOn_pullWithin hy).symm

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [FiniteDimensional ℝ E] in
/-- Extend an endpoint frame to the whole annulus in a prescribed solder.
The compatibility hypothesis on the endpoint only uses tangential
directions. Configuration and equation supply a smooth connection
for the extension, and the equation specifies the solder on X. -/
theorem extend_radial
    {B : Bundle X SpinGaugeGroup} {z : Configuration X} {q : Equation X}
    (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) (hq : Equation.RegularBackground B.rotationBundle q)
    {a b : ℝ} (hab : a < b)
    {f : ℝ × Y → X} (hf : SmoothOn ⊤ f (Icc a b ×ˢ univ))
    {τ : Solder (ℝ × Y) E4} (hτ : Solder.RegularOn 1 ⊤ τ (Icc a b ×ˢ univ))
    (hg : EqOn (Riemannian.pullWithin f (Icc a b ×ˢ univ) q.metric) τ.metric (Icc a b ×ˢ univ))
    (hp : Orientation.PreservesOrientationOn τ.orient q.solderForm.orient f (Icc a b ×ˢ univ))
    {T : FrameTest X Y} (ht : T.Regular B) (hu : T.dom = univ)
    (htf : T.f = fun y => f (a,y))
    (he : ∀ y v, T.θ q.solderForm y v = τ (a,y) (0,v)) :
    ∃ k : ℝ × Y → SpinGaugeGroup,
      let T' : FrameTest X (ℝ × Y) := ⟨Icc a b ×ˢ univ, f, k⟩
      T'.Regular B ∧ EqOn (T'.θ q.solderForm) τ T'.dom ∧ T'.pull (fun y => (a,y)) = T := by
  have hA := (Bundle.smoothConnectionOn_joinConn_iff uniqueDiffOnLeaves_univ ((hB.of_le le_top).regularOn)).mpr
    ⟨hq.alpha, show B.adjointGaugeBundle.SmoothConnectionOn ⊤ z.A univ from fun x _ => (hz x).A⟩
  obtain ⟨k,hk,hkt⟩ := Transport.extend_plain hab hf hB hA ht hu htf
  obtain ⟨r,hr,heq⟩ := rotate_frame hq hk hτ hg hp
  refine Transport.extend_correct hab he ?_ hr hk hkt ?_
  · exact fun y => (hτ (a,y) ⟨left_mem_Icc.mpr hab.le,trivial⟩).isInvertible
  · exact fun x hx v => DFunLike.congr_fun (heq hx) v

end FrameTest

end Yamabe.Localization.Holonomy

end
end
end OAI
