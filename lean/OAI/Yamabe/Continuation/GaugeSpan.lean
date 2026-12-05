module

public import OAI.Yamabe.Continuation.FrameSpanning
public import OAI.Yamabe.Manifolds.Bundle.SobolevSections
public import OAI.Yamabe.Manifolds.Bundle.SobolevProducts
public import OAI.Yamabe.Manifolds.Riemannian.Exists
public import OAI.Yamabe.Manifolds.Bundle.Bundle
public import OAI.Yamabe.Manifolds.Bundle.Tensors
public import OAI.Yamabe.Continuation.ConfigurationSources
public import OAI.Yamabe.Continuation.PointwiseSpanning
public import OAI.Yamabe.Continuation.FixedEquations
public import OAI.Yamabe.Manifolds.Bundle.Projections
public import OAI.Yamabe.Continuation.ScalarSpan
public import OAI.Yamabe.Continuation.ProbeSource
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Continuation.MatterSign

namespace OAI

/-!
# Scalar span criterion from pointwise hitting (Sobolev sections)
-/

public section
noncomputable section

namespace Yamabe.Continuation.StratumInduction.Lifting

open Set Filter Topology

open Manifolds Sobolev Function
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

sobModel X (Rn 4)
variable [CompactSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : VectorBundle X E} {m : ℕ} [HighOrder m]

namespace Frame

theorem inv_iff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (T : A →L[ℝ] A) : T.IsInvertible ↔ Bijective T := by
  refine ⟨?_, fun hb => ⟨ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2), rfl⟩⟩
  rintro ⟨e,rfl⟩
  exact e.bijective

theorem invert (hV : V.Regular ⊤)
    {T : X → E →L[ℝ] E} (hT : (V.hom V).SobolevSection m T) :
    IsOpen {x | Bijective (T x)} ∧
    ((∀ x, Bijective (T x)) → ∃ L : V.SobolevSections m →L[ℝ] V.SobolevSections m,
      ∀ v x, T x (L v x) = v x) := by
  constructor
  · have hc : (V.hom V).SmoothSection 0 T :=
      hT.smoothSection (hV.hom hV) (by
        rw [zero_add]
        exact_mod_cast le_trans (by decide : 4 ≤ 16) (high_order m))
    simp_rw [← inv_iff]
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h := Bundle.SmoothSectionWithin.eventually_isInvertible (hc x) hx
    rwa [nhdsWithin_univ] at h
  · intro h
    obtain ⟨e,he⟩ := (inv_iff _).mpr (Bundle.bijective_mapSobolev hV hV hT h)
    refine ⟨e.symm, fun v x => ?_⟩
    rw [← Bundle.mapSobolev_apply hV hV hT, ← he]
    exact congrArg (HilbertSections.eval x) (e.apply_symm_apply v)

theorem sobolev_sections (hV : V.Regular ⊤)
    {s : X → E →L[ℝ] E} (hs : (V.hom V).SmoothSection ⊤ s) (hi : ∀ x, Involutive (s x)) :
    Sections (fun x => (HilbertSections.eval x : V.SobolevSections m →L[ℝ] E))
      (fun x (r : (1 : VectorBundle X ℝ).SobolevSections m) => r x) s := by
  obtain ⟨g,hg⟩ := hV.exists_smoothFiberMetric
  obtain ⟨hsm,hgram⟩ := Bundle.smoothFiberMetric_iff.mp hg
  have h1 : (1 : VectorBundle X ℝ).Regular ⊤ := Bundle.regular_one
  have hd (u : V.SobolevSections m) : (V.hom (1 : VectorBundle X ℝ)).SobolevSection m (fun x => g x (u x)) :=
    (hsm.sob (hV.hom (hV.hom h1))).clm_apply u.property hV (hV.hom h1)
  refine ⟨fun _ _ h => HilbertSections.val_injective (funext h), hi, ?_, g,
    (fun x y => (hgram x).self_eq_zero.mp),
    (fun u => ⟨_,Bundle.mapSobolev_apply hV h1 (hd u)⟩), ?_⟩
  · exact ⟨_,Bundle.smulSobolev_apply hV⟩
  intro n u T
  let A := (V.hom V).SobolevSections m
  let I : A := ⟨_,Bundle.smoothSection_clm_id.sob (hV.hom hV)⟩
  let S : A := ⟨_,hs.sob (hV.hom hV)⟩
  let P (i : Fin n) : A :=
    ⟨fun x => (g x (u i x)).smulRight (u i x), (hd _).smulRight (u i).property hV hV⟩
  let F := I - S + ∑ i, P i
  have he : T = F.val := by
    funext x
    change _ = HilbertSections.eval x (I - S + ∑ i, P i)
    rw [map_add, map_sub, map_sum]
    rfl
  rw [he]
  exact invert hV F.property

theorem sobolev_span (hV : V.Regular ⊤)
    {s : X → E →L[ℝ] E} (hs : (V.hom V).SmoothSection ⊤ s) (hi : ∀ x, Involutive (s x))
    {I Z Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] V.SobolevSections m) (π : V.SobolevSections m →L[ℝ] Y) (hπ : ∀ y, π (ι y) = y)
    (fixed : ∀ y x, s x (ι y x) = ι y x)
    {U : Set Z} {p : I → ℝ → Z → Y}
    (times : ∀ i (a : X → ℝ), Smooth ⊤ a → ∃ j, ∀ t, ∀ z ∈ U, ∀ x,
      ι (p j t z) x = a x • ι (p i t z) x)
    (hit : ∀ t, ∀ z ∈ U, ∀ x v, s x v = v → ∃ i, ι (p i t z) x = v) :
    HasScalarSpan U p :=
  (sobolev_sections hV hs hi).span (Bundle.dense_smoothSection Bundle.regular_one) ι π hπ fixed
    (fun i _ h => times i _ h) hit

end Frame
end Yamabe.Continuation.StratumInduction.Lifting

end
end
end OAI

namespace OAI

/-!
# Scalar span condition in the concrete gauge problem (implementation)
-/

public section
noncomputable section

namespace Yamabe.Continuation.StratumInduction.Lifting

open Set Filter Topology

open Manifolds Sobolev Monopole Gauge RoundSphere Clutching ResolventProbe PerturbedEquations
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
    {q : ℝ → Equation X} {m : ℕ} [HighOrder m]

variable (hs : DiffeomorphicSphere X)
    (hr : B.rotationBundle = P) (hq : ∀ t, (q t).RegularBackground P)
    (hn : ∀ t, ∀ i : Fin 3, charge (q t).solderForm.orient B.adjointGaugeBundle (some i) < 0)
include hs hr hq hn

theorem free_span :
    HasScalarSpan (freeLocus B (m+1))
      (fun (σ : Source P) t x => σ.configurationOperator (q t) B m x) := by
  have hB : B.Regular ⊤ := Fact.out
  refine Frame.sobolev_span hB.equationTarget Bundle.smoothSection_clm_id (fun _ _ => rfl)
    (.id ℝ _) (.id ℝ _) (fun _ => rfl) (fun _ _ => rfl) ?_ ?_
  · intro σ a ha
    exact ⟨σ.mul ha, fun t z _ x => σ.mul_configurationOperator_apply hB hr (hq t) ha z x⟩
  · intro t z hz x v _
    exact Source.pointwise_span hs hB hr (hq t) (hn t) hz.1 x v (fun h => (h hz).elim)

theorem fixed_span_of_probes {Z : Type} {U : Set Z}
    (c : Z → ConfigurationSpace B (m+1)) (hc : ∀ z ∈ U, c z ∈ trilinearLocus B (m+1))
    {p : Source P → ℝ → Z → Fixed (eqSign B m)}
    (hp : ∀ (σ : Source P) t, ∀ z ∈ U, (p σ t z).val = σ.configurationOperator (q t) B m (c z)) :
    HasScalarSpan U p := by
  have hB : B.Regular ⊤ := Fact.out
  refine Frame.sobolev_span hB.equationTarget (outSign_smooth B) (fun _ => outSign_involutive)
    (Fixed (eqSign B m)).subtypeL _ (proj_coe (eqSign_involutive B m)) ?_ ?_ ?_
  · exact fun y x => (eqSign_apply B m y x).symm.trans (congrArg (HilbertSections.eval x) y.property)
  · intro σ a ha
    refine ⟨σ.mul ha, fun t z hz x => ?_⟩
    change (p _ t z).val x = _ • (p σ t z).val x
    rw [hp _ t z hz, hp σ t z hz]
    exact σ.mul_configurationOperator_apply hB hr (hq t) ha _ x
  · intro t z hz x v hv
    obtain ⟨σ,h⟩ := Source.pointwise_span hs hB hr (hq t) (hn t) (hc z hz) x v
      (fun _ => (outSign_fixed_iff v).mp hv)
    exact ⟨σ,(congrArg (HilbertSections.eval x) (hp σ t z hz)).trans h⟩

end Yamabe.Continuation.StratumInduction.Lifting

end
end
end OAI

namespace OAI

/-!
# Scalar span condition in the concrete gauge problem

For probe sources, on the free locus and for the fixed-point problem.
The implementation uses the pointwise hitting theorem for probe sources,
then a finite global frame argument (Gram operator on sections).
-/

public section
noncomputable section

namespace Yamabe.Continuation.StratumInduction.Lifting

open Manifolds Sobolev Monopole Gauge RoundSphere Clutching ResolventProbe PerturbedEquations
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X] [ConnectedSpace X]
variable {P : Bundle X SO4} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
    {q : ℝ → Equation X} {m : ℕ} [HighOrder m]

variable (hs : DiffeomorphicSphere X)
    (hr : B.rotationBundle = P) (hq : ∀ t, (q t).RegularBackground P)
    (hn : ∀ t, ∀ i : Fin 3, charge (q t).solderForm.orient B.adjointGaugeBundle (some i) < 0)
include hs hr hq hn

/-- Scalar span for a probe family obtained by restricting sources, with
the target restricted to the fixed subspace. -/
theorem fixed_span {Z : Type} {U : Set Z}
    (c : Z → ConfigurationSpace B (m+1)) (hc : ∀ z ∈ U, c z ∈ trilinearLocus B (m+1))
    {p : Source P → ℝ → Z → Fixed (eqSign B m)}
    (hp : ∀ (σ : Source P) t, ∀ z ∈ U, (p σ t z).val = σ.configurationOperator (q t) B m (c z)) :
    HasScalarSpan U p :=
  (fixed_span_of_probes hs hr hq hn c hc hp)

end Yamabe.Continuation.StratumInduction.Lifting

end

end

end OAI
