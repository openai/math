module

public import OAI.Yamabe.Elliptic.AdjointDef
public import OAI.Yamabe.Elliptic.L2Pairing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.Yamabe.Elliptic.FirstOrderBasic
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Exists
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianDivergence
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.Bundle.SectionTests
import OAI.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-!
# Existence of formal adjoints

Proof outline.
-/

set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Elliptic.IntegrationByParts

open Yamabe.Manifolds Function Filter
open scoped Topology Yamabe.NormedInstances

variable {X E V W : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {g : Riemannian X} {P : VectorBundle X V} {Q : VectorBundle X W}
  {h : X → Gram V} {k : X → Gram W}
  {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
  {D' : (X → W) → X → V} {σ' : X → (E →L[ℝ] ℝ) → W → V}

/-! ### Flux -/

omit [FiniteDimensional ℝ W] in
private theorem lin₂ (hd : FirstOrder P Q D σ)
    (x : X) (ξ : E →L[ℝ] ℝ) : IsLinearMap ℝ (σ x ξ) :=
  ⟨fun _ _ => hd.sym_add_right .., fun _ _ => hd.sym_smul_right ..⟩

private theorem repr_bidual (l : (V →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    ∃ z : V, ∀ ξ : V →L[ℝ] ℝ, ξ z = l ξ :=
  let l' : Module.Dual ℝ (Module.Dual ℝ V) :=
    l ∘ₗ LinearMap.toContinuousLinearMap.toLinearMap
  ⟨(Module.evalEquiv ℝ V).symm l', fun ξ =>
    Module.apply_evalEquiv_symm_apply ℝ V ξ.toLinearMap l'⟩

omit [FiniteDimensional ℝ W] in
public theorem eval_flux (hd : FirstOrder P Q D σ) (_hP : P.Regular ⊤) (_hQ : Q.Regular ⊤)
    (k : X → Gram W) (u : X → V) (v : X → W) (x : X) (ξ : E →L[ℝ] ℝ) :
    ξ (flux k σ u v x) = k x (σ x ξ (u x)) (v x) := by
  have lin : IsLinearMap ℝ (fun ξ => σ x ξ (u x)) :=
    ⟨fun _ _ => hd.sym_add_left .., fun _ _ => hd.sym_smul_left ..⟩
  obtain ⟨z, hz⟩ := repr_bidual
    (((k x).flip (v x)).toLinearMap ∘ₗ lin.mk' _)
  rw [flux_eq (z := z) hz]
  exact hz ξ

omit [FiniteDimensional ℝ V] in
private theorem sa_gram (hh : P.SmoothFiberMetric ⊤ h) {x : X} {n : ℕ∞}
    {u v : X → V} (hu : P.SmoothSectionAt n u x) (hv : P.SmoothSectionAt n v x) :
    SmoothAt n (fun y => h y (u y) (v y)) x := by
  have hh' : (P.hom (P.hom 1)).SmoothSectionAt ⊤ h x := (hh x).1
  exact Bundle.smoothSectionAt_one.mp (((hh'.of_le le_top).clm_apply hu).clm_apply hv)

-- Test against smooth dual sections; reduces to regularity of the symbol.
omit [FiniteDimensional ℝ W] in
public theorem flux_regular (hd : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hk : Q.SmoothFiberMetric ⊤ k) {n : ℕ∞} {u : X → V} {v : X → W} {x : X}
    (hu : P.SmoothSectionAt n u x) (hv : Q.SmoothSectionAt n v x) :
    (tangentBundle X).SmoothSectionAt n (flux k σ u v) x := by
  rw [Bundle.smoothSectionAt_iff_dual]
  intro ξ hξ
  simp_rw [eval_flux hd hP hQ]
  apply sa_gram hk _ hv
  exact hd.sym_regular hP hξ hu

/-! ### Descent -/

/-- A functional on sections that respects multiplication by functions
(at a point) factors through evaluation in the fiber. No extension or
cutoff needed: the section has a frame expansion that holds *everywhere*. -/
private theorem descend {x : X} (r : (X → V) → ℝ)
    (ha : ∀ {u v}, P.SmoothSectionAt 1 u x → P.SmoothSectionAt 1 v x → r (u + v) = r u + r v)
    (hs : ∀ {f : X → ℝ} {u}, SmoothAt 1 f x → P.SmoothSectionAt 1 u x → r (f • u) = f x * r u) :
    ∃ l : V →L[ℝ] ℝ, ∀ u, P.SmoothSectionAt 1 u x → l (u x) = r u := by
  classical
  let b := Module.finBasis ℝ V
  let e (i) (y : X) := P.frame x y (b i)
  let c i := (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, r (e i) • (c i ∘L (P.frame x x).symm.toContinuousLinearMap), ?_⟩
  intro u hu
  let f i y := c i ((P.frame x y).symm (u y))
  have h_expand : (∑ i, f i • e i) = u := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply', e, ← map_smul, ← map_sum]
    exact (congrArg (P.frame x y) (b.sum_repr _)).trans ((P.frame x y).apply_symm_apply _)
  have hf i : SmoothAt 1 (f i) x := hu.smoothAt.clm (c i)
  have he i : P.SmoothSectionAt 1 (e i) x := Bundle.smoothSectionWithin_frame_apply smoothWithin_const
  have hsumm (s) : P.SmoothSectionAt 1 (∑ i ∈ s, f i • e i) x ∧
      r (∑ i ∈ s, f i • e i) = ∑ i ∈ s, r (e i) * f i x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨Bundle.smoothSectionAt_zero, ?_⟩
      have h₀ : P.SmoothSectionAt 1 0 x := Bundle.smoothSectionAt_zero
      simpa using ha h₀ h₀
    | @insert i s hi ih =>
      have h₁ : P.SmoothSectionAt 1 (f i • e i) x := (he i).smul (hf i)
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      refine ⟨h₁.add ih.1, ?_⟩
      rw [ha h₁ ih.1, hs (hf i) (he i), mul_comm, ih.2]
  have hr := (hsumm Finset.univ).2
  rw [h_expand] at hr
  rw [hr, sum_apply]
  rfl

/-! ### Adjoint construction -/

-- The first-order term will cancel from this expression.
private def residual (g : Riemannian X) (k : X → Gram W) (D : (X → V) → X → W)
    (σ : X → (E →L[ℝ] ℝ) → V → W) (u : X → V) (v : X → W) (x : X) : ℝ :=
  k x (D u x) (v x) - divergence g (flux k σ u v) x

private structure RegularOperator (g : Riemannian X) (P : VectorBundle X V) (Q : VectorBundle X W)
    (h : X → Gram V) (k : X → Gram W)
    (D : (X → V) → X → W) (σ : X → (E →L[ℝ] ℝ) → V → W) : Prop where
  op : FirstOrder P Q D σ
  hg : Riemannian.SmoothMetric ⊤ g
  hP : P.Regular ⊤
  hQ : Q.Regular ⊤
  hh : P.SmoothFiberMetric ⊤ h
  hk : Q.SmoothFiberMetric ⊤ k

omit [FiniteDimensional ℝ V] in
private theorem realize (P : VectorBundle X V) (x : X) (v : V) :
    ∃ u, P.SmoothSectionAt ⊤ u x ∧ u x = v :=
  ⟨fun y => P.frame x y ((P.frame x x).symm v), Bundle.smoothSectionWithin_frame_apply smoothWithin_const,
    (P.frame x x).apply_symm_apply _⟩

namespace RegularOperator

variable (S : RegularOperator g P Q h k D σ)
include S

variable {x : X} {u u' : X → V} {v v' : X → W} {f : X → ℝ}

-- Additivity in the test section
omit [FiniteDimensional ℝ W] in
private theorem add_left (hu : P.SmoothSectionAt 1 u x) (hu' : P.SmoothSectionAt 1 u' x)
    (hv : Q.SmoothSectionAt 1 v x) :
    residual g k D σ (u + u') v x =
      residual g k D σ u v x + residual g k D σ u' v x := by
  have he : flux k σ (u + u') v = flux k σ u v + flux k σ u' v := by
    funext y
    apply flux_eq
    intro ξ
    rw [Pi.add_apply, map_add, eval_flux S.op S.hP S.hQ, eval_flux S.op S.hP S.hQ,
      Pi.add_apply, (lin₂ S.op _ _).map_add, map_add,
      add_apply]
  unfold residual
  rw [he, divergence_add (flux_regular S.op S.hP S.hQ S.hk hu hv)
      (flux_regular S.op S.hP S.hQ S.hk hu' hv),
    S.op.add hu hu', map_add, add_apply, add_sub_add_comm]

-- Symbol cancellation in the test section
omit [FiniteDimensional ℝ W] in
private theorem smul_left (hf : SmoothAt 1 f x) (hu : P.SmoothSectionAt 1 u x)
    (hv : Q.SmoothSectionAt 1 v x) :
    residual g k D σ (f • u) v x = f x * residual g k D σ u v x := by
  have he : flux k σ (f • u) v = f • flux k σ u v := by
    funext y
    apply flux_eq
    intro ξ
    rw [Pi.smul_apply', map_smul, eval_flux S.op S.hP S.hQ, Pi.smul_apply',
      (lin₂ S.op _ _).map_smul, map_smul, smul_apply]
  unfold residual
  rw [he, divergence_smul hf (flux_regular S.op S.hP S.hQ S.hk hu hv),
    eval_flux S.op S.hP S.hQ, S.op.leibniz hf hu,
    map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, add_sub_add_right_eq_sub, mul_sub]

-- Representation of the descended linear functional
omit [FiniteDimensional ℝ W] in
private theorem green (hu : P.SmoothSectionAt 1 u x) (hv : Q.SmoothSectionAt 1 v x) :
    k x (D u x) (v x) - h x (u x) (adjOp g P h k D σ v x) =
      divergence g (flux k σ u v) x := by
  obtain ⟨l, hl⟩ := descend (fun u => residual g k D σ u v x)
    (fun hu hu' => S.add_left hu hu' hv)
    (fun hf hu => S.smul_left hf hu hv)
  refine adjOp_spec_of_exists ⟨(h x).inverse l, fun u hu => ?_⟩ hu
  rw [(S.hh.isGram x).symm, (S.hh.isGram x).apply_inverse, hl u hu]
  exact sub_sub_cancel _ _

omit [FiniteDimensional ℝ W] in
private theorem pairing (hu : P.SmoothSectionAt 1 u x) (hv : Q.SmoothSectionAt 1 v x) :
    h x (u x) (adjOp g P h k D σ v x) = residual g k D σ u v x := by
  unfold residual
  rw [← S.green hu hv, sub_sub_cancel]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
private theorem ext (x : X) {a b : V}
    (he : ∀ u, P.SmoothSectionAt 1 u x → h x (u x) a = h x (u x) b) : a = b := by
  apply (S.hh.isGram x).ext_right
  intro v
  obtain ⟨u, hu, rfl⟩ := realize P x v
  exact he u (hu.of_le le_top)

omit [FiniteDimensional ℝ W] in
private theorem symbol (x : X) (ξ : E →L[ℝ] ℝ) (a : V) (b : W) :
    k x (σ x ξ a) b = -h x a (adjSym h k σ x ξ b) := by
  let A : V →L[ℝ] W := LinearMap.toContinuousLinearMap ((lin₂ S.op x ξ).mk' _)
  refine adjSym_spec_of_exists ⟨-((h x).adj (k x) A b), fun a => ?_⟩ a
  rw [map_neg, neg_neg, (S.hh.isGram x).apply_adj_right (S.hk.isGram x)]
  rfl

-- To prove the operator rules, pair with values of test sections.
omit [FiniteDimensional ℝ W] in
private theorem add (hv : Q.SmoothSectionAt 1 v x) (hv' : Q.SmoothSectionAt 1 v' x) :
    adjOp g P h k D σ (v + v') x =
      adjOp g P h k D σ v x + adjOp g P h k D σ v' x := by
  apply S.ext x
  intro u hu
  have hs : Q.SmoothSectionAt 1 (v + v') x := hv.add hv'
  rw [map_add, S.pairing hu hs, S.pairing hu hv, S.pairing hu hv']
  have he : flux k σ u (v + v') = flux k σ u v + flux k σ u v' := by
    funext y
    apply flux_eq
    intro ξ
    rw [Pi.add_apply, map_add, eval_flux S.op S.hP S.hQ, eval_flux S.op S.hP S.hQ,
      Pi.add_apply, map_add]
  unfold residual
  rw [he, divergence_add (flux_regular S.op S.hP S.hQ S.hk hu hv)
      (flux_regular S.op S.hP S.hQ S.hk hu hv'),
    Pi.add_apply, map_add, add_sub_add_comm]

omit [FiniteDimensional ℝ W] in
private theorem leibniz (hf : SmoothAt 1 f x) (hv : Q.SmoothSectionAt 1 v x) :
    adjOp g P h k D σ (f • v) x =
      f x • adjOp g P h k D σ v x + adjSym h k σ x (Manifolds.diff f x) (v x) := by
  apply S.ext x
  intro u hu
  have hs : Q.SmoothSectionAt 1 (f • v) x := hv.smul hf
  rw [map_add, map_smul, S.pairing hu hs, S.pairing hu hv]
  have he : flux k σ u (f • v) = f • flux k σ u v := by
    funext y
    apply flux_eq
    intro ξ
    rw [Pi.smul_apply', map_smul, eval_flux S.op S.hP S.hQ, Pi.smul_apply', map_smul]
  unfold residual
  rw [he, divergence_smul hf (flux_regular S.op S.hP S.hQ S.hk hu hv),
    eval_flux S.op S.hP S.hQ, S.symbol, Pi.smul_apply', map_smul]
  simp only [smul_eq_mul, ← sub_sub, sub_neg_eq_add, ← mul_sub]

-- Pair the adjoint section with smooth dual sections; by the Green
-- formula this reduces to regularity of D, metrics and divergence.
omit [FiniteDimensional ℝ W] in
private theorem smooth (hv : Q.SmoothSectionAt ⊤ v x) :
    P.SmoothSectionAt ⊤ (adjOp g P h k D σ v) x := by
  rw [Bundle.smoothSectionAt_iff_dual]
  intro ξ hξ
  let u (y) := (h y).inverse (ξ y)
  have hu : P.SmoothSectionAt ⊤ u x := by
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hh : (P.hom P.dual).SmoothSectionAt ⊤ h x := (S.hh x).1
    exact (hh.clm_inverse (S.hh.isGram x).isInvertible).clm_apply hξ
  have hr : SmoothAt ⊤ (residual g k D σ u v) x := by
    apply (sa_gram S.hk (S.op.smooth hu) hv).sub
    have hf := flux_regular S.op S.hP S.hQ S.hk hu hv
    exact Bundle.SmoothSectionWithin.divergence (n := ⊤) uniqueDiffOnLeaves_univ (Set.mem_univ _) (S.hg x) hf
  apply hr.congr_of_eventuallyEq
  filter_upwards [hu.eventually (S.hP x), hv.eventually (S.hQ x)] with y huy hvy
  rw [← S.pairing (huy.of_le le_top) (hvy.of_le le_top)]
  exact congrArg (· (adjOp g P h k D σ v y)) ((S.hh.isGram y).apply_inverse (ξ y)).symm

omit [FiniteDimensional ℝ W] in
private theorem result :
    Adjoint g P Q h k D σ (adjOp g P h k D σ) (adjSym h k σ) where
  hg := S.hg
  hP := S.hP
  hQ := S.hQ
  hh := S.hh
  hk := S.hk
  op := S.op
  op' := {
    smooth := S.smooth
    add := S.add
    leibniz := S.leibniz }
  green := S.green

end RegularOperator

omit [FiniteDimensional ℝ W] in
public theorem adjoint (hd : FirstOrder P Q D σ)
    (hg : Riemannian.SmoothMetric ⊤ g) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hh : P.SmoothFiberMetric ⊤ h) (hk : Q.SmoothFiberMetric ⊤ k) :
    Adjoint g P Q h k D σ (adjOp g P h k D σ) (adjSym h k σ) :=
  RegularOperator.result ⟨hd, hg, hP, hQ, hh, hk⟩

/-! ### Consequences -/

section Pair

variable (A : Adjoint g P Q h k D σ D' σ')
include A

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem setup : RegularOperator g P Q h k D σ :=
  ⟨A.op, A.hg, A.hP, A.hQ, A.hh, A.hk⟩

omit [FiniteDimensional ℝ W] in
public theorem op_eq {v : X → W} {x : X} (hv : Q.SmoothSectionAt 1 v x) :
    D' v x = adjOp g P h k D σ v x := by
  apply (setup A).ext x
  intro u hu
  exact sub_right_inj.mp ((A.green hu hv).trans ((setup A).green hu hv).symm)

omit [FiniteDimensional ℝ W] in
public theorem sym_eq : σ' = adjSym h k σ := by
  funext x
  exact A.op'.sym_unique (setup A).result.op' fun hv => op_eq A (hv.of_le le_top)

omit [FiniteDimensional ℝ W] in
public theorem symbol (x : X) (ξ : E →L[ℝ] ℝ) (a : V) (b : W) :
    k x (σ x ξ a) b = -h x a (σ' x ξ b) := by
  rw [sym_eq A]
  exact (setup A).symbol x ξ a b

omit [FiniteDimensional ℝ W] in
private theorem flux_swap (u : X → V) (v : X → W) : flux h σ' v u = -flux k σ u v := by
  funext x
  apply flux_eq
  intro ξ
  rw [Pi.neg_apply, map_neg, eval_flux A.op A.hP A.hQ, symbol A, neg_neg]
  exact (A.hh.isGram x).symm _ _

omit [FiniteDimensional ℝ W] in
public theorem symm : Adjoint g Q P k h D' σ' D σ := by
  refine ⟨A.hg, A.hQ, A.hP, A.hk, A.hh, A.op', A.op, ?_⟩
  intro x v u hv hu
  rw [(A.hh.isGram x).symm, (A.hk.isGram x).symm, ← neg_sub, A.green hu hv, flux_swap A]
  rw [divergence_neg]

public theorem symbol_injective_iff (x : X) (ξ : E →L[ℝ] ℝ) :
    Injective (σ x ξ) ↔ Surjective (σ' x ξ) := by
  let L := (lin₂ A.op x ξ).mk' _
  let M := (lin₂ A.op' x ξ).mk' _
  have hm (a : V) (b : W) : k x (L a) b = -h x a (M b) := symbol A x ξ a b
  change Injective L ↔ Surjective M
  constructor
  · intro hL
    have hs : Surjective (M.comp L) := by
      apply LinearMap.surjective_of_injective
      rw [injective_iff_map_eq_zero]
      intro a ha
      change M (L a) = 0 at ha
      apply hL
      rw [map_zero]
      exact (A.hk.isGram x).self_eq_zero.mp (by rw [hm, ha, map_zero, neg_zero])
    intro a
    obtain ⟨c, hc⟩ := hs a
    exact ⟨L c, hc⟩
  · intro hM a b hab
    apply (A.hh.isGram x).ext_left
    intro c
    obtain ⟨d, rfl⟩ := hM c
    rw [← neg_inj, ← hm, ← hm, hab]

public theorem symbol_bijective_iff (x : X) (ξ : E →L[ℝ] ℝ) :
    Bijective (σ x ξ) ↔ Bijective (σ' x ξ) := by
  unfold Bijective
  rw [symbol_injective_iff A, symbol_injective_iff (symm A), and_comm]

end Pair

variable [Unparameterized X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]

public theorem exists_adjoint (hd : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) :
    ∃ g h k D' σ', Adjoint g P Q h k D σ D' σ' := by
  obtain ⟨g, hg⟩ := Riemannian.exists_smoothMetric_top X
  obtain ⟨h, hh⟩ := hP.exists_smoothFiberMetric
  obtain ⟨k, hk⟩ := hQ.exists_smoothFiberMetric
  exact ⟨g, h, k, _, _, adjoint hd hg hP hQ hh hk⟩

/-! ### L² pairing -/

open MeasureTheory

variable [MeasurableSpace X] [BorelSpace X]

section Dot

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] [Unparameterized X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [BorelSpace X] in
public theorem l2Pairing_comm (g : Riemannian X) (hh : P.SmoothFiberMetric ⊤ h) (u v : X → V) :
    l2Pairing g h u v = l2Pairing g h v u :=
  integral_congr_ae (Eventually.of_forall fun x => (hh.isGram x).symm _ _)

omit [Unparameterized X] [T2Space X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [FiniteDimensional ℝ V] in
private theorem continuous_gram (hh : P.SmoothFiberMetric ⊤ h)
    {u v : X → V} (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v) :
    Continuous (fun x => h x (u x) (v x)) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    (sa_gram hh (hu x) (hv x)).continuousAt

variable (hg : Riemannian.SmoothMetric ⊤ g) (hP : P.Regular ⊤) (hh : P.SmoothFiberMetric ⊤ h)
  {u v w : X → V}
include hg hP hh

omit hP hh [FiniteDimensional ℝ V] in
public theorem integrable_gram (_hP : P.Regular ⊤) (hh : P.SmoothFiberMetric ⊤ h)
    (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v) :
    Integrable (fun x => h x (u x) (v x)) g.volumeMeasure := by
  have : IsLocallyFiniteMeasure g.volumeMeasure := hg.isLocallyFiniteMeasure
  exact (continuous_gram hh hu hv).integrable_of_hasCompactSupport (.of_compactSpace _)

omit [FiniteDimensional ℝ V] in
public theorem l2Pairing_add_left (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v)
    (hw : P.SmoothSection 0 w) :
    l2Pairing g h (u + v) w = l2Pairing g h u w + l2Pairing g h v w := by
  unfold l2Pairing
  simp only [Pi.add_apply, map_add, add_apply]
  exact integral_add (integrable_gram hg hP hh hu hw) (integrable_gram hg hP hh hv hw)

omit [FiniteDimensional ℝ V] in
public theorem l2Pairing_add_right (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v)
    (hw : P.SmoothSection 0 w) :
    l2Pairing g h u (v + w) = l2Pairing g h u v + l2Pairing g h u w := by
  rw [l2Pairing_comm g hh u, l2Pairing_add_left hg hP hh hv hw hu,
    l2Pairing_comm g hh v u, l2Pairing_comm g hh w u]

omit [FiniteDimensional ℝ V] in
private theorem l2Pairing_pos (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v)
    (hn : ∀ x, 0 ≤ h x (u x) (v x)) {x : X} (hp : 0 < h x (u x) (v x)) :
    0 < l2Pairing g h u v := by
  have : g.volumeMeasure.IsOpenPosMeasure := hg.isOpenPosMeasure
  exact integral_pos_of_integrable_nonneg_nonzero (continuous_gram hh hu hv)
    (integrable_gram hg hP hh hu hv) hn hp.ne'

omit [FiniteDimensional ℝ V] in
public theorem l2Pairing_self_pos (hu : P.SmoothSection 0 u) (hne : u ≠ 0) :
    0 < l2Pairing g h u u := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  exact l2Pairing_pos hg hP hh hu hu (fun x => (hh.isGram x).nonneg _) ((hh.isGram x).pos hx)

-- Nondegeneracy against smooth sections by a cutoff near a nonzero value.
omit [FiniteDimensional ℝ V] in
public theorem eq_zero_of_l2Pairing_eq_zero (hu : P.SmoothSection 0 u)
    (htest : ∀ v, P.SmoothSection ⊤ v → l2Pairing g h u v = 0) :
    u = 0 := by
  funext x
  change u x = 0
  by_contra hne
  obtain ⟨v, hv, hvx⟩ := realize P x (u x)
  have hp : 0 < h x (u x) (v x) := by rw [hvx]; exact (hh.isGram x).pos hne
  have hs : {y | P.SmoothSectionAt ⊤ v y ∧ 0 < h y (u y) (v y)} ∈ 𝓝 x :=
    (hv.eventually (hP x)).and
      ((sa_gram hh (hu x) (hv.of_le le_top)).continuousAt.eventually (lt_mem_nhds hp))
  obtain ⟨f, hf, hfs, hfx, hfr⟩ := HasSmoothBumps.bump (n := ⊤) hs
  have hw : P.SmoothSection ⊤ (f • v) := by
    intro y
    by_cases hy : y ∈ tsupport f
    · exact (hfs hy).1.smul (hf y)
    · apply Bundle.smoothSectionAt_zero.congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp [show f z = 0 from hz]
  have : 0 < l2Pairing g h u (f • v) := by
    apply l2Pairing_pos hg hP hh hu (hw.of_le le_top) (x := x)
    · intro y
      by_cases hy : y ∈ tsupport f
      · rw [Pi.smul_apply', map_smul, smul_eq_mul]
        exact mul_nonneg (hfr y).1 (hfs hy).2.le
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rwa [Pi.smul_apply', show f x = 1 from hfx.self_of_nhds, one_smul]
  exact this.ne' (htest _ hw)

end Dot

/-! ### Integration by parts -/

variable (A : Adjoint g P Q h k D σ D' σ')
  {u : X → V} {v : X → W} (hu : P.SmoothSection 1 u) (hv : Q.SmoothSection 1 v)
include A hu hv

public theorem l2Pairing_eq_of_flux (hb : ∀ x, ¬ Inside x → flux k σ u v x = 0) :
    l2Pairing g k (D u) v = l2Pairing g h u (D' v) := by
  apply sub_eq_zero.mp
  unfold l2Pairing
  rw [← integral_sub]
  · conv_lhs =>
      enter [2, x]
      rw [A.green (hu x) (hv x)]
    exact integral_divergence_eq_zero (A.hg.of_le le_top)
      (fun x => flux_regular A.op A.hP A.hQ A.hk (hu x) (hv x)) (.of_compactSpace _) hb
  · apply integrable_gram A.hg A.hQ A.hk _ (hv.of_le (by decide))
    exact fun x => A.op.regular A.hP (hu x)
  · apply integrable_gram A.hg A.hP A.hh (hu.of_le (by decide))
    exact fun x => A.op'.regular A.hQ (hv x)

public theorem l2Pairing_eq_of_zero (hb : ∀ x, ¬ Inside x → u x = 0 ∨ v x = 0) :
    l2Pairing g k (D u) v = l2Pairing g h u (D' v) := by
  apply l2Pairing_eq_of_flux A hu hv
  intro x hx
  apply flux_eq
  intro ξ
  rcases hb x hx with hz|hz
  · rw [hz, (lin₂ A.op _ _).map_zero]
    simp
  · simp [hz]

public theorem l2Pairing_eq [Boundaryless X] :
    l2Pairing g k (D u) v = l2Pairing g h u (D' v) :=
  l2Pairing_eq_of_flux A hu hv fun x hx => (hx (Boundaryless.inside x)).elim

end Yamabe.Elliptic.IntegrationByParts

end
end OAI

namespace OAI

/-!
# Formal adjoints and integration by parts for first-order operators
-/

public section

set_option autoImplicit false

namespace Yamabe.Elliptic

open Yamabe.Manifolds MeasureTheory Function
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X E V W : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {g : Riemannian X} {P : VectorBundle X V} {Q : VectorBundle X W}
  {h : X → Gram V} {k : X → Gram W}
  {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
  {D' : (X → W) → X → V} {σ' : X → (E →L[ℝ] ℝ) → W → V}

section Op

variable (hd : FirstOrder P Q D σ)
include hd

omit [FiniteDimensional ℝ W] in
theorem FirstOrder.eval_flux (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (k : X → Gram W)
    (u : X → V) (v : X → W) (x : X) (ξ : E →L[ℝ] ℝ) :
    ξ (flux k σ u v x) = k x (σ x ξ (u x)) (v x) :=
  IntegrationByParts.eval_flux hd hP hQ k u v x ξ

omit [FiniteDimensional ℝ W] in
theorem FirstOrder.flux_regular (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hk : Q.SmoothFiberMetric ⊤ k)
    {n : ℕ∞} {u : X → V} {v : X → W} {x : X} (hu : P.SmoothSectionAt n u x) (hv : Q.SmoothSectionAt n v x) :
    (tangentBundle X).SmoothSectionAt n (flux k σ u v) x :=
  IntegrationByParts.flux_regular hd hP hQ hk hu hv

omit [FiniteDimensional ℝ W] in
/-- Given metrics, one obtains a formal adjoint. -/
theorem FirstOrder.adjoint (hg : Riemannian.SmoothMetric ⊤ g) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hh : P.SmoothFiberMetric ⊤ h) (hk : Q.SmoothFiberMetric ⊤ k) :
    Adjoint g P Q h k D σ (adjOp g P h k D σ) (adjSym h k σ) :=
  IntegrationByParts.adjoint hd hg hP hQ hh hk

end Op

section Pair

variable (hadj : Adjoint g P Q h k D σ D' σ')
include hadj

omit [FiniteDimensional ℝ W] in
theorem Adjoint.symm : Adjoint g Q P k h D' σ' D σ :=
  IntegrationByParts.symm hadj

omit [FiniteDimensional ℝ W] in
theorem Adjoint.symbol (x : X) (ξ : E →L[ℝ] ℝ) (a : V) (b : W) :
    k x (σ x ξ a) b = -h x a (σ' x ξ b) :=
  IntegrationByParts.symbol hadj x ξ a b

omit [FiniteDimensional ℝ W] in
theorem Adjoint.sym_eq : σ' = adjSym h k σ :=
  IntegrationByParts.sym_eq hadj

omit [FiniteDimensional ℝ W] in
theorem Adjoint.op_eq {v : X → W} {x : X} (hv : Q.SmoothSectionAt 1 v x) :
    D' v x = adjOp g P h k D σ v x :=
  IntegrationByParts.op_eq hadj hv

theorem Adjoint.symbol_injective_iff (x : X) (ξ : E →L[ℝ] ℝ) :
    Injective (σ x ξ) ↔ Surjective (σ' x ξ) :=
  IntegrationByParts.symbol_injective_iff hadj x ξ

theorem Adjoint.symbol_bijective_iff (x : X) (ξ : E →L[ℝ] ℝ) :
    Bijective (σ x ξ) ↔ Bijective (σ' x ξ) :=
  IntegrationByParts.symbol_bijective_iff hadj x ξ

end Pair

variable [Unparameterized X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]

/-- Existence (including metrics) on compact manifolds. -/
theorem FirstOrder.exists_adjoint (hd : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) :
    ∃ g h k D' σ', Adjoint g P Q h k D σ D' σ' :=
  IntegrationByParts.exists_adjoint hd hP hQ

/-! ### L² pairing -/

variable [MeasurableSpace X] [BorelSpace X]

section Dot

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] [Unparameterized X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [BorelSpace X] in
theorem l2Pairing_comm (g : Riemannian X) (hh : P.SmoothFiberMetric ⊤ h) (u v : X → V) :
    l2Pairing g h u v = l2Pairing g h v u :=
  IntegrationByParts.l2Pairing_comm g hh u v

variable (hg : Riemannian.SmoothMetric ⊤ g) (hP : P.Regular ⊤) (hh : P.SmoothFiberMetric ⊤ h)
  {u v w : X → V}
include hg hP hh

omit [FiniteDimensional ℝ V] in
theorem integrable_gram (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v) :
    Integrable (fun x => h x (u x) (v x)) g.volumeMeasure :=
  IntegrationByParts.integrable_gram hg hP hh hu hv

omit [FiniteDimensional ℝ V] in
theorem l2Pairing_add_left (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v)
    (hw : P.SmoothSection 0 w) :
    l2Pairing g h (u+v) w = l2Pairing g h u w + l2Pairing g h v w :=
  IntegrationByParts.l2Pairing_add_left hg hP hh hu hv hw

omit [FiniteDimensional ℝ V] in
theorem l2Pairing_add_right (hu : P.SmoothSection 0 u) (hv : P.SmoothSection 0 v)
    (hw : P.SmoothSection 0 w) :
    l2Pairing g h u (v+w) = l2Pairing g h u v + l2Pairing g h u w :=
  IntegrationByParts.l2Pairing_add_right hg hP hh hu hv hw

omit [FiniteDimensional ℝ V] in
theorem l2Pairing_self_pos (hu : P.SmoothSection 0 u) (hne : u ≠ 0) :
    0 < l2Pairing g h u u :=
  IntegrationByParts.l2Pairing_self_pos hg hP hh hu hne

omit [FiniteDimensional ℝ V] in
/-- Nondegeneracy against smooth sections. -/
theorem eq_zero_of_l2Pairing_eq_zero (hu : P.SmoothSection 0 u)
    (htest : ∀ v, P.SmoothSection ⊤ v → l2Pairing g h u v = 0) :
    u = 0 :=
  IntegrationByParts.eq_zero_of_l2Pairing_eq_zero hg hP hh hu htest

end Dot

/-! ### Integration by parts -/

variable (hadj : Adjoint g P Q h k D σ D' σ')
  {u : X → V} {v : X → W} (hu : P.SmoothSection 1 u) (hv : Q.SmoothSection 1 v)
include hadj hu hv

theorem Adjoint.l2Pairing_eq_of_flux (hb : ∀ x, ¬ Inside x → flux k σ u v x = 0) :
    l2Pairing g k (D u) v = l2Pairing g h u (D' v) :=
  IntegrationByParts.l2Pairing_eq_of_flux hadj hu hv hb

theorem Adjoint.l2Pairing_eq_of_zero (hb : ∀ x, ¬ Inside x → u x = 0 ∨ v x = 0) :
    l2Pairing g k (D u) v = l2Pairing g h u (D' v) :=
  IntegrationByParts.l2Pairing_eq_of_zero hadj hu hv hb

/-- Integration by parts on a closed manifold. -/
theorem Adjoint.l2Pairing_eq [Boundaryless X] :
    l2Pairing g k (D u) v = l2Pairing g h u (D' v) :=
  IntegrationByParts.l2Pairing_eq hadj hu hv

end Yamabe.Elliptic

end

end OAI
