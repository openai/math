module

public import OAI.Yamabe.Sobolev.Order
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.Bundle.MixedSections
public import OAI.Yamabe.Manifolds.BundleTangent
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Sobolev.SobolevEmbedding
import OAI.Yamabe.Sobolev.MixedTrace

namespace OAI

/-!
# Spatial differentiation

Spatial derivative of a mixed Sobolev field: lose one spatial order,
parameter order unchanged (including infinite).

Proof: represent each germ by modes in torus coordinates adapted to a fixed
chart at the base point. Then derivative in the tangent frame matches the
continuous linear operation of taking the gradient in the torus coordinates,
an operator independent of the germ.
-/

open Filter Topology Set Yamabe.Manifolds
open scoped ENat

set_option maxSynthPendingDepth 8
noncomputable section
namespace Yamabe.Sobolev

sobModels X E
variable
  {P : Type*} [TopologicalSpace P] [Space P]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ∞} {m : ℕ}
  {f : P → X → F} {s : Set P} {p : P} {x y : X}

namespace Dx
variable {ι : Type} [Fintype ι]
variable (L : E ≃L[ℝ] (ι → ℝ))

def vec (x : X) : X → ι → ℝ := L ∘ coord x

def chartT (x : X) : X → UnitAddTorus ι := torusQuotient ∘ vec L x

section

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X]

lemma sa_vec (hy : y ∈ chartSource x) : SmoothAt n (vec L x) y :=
  (Smooth.of_contDiff L.contDiff).comp_smoothAt (smoothAt_coord hy)

lemma sa_chartT (hy : y ∈ chartSource x) : SmoothAt ⊤ (chartT L x) y :=
  smooth_torusQuotient.comp_smoothAt (sa_vec L hy)

lemma dvec (hy : y ∈ chartSource x) :
    diff (vec L x) y = L.toContinuousLinearMap.comp (diff (coord x) y) := by
  unfold vec
  rw [diff_comp (Smooth.of_contDiff L.contDiff).smoothAt (smoothAt_coord hy), diff_selfModel,
    L.hasFDerivAt.fderiv]

lemma bij_chartT (hy : y ∈ chartSource x) : Function.Bijective (diff (chartT L x) y) := by
  let cy := chartT L x y
  have hg : SmoothAt 1 (coord cy ∘ torusQuotient) (vec L x y) :=
    (smoothAt_coord_torus (x := cy) (y := cy) (by simp)).comp smooth_torusQuotient.smoothAt
  have hd : diff (coord cy ∘ torusQuotient) (vec L x y) = _ :=
    diff_torusQuotient (vec L x y)
  change Function.Bijective (diff ((coord cy ∘ torusQuotient) ∘ vec L x) y)
  rw [diff_comp hg (sa_vec L hy), hd, ContinuousLinearMap.id_comp, dvec L hy]
  exact L.bijective.comp (coordDiff x hy).bijective

lemma dvec_fr (hy : y ∈ chartSource x) :
    (diff (vec L x) y).comp ((tangentBundle X).frame x y).toContinuousLinearMap =
      L.toContinuousLinearMap := by
  classical
  have h : (diff (coord x) y).IsInvertible := ⟨coordDiff x hy, rfl⟩
  have fr : (tangentBundle X).frame x y = h.choose.symm := dite_eq_left h
  rw [dvec L hy, ← h.choose_spec, fr]
  ext
  simp

end

lemma succ_le (m : ℕ) : (m : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by simp

/-- Continuous operation of taking framed derivatives in torus coordinates. -/
def grad : Modes ι F ((m + 1 : ℕ) : ℝ) →L[ℝ] Modes ι (E →L[ℝ] F) m :=
  (Modes.map ((ContinuousLinearMap.compL ℝ E _ F).flip L.toContinuousLinearMap)).comp
    (Modes.spatial (succ_le m))

omit [DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] in
lemma eval_grad (hm : (Fintype.card ι : ℝ) / 2 < m) (hy : y ∈ chartSource x)
    (v : Modes ι F ((m + 1 : ℕ) : ℝ)) :
    (grad L v).eval (chartT L x y) =
    (diff (v.eval ∘ chartT L x) y).comp ((tangentBundle X).frame x y).toContinuousLinearMap := by
  have hg : Smooth 1 (v.eval ∘ torusQuotient) :=
    Smooth.of_contDiff (by simpa using v.contDiff_eval (k := 1) (by simpa using hm))
  change _ = (diff ((v.eval ∘ torusQuotient) ∘ vec L x) y).comp _
  rw [diff_comp hg.smoothAt (sa_vec L hy), diff_selfModel, v.hasFDerivAt_eval (succ_le m) hm _ |>.fderiv,
    ContinuousLinearMap.comp_assoc, dvec_fr L hy, grad, ContinuousLinearMap.comp_apply,
    Modes.eval_map hm]
  rfl

include L in
omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
lemma core [HighOrder m] {k : ℕ} (hm : (Fintype.card ι : ℝ) / 2 < m)
    (hp : p ∈ s) (hy : y ∈ chartSource x) (hf : MixedGerm k (m + 1) f s p y) :
    MixedGerm k m (fun p z => (diff (f p) z).comp ((tangentBundle X).frame x z).toContinuousLinearMap) s p y := by
  obtain ⟨g, hg, he⟩ := hf.lift hp (sa_chartT L hy) (bij_chartT L hy)
  have hd : Space.Fits k (grad L ∘ g) s p :=
    (Smooth.of_contDiff (grad L).contDiff).smoothAt.fits.comp hg (Eventually.of_forall fun _ => trivial) hp
  apply MixedGerm.of_lift hp (sa_chartT L hy) (bij_chartT L hy).2 hd
  have hec : ∀ᶠ w in 𝓝[s ×ˢ univ] (p, y), w.2 ∈ chartSource x :=
    continuous_snd.continuousAt.continuousWithinAt.eventually ((isOpen_chartSource x).mem_nhds hy)
  filter_upwards [eventually_eventually_nhdsWithin.mpr he, hec, self_mem_nhdsWithin]
    with ⟨q, z⟩ h hz hq
  have ht : Tendsto (Prod.mk q) (𝓝 z) (𝓝[s ×ˢ univ] (q, z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨hq.1, trivial⟩⟩
  have heq : (g q).eval ∘ chartT L x =ᶠ[𝓝 z] f q := ht.eventually h
  rw [Function.comp_apply, eval_grad L hm hz, diff_congr heq]

end Dx

public section

variable [HighOrder m]

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
/-- Spatial derivative, precomposed with the local frame. -/
@[jet] theorem MixedRegularityWithin.dx_fr (hf : MixedRegularityWithin n (m + 1) f s p x) :
    MixedRegularityWithin n m (fun p y => (diff (f p) y).comp ((tangentBundle X).frame x y).toContinuousLinearMap) s p x := by
  refine ⟨?_⟩
  have he : ∀ᶠ z in 𝓝[insert p s ×ˢ univ] (p, x), z.2 ∈ chartSource x :=
    continuous_snd.continuousAt.continuousWithinAt.eventually (chartSource_mem x)
  filter_upwards [hf.test, he, self_mem_nhdsWithin] with z h hz hz' k hk
  exact Dx.core (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
    (by
      rw [Fintype.card_fin, div_lt_iff₀ (by norm_num)]
      norm_cast
      have := dimension_le_four E
      have := high_order m
      omega)
    hz'.1 hz (h k hk)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] in
/-- Spatial derivative is mixed as a section of the cotangent-type bundle. -/
@[jet] theorem MixedRegularityWithin.dx (hf : MixedRegularityWithin n (m + 1) f s p x) :
    ((tangentBundle X).hom (1 : VectorBundle X F)).MixedSectionWithin n m (fun p y => diff (f p) y) s p x :=
  hf.dx_fr

end

end Yamabe.Sobolev

end

end OAI
