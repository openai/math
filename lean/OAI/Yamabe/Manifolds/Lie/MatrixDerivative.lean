module

public import OAI.Yamabe.Manifolds.Lie.GeneralLinear
public import OAI.Yamabe.Manifolds.Lie.Model
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Differentiate.Attributes

namespace OAI

/-! Logarithmic derivative in GL or Banach algebra units. -/

noncomputable section

namespace Yamabe.Manifolds.Lie

open scoped LieCharts Yamabe.NormedInstances
open Set

private theorem coeff {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a v : A) :
    fderiv ℝ (fun x => a * NormedSpace.exp x) 0 v = a * v := by
  have d := (ContinuousLinearMap.mul ℝ A a).hasFDerivAt.comp (0 : A)
    hasFDerivAt_exp_zero
  exact congrArg (fun l : A →L[ℝ] A => l v) d.fderiv

private theorem chain {X T : Type*} [TopologicalSpace X] [Space X] [Model X T]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [RegularModel X 1] {s : Set X} {x : X}
    {G A : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : X → G} (c : G → A) (hc : Smooth 1 c) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : T) :
    diffWithin (fun y => c (f y)) s x v = diff c (f x) (logDerivativeWithin f s x v) := by
  exact DFunLike.congr_fun (diffWithin_comp_smoothAt hx hs (hc _) hf) v

public section

variable {X T : Type*} [TopologicalSpace X] [Space X] [Model X T]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [RegularModel X 1] {s : Set X} {x : X}

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {f : X → Aˣ}

theorem diff_units_coe (g : Aˣ) (v : A) :
    diff (fun h : Aˣ => (h : A)) g v = g * v := by
  rw [diff_eq]
  exact coeff (g : A) v

@[dy]
theorem diffWithin_units (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x)
    (v : T) :
    diffWithin (fun y => (f y : A)) s x v = (f x : A) * logDerivativeWithin f s x v :=
  (chain _ (smooth_units_iff.mp smooth_id) hx hs hf v).trans (diff_units_coe _ _)

theorem logDerivativeWithin_units (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : T) :
    logDerivativeWithin f s x v = ((f x)⁻¹ : Aˣ) * diffWithin (fun y => (f y : A)) s x v := by
  rw [diffWithin_units hx hs hf, ← mul_assoc, Units.inv_mul, one_mul]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E ≃L[ℝ] E}

theorem diff_gl_coe (g : E ≃L[ℝ] E) (v : E →L[ℝ] E) :
    diff (fun h : E ≃L[ℝ] E => (h : E →L[ℝ] E)) g v = g.toContinuousLinearMap ∘L v := by
  rw [diff_eq]
  exact coeff g.toContinuousLinearMap v

@[dy]
theorem diffWithin_gl (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hf : SmoothWithin 1 f s x) (v : T) :
    diffWithin (fun y => (f y : E →L[ℝ] E)) s x v =
      (f x).toContinuousLinearMap ∘L logDerivativeWithin f s x v :=
  (chain _ smooth_id.cle_coe hx hs hf v).trans (diff_gl_coe _ _)

theorem logDerivativeWithin_gl (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f s x) (v : T) :
    logDerivativeWithin f s x v = (f x).symm.toContinuousLinearMap ∘L
      diffWithin (fun y => (f y : E →L[ℝ] E)) s x v := by
  rw [diffWithin_gl hx hs hf]
  ext
  exact ((f x).symm_apply_apply _).symm

end
end Yamabe.Manifolds.Lie

end

end OAI
