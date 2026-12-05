module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Linearity of Laplacian and divergence
-/

public section
noncomputable section
open Filter Set Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X E V : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : VectorBundle X V} {g : Riemannian X} {A : VectorConnection X V} {s : Set X} {x : X}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.laplacianWithin_eq_trace {v : X → V} :
    P.laplacianWithin g A v s x = Gram.trace (g x) (P.hessianWithin g A v s x) := rfl

section
variable {u v : X → E →L[ℝ] V}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.derivativeOneFormWithin_zero : P.derivativeOneFormWithin g A 0 s x = 0 := by
  rw [Bundle.derivativeOneFormWithin, Bundle.covariantDerivativeWithin_zero, Pi.zero_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [RegularModel X ⊤] in
@[aos A] theorem Bundle.derivativeOneFormWithin_const_smul [RegularModel X ⊤] (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (c : ℝ) :
    P.derivativeOneFormWithin g A (c • v) s x = c • P.derivativeOneFormWithin g A v s x :=
  Bundle.covariantDerivativeWithin_const_smul hx hs c

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.derivativeOneFormWithin_neg (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    P.derivativeOneFormWithin g A (-v) s x = -P.derivativeOneFormWithin g A v s x := by
  rw [← neg_one_smul ℝ v, Bundle.derivativeOneFormWithin_const_smul hs hx, neg_one_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.derivativeOneFormWithin_add (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hu : ((tangentBundle X).hom P).SmoothSectionWithin 1 u s x) (hv : ((tangentBundle X).hom P).SmoothSectionWithin 1 v s x) :
    P.derivativeOneFormWithin g A (u + v) s x = P.derivativeOneFormWithin g A u s x + P.derivativeOneFormWithin g A v s x :=
  Bundle.covariantDerivativeWithin_add hx hs hu hv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.derivativeOneFormWithin_sub (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hu : ((tangentBundle X).hom P).SmoothSectionWithin 1 u s x) (hv : ((tangentBundle X).hom P).SmoothSectionWithin 1 v s x) :
    P.derivativeOneFormWithin g A (u - v) s x = P.derivativeOneFormWithin g A u s x - P.derivativeOneFormWithin g A v s x :=
  Bundle.covariantDerivativeWithin_sub hx hs hu hv

end

section
variable {u v : X → E →L[ℝ] V}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_zero : P.covariantDivergenceWithin g A 0 s x = 0 := by
  simp only [Bundle.covariantDivergenceWithin, Bundle.derivativeOneFormWithin_zero, map_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_const_smul (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (c : ℝ) :
    P.covariantDivergenceWithin g A (c • v) s x = c • P.covariantDivergenceWithin g A v s x := by
  simp only [Bundle.covariantDivergenceWithin, Bundle.derivativeOneFormWithin_const_smul hs hx, map_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_neg (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    P.covariantDivergenceWithin g A (-v) s x = -P.covariantDivergenceWithin g A v s x := by
  simp only [Bundle.covariantDivergenceWithin, Bundle.derivativeOneFormWithin_neg hs hx, map_neg]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_add (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hu : ((tangentBundle X).hom P).SmoothSectionWithin 1 u s x) (hv : ((tangentBundle X).hom P).SmoothSectionWithin 1 v s x) :
    P.covariantDivergenceWithin g A (u + v) s x = P.covariantDivergenceWithin g A u s x + P.covariantDivergenceWithin g A v s x := by
  simp only [Bundle.covariantDivergenceWithin, Bundle.derivativeOneFormWithin_add hs hx hu hv, map_add]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_sub (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hu : ((tangentBundle X).hom P).SmoothSectionWithin 1 u s x) (hv : ((tangentBundle X).hom P).SmoothSectionWithin 1 v s x) :
    P.covariantDivergenceWithin g A (u - v) s x = P.covariantDivergenceWithin g A u s x - P.covariantDivergenceWithin g A v s x := by
  simp only [Bundle.covariantDivergenceWithin, Bundle.derivativeOneFormWithin_sub hs hx hu hv, map_sub]

end

section
variable {u v : X → E}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
@[aos A] theorem divergenceWithin_zero : divergenceWithin g 0 s x = 0 := by
  rw [divergenceWithin, Bundle.covariantDerivativeWithin_zero, Pi.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
@[aos A] theorem divergenceWithin_const_smul [RegularModel X ⊤] (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (c : ℝ) :
    divergenceWithin g (c • v) s x = c • divergenceWithin g v s x := by
  unfold divergenceWithin
  rw [Bundle.covariantDerivativeWithin_const_smul hx hs, ContinuousLinearMap.toLinearMap_smul, map_smul]

omit [FiniteDimensional ℝ E] in
@[aos A] theorem divergenceWithin_neg (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    divergenceWithin g (-v) s x = -divergenceWithin g v s x := by
  rw [← neg_one_smul ℝ v, divergenceWithin_const_smul hs hx, neg_one_smul]

omit [FiniteDimensional ℝ E] in
@[aos A] theorem divergenceWithin_add (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hu : (tangentBundle X).SmoothSectionWithin 1 u s x) (hv : (tangentBundle X).SmoothSectionWithin 1 v s x) :
    divergenceWithin g (u + v) s x = divergenceWithin g u s x + divergenceWithin g v s x := by
  unfold divergenceWithin
  rw [Bundle.covariantDerivativeWithin_add hx hs hu hv, ContinuousLinearMap.toLinearMap_add, map_add]

omit [FiniteDimensional ℝ E] in
@[aos A] theorem divergenceWithin_sub (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hu : (tangentBundle X).SmoothSectionWithin 1 u s x) (hv : (tangentBundle X).SmoothSectionWithin 1 v s x) :
    divergenceWithin g (u - v) s x = divergenceWithin g u s x - divergenceWithin g v s x := by
  unfold divergenceWithin
  rw [Bundle.covariantDerivativeWithin_sub hx hs hu hv, ContinuousLinearMap.toLinearMap_sub, map_sub]

end

section
variable {u v : X → V}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.hessianWithin_zero : P.hessianWithin g A 0 s x = 0 := by
  rw [Bundle.hessianWithin, Bundle.covariantDerivativeWithin_zero, Bundle.derivativeOneFormWithin_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.hessianWithin_const_smul (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (c : ℝ) :
    P.hessianWithin g A (c • v) s x = c • P.hessianWithin g A v s x := by
  unfold Bundle.hessianWithin
  rw [← Bundle.derivativeOneFormWithin_const_smul hs hx]
  exact Bundle.covariantDerivativeWithin_congr hx rfl
    (eventually_nhdsWithin_of_forall (fun _ hy => Bundle.covariantDerivativeWithin_const_smul hy hs c))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.hessianWithin_neg (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    P.hessianWithin g A (-v) s x = -P.hessianWithin g A v s x := by
  rw [← neg_one_smul ℝ v, Bundle.hessianWithin_const_smul hs hx, neg_one_smul]

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.hessianWithin_add (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hu : P.SmoothSectionWithin 2 u s x) (hv : P.SmoothSectionWithin 2 v s x) :
    P.hessianWithin g A (u + v) s x = P.hessianWithin g A u s x + P.hessianWithin g A v s x := by
  have he : P.covariantDerivativeWithin A (u + v) s =ᶠ[𝓝[s] x] P.covariantDerivativeWithin A u s + P.covariantDerivativeWithin A v s := by
    filter_upwards [eventually_mem_nhdsWithin, hu.eventually hP, hv.eventually hP] with y hy hu' hv'
    exact Bundle.covariantDerivativeWithin_add hy hs (hu'.of_le (by decide)) (hv'.of_le (by decide))
  unfold Bundle.hessianWithin
  rw [← Bundle.derivativeOneFormWithin_add hs hx (hA.covariantDerivativeWithin hx hs hP hu) (hA.covariantDerivativeWithin hx hs hP hv)]
  exact Bundle.covariantDerivativeWithin_congr hx rfl he

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.hessianWithin_sub (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hu : P.SmoothSectionWithin 2 u s x) (hv : P.SmoothSectionWithin 2 v s x) :
    P.hessianWithin g A (u - v) s x = P.hessianWithin g A u s x - P.hessianWithin g A v s x := by
  rw [sub_eq_add_neg, Bundle.hessianWithin_add hs hx hP hA hu (v := -v) hv.neg,
    Bundle.hessianWithin_neg hs hx, sub_eq_add_neg]

end

section
variable {u v : X → V}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.laplacianWithin_zero : P.laplacianWithin g A 0 s x = 0 := by
  simp only [Bundle.laplacianWithin_eq_trace, Bundle.hessianWithin_zero, map_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.laplacianWithin_const_smul (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (c : ℝ) :
    P.laplacianWithin g A (c • v) s x = c • P.laplacianWithin g A v s x := by
  simp only [Bundle.laplacianWithin_eq_trace, Bundle.hessianWithin_const_smul hs hx, map_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.laplacianWithin_neg (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    P.laplacianWithin g A (-v) s x = -P.laplacianWithin g A v s x := by
  simp only [Bundle.laplacianWithin_eq_trace, Bundle.hessianWithin_neg hs hx, map_neg]

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.laplacianWithin_add (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hu : P.SmoothSectionWithin 2 u s x) (hv : P.SmoothSectionWithin 2 v s x) :
    P.laplacianWithin g A (u + v) s x = P.laplacianWithin g A u s x + P.laplacianWithin g A v s x := by
  simp only [Bundle.laplacianWithin_eq_trace, Bundle.hessianWithin_add hs hx hP hA hu hv, map_add]

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.laplacianWithin_sub (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hu : P.SmoothSectionWithin 2 u s x) (hv : P.SmoothSectionWithin 2 v s x) :
    P.laplacianWithin g A (u - v) s x = P.laplacianWithin g A u s x - P.laplacianWithin g A v s x := by
  simp only [Bundle.laplacianWithin_eq_trace, Bundle.hessianWithin_sub hs hx hP hA hu hv, map_sub]

end

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.laplacianWithin_sum {ι : Type*} {t : Finset ι} {v : ι → X → V}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hv : ∀ i ∈ t, P.SmoothSectionWithin 2 (v i) s x) :
    P.laplacianWithin g A (∑ i ∈ t, v i) s x = ∑ i ∈ t, P.laplacianWithin g A (v i) s x := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Bundle.laplacianWithin_zero]
  | @insert a t hat ih =>
    have hsub i (hi : i ∈ t) := hv i (Finset.mem_insert_of_mem hi)
    have ht : P.SmoothSectionWithin 2 (∑ i ∈ t, v i) s x := by
      rw [show (∑ i ∈ t, v i) = (fun x => ∑ i ∈ t, v i x) from
        funext (fun x => Finset.sum_apply ..)]
      exact Bundle.smoothSectionWithin_sum hsub
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      Bundle.laplacianWithin_add hs hx hP hA (hv a (Finset.mem_insert_self ..)) ht, ih hsub]

/-! ## Scalar -/

variable {f k : X → ℝ}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
@[aos A] theorem laplacianWithin_eq_covariantDivergenceWithin : laplacianWithin g f s = covariantDivergenceWithin g (diffWithin f s) s := by
  have h : (1 : VectorBundle X ℝ).covariantDerivativeWithin 0 f s = diffWithin f s :=
    funext fun _ => Bundle.one_covariantDerivativeWithin_zero_conn
  rw [laplacianWithin, Bundle.laplacianWithin, h]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
@[aos A] theorem hessianWithin_eq_derivativeOneFormWithin :
    hessianWithin g f s = Bundle.derivativeOneFormWithin 1 g 0 (diffWithin f s) s := by
  have h : (1 : VectorBundle X ℝ).covariantDerivativeWithin 0 f s = diffWithin f s :=
    funext fun _ => Bundle.one_covariantDerivativeWithin_zero_conn
  rw [hessianWithin, Bundle.hessianWithin, h]

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
@[aos A] theorem laplacianWithin_eq_trace :
    laplacianWithin g f s x = Gram.trace (g x) (hessianWithin g f s x) := rfl

omit [FiniteDimensional ℝ E] in
@[aos A] theorem laplacianWithin_const_smul (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (c : ℝ) :
    laplacianWithin g (c • f) s x = c • laplacianWithin g f s x :=
  Bundle.laplacianWithin_const_smul hs hx c

omit [FiniteDimensional ℝ E] in
@[aos A] theorem laplacianWithin_neg (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) :
    laplacianWithin g (-f) s x = -laplacianWithin g f s x :=
  Bundle.laplacianWithin_neg hs hx

omit [FiniteDimensional ℝ E] in
@[aos A] theorem laplacianWithin_sub
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hf : SmoothWithin 2 f s x) (hk : SmoothWithin 2 k s x) :
    laplacianWithin g (f - k) s x = laplacianWithin g f s x - laplacianWithin g k s x :=
  Bundle.laplacianWithin_sub hs hx Bundle.regularWithin_one (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
    (Bundle.smoothSectionWithin_one.mpr hf) (Bundle.smoothSectionWithin_one.mpr hk)

omit [FiniteDimensional ℝ E] in
@[aos A] theorem laplacianWithin_add
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hf : SmoothWithin 2 f s x) (hk : SmoothWithin 2 k s x) :
    laplacianWithin g (f + k) s x = laplacianWithin g f s x + laplacianWithin g k s x :=
  Bundle.laplacianWithin_add hs hx Bundle.regularWithin_one (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
    (Bundle.smoothSectionWithin_one.mpr hf) (Bundle.smoothSectionWithin_one.mpr hk)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
@[aos A] theorem laplacianWithin_const (c : ℝ) :
    laplacianWithin g (fun _ => c) s x = 0 := by
  have h : (1 : VectorBundle X ℝ).covariantDerivativeWithin 0 (fun _ => c) s = 0 := by
    funext y
    rw [Bundle.one_covariantDerivativeWithin_zero_conn, diffWithin_const, Pi.zero_apply]
  rw [laplacianWithin, Bundle.laplacianWithin, h, Bundle.covariantDivergenceWithin_zero]

end Yamabe.Manifolds

end

end

end OAI
