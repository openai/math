module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Gram.Trace
import OAI.Yamabe.Manifolds.LaplacianLocality
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
import OAI.Yamabe.Manifolds.SmoothVariants

namespace OAI

/-!
# Product rules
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

variable {α : X → E →L[ℝ] V} {Y : X → E} {f : X → ℝ}

/-! ## Differentiating along a vector field -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.derivativeOneFormWithin_apply_field (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 1 s x)
    (hα : ((tangentBundle X).hom P).SmoothSectionWithin 1 α s x) (hY : (tangentBundle X).SmoothSectionWithin 1 Y s x) (u : E) :
    P.derivativeOneFormWithin g A α s x u (Y x) = P.covariantDerivativeWithin A (fun y => α y (Y y)) s x u -
      α x ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) Y s x u) :=
  eq_sub_of_add_eq <|
    (Bundle.covariantDerivativeWithin_apply hx hs (tangentBundle_frame_self x) hP.self hα hY (g.leviCivitaWithin s) A u).symm

omit [FiniteDimensional ℝ E] in
@[aos A] theorem Bundle.hessianWithin_apply_field (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) {v : X → V}
    (hv : P.SmoothSectionWithin 2 v s x) (hY : (tangentBundle X).SmoothSectionWithin 1 Y s x) (u : E) :
    P.hessianWithin g A v s x u (Y x) =
      P.covariantDerivativeWithin A (fun y => P.covariantDerivativeWithin A v s y (Y y)) s x u -
        P.covariantDerivativeWithin A v s x ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) Y s x u) :=
  Bundle.derivativeOneFormWithin_apply_field hs hx (hP.of_le (by decide)) (hA.covariantDerivativeWithin hx hs hP hv) hY u

@[aos A] theorem Bundle.laplacianWithin_expansion
    {ι : Type*} [Fintype ι] {e : X → ι → E}
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) {v : X → V}
    (hv : P.SmoothSectionWithin 2 v s x)
    (he : ∀ i, (tangentBundle X).SmoothSectionWithin 1 (fun y => e y i) s x)
    (hb : IsGramFrame (g x) (e x)) :
    P.laplacianWithin g A v s x =
      (∑ i, P.covariantDerivativeWithin A (fun y => P.covariantDerivativeWithin A v s y (e y i)) s x (e x i)) -
      ∑ i, P.covariantDerivativeWithin A v s x ((tangentBundle X).covariantDerivativeWithin (g.leviCivitaWithin s) (fun y => e y i) s x (e x i)) := by
  rw [Bundle.laplacianWithin_eq_trace, hb.trace, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    Bundle.hessianWithin_apply_field hs hx hP hA hv (he i) _

/-! ## Postcomposition -/

section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : VectorBundle X W} {B : VectorConnection X W} {L : X → V →L[ℝ] W}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem trace_post_add (g : Gram E) (L : V →L[ℝ] W)
    {S : E →L[ℝ] E →L[ℝ] W} {D : E →L[ℝ] E →L[ℝ] V}
    {T : E →L[ℝ] E →L[ℝ] W}
    (he : ∀ u v, S u v = L (D u v) + T u v) :
    g.trace S = L (g.trace D) + g.trace T := by
  simp only [Gram.trace_basis g (Module.finBasis ℝ E), he, map_sum, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
@[aos A] theorem Bundle.covariantDivergenceWithin_comp (A : VectorConnection X V)
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hL : (P.hom Q).SmoothSectionWithin 1 L s x)
    (hα : ((tangentBundle X).hom P).SmoothSectionWithin 1 α s x) :
    Q.covariantDivergenceWithin g B (fun x => L x ∘L α x) s x =
      L x (P.covariantDivergenceWithin g A α s x) +
        (g x).trace (((ContinuousLinearMap.compL ℝ E V W).flip (α x)) ∘L
          (P.hom Q).covariantDerivativeWithin (A.hom B) L s x) := by
  unfold Bundle.covariantDivergenceWithin Bundle.derivativeOneFormWithin
  refine trace_post_add (g x) (L x) ?_
  intro u v
  rw [Bundle.covariantDerivativeWithin_comp hx hs (tangentBundle_frame_self x) hP.self hQ.self hL hα (g.leviCivitaWithin s) A B u]
  exact add_comm _ _

end

/-! ## Scalar multiplication -/

@[aos A] theorem divergenceWithin_smul
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hf : SmoothWithin 1 f s x) (hY : (tangentBundle X).SmoothSectionWithin 1 Y s x) :
    divergenceWithin g (f • Y) s x = f x * divergenceWithin g Y s x + diffWithin f s x (Y x) := by
  change divergenceWithin g (fun y => f y • Y y) s x = _
  unfold divergenceWithin
  rw [Bundle.covariantDerivativeWithin_smul hx hs (tangentBundle_frame_self x) hf hY,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  exact congrArg (_ + ·) (LinearMap.trace_smulRight (diffWithin f s x).toLinearMap (Y x))

omit [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_smul
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x) (hg : IsGram (g x))
    (hf : SmoothWithin 1 f s x) (hα : ((tangentBundle X).hom P).SmoothSectionWithin 1 α s x) :
    P.covariantDivergenceWithin g A (f • α) s x =
      f x • P.covariantDivergenceWithin g A α s x + α x (gradientWithin g f s x) := by
  change P.covariantDivergenceWithin g A (fun y => f y • α y) s x = _
  unfold Bundle.covariantDivergenceWithin Bundle.derivativeOneFormWithin
  rw [Bundle.covariantDerivativeWithin_smul hx hs ((regular_tangentBundle X x).regularWithin.hom hP).self hf hα, map_add, map_smul]
  refine congrArg (HAdd.hAdd _) ?_
  refine hg.trace_smul _ (diffWithin f s x) (α x) ?_
  intro a
  rfl

omit [FiniteDimensional ℝ V] in
private theorem smoothSectionWithin_line {n : ℕ∞} {v : X → V} (hv : P.SmoothSectionWithin n v s x) :
    ((1 : VectorBundle X ℝ).hom P).SmoothSectionWithin n
      (fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (v y)) s x :=
  Bundle.smoothSectionWithin_of_coord
    (hv.smoothWithin.clm (ContinuousLinearMap.smulRightL ℝ ℝ V (ContinuousLinearMap.id ℝ ℝ)))
    (fun y => ContinuousLinearMap.ext fun r => (P.frame x y).symm.map_smul r (v y))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem covariantDerivativeWithin_line
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x)
    {v : X → V} (hv : P.SmoothSectionWithin 1 v s x) (u : E) (r : ℝ) :
    ((1 : VectorBundle X ℝ).hom P).covariantDerivativeWithin (VectorConnection.hom 0 A)
      (fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight (v y)) s x u r =
      r • P.covariantDerivativeWithin A v s x u := by
  have hone : (1 : VectorBundle X ℝ).SmoothSectionWithin 1 (fun _ => 1) s x := Bundle.smoothSectionWithin_one.mpr smoothWithin_const
  have h := Bundle.covariantDerivativeWithin_apply hx hs rfl hP.self (smoothSectionWithin_line hv) hone 0 A u
  rw [Bundle.one_covariantDerivativeWithin_zero_conn, diffWithin_const,
    zero_apply, map_zero, add_zero] at h
  change P.covariantDerivativeWithin A (fun y => (1 : ℝ) • v y) s x u = _ at h
  simp only [one_smul] at h
  rw [h, ← map_smul, smul_eq_mul, mul_one]

omit [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDivergenceWithin_smulRight
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x) (hg : IsGram (g x))
    {β : X → E →L[ℝ] ℝ} {v : X → V}
    (hβ : (tangentBundle X).dual.SmoothSectionWithin 1 β s x) (hv : P.SmoothSectionWithin 1 v s x) :
    P.covariantDivergenceWithin g A (fun x => (β x).smulRight (v x)) s x =
      covariantDivergenceWithin g β s x • v x + P.covariantDerivativeWithin A v s x ((g x).inverse (β x)) := by
  change P.covariantDivergenceWithin g A (fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (v x) ∘L β x) s x = _
  rw [Bundle.covariantDivergenceWithin_comp 0 hs hx Bundle.regularWithin_one hP (smoothSectionWithin_line hv) hβ]
  refine congrArg (_ + ·) (hg.trace_smul _ (β x) (P.covariantDerivativeWithin A v s x) ?_)
  intro a
  exact covariantDerivativeWithin_line hs hx hP hv a (β x a)

@[aos A] theorem Bundle.laplacianWithin_smul
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 2 s x) (hg : IsGram (g x))
    (hA : P.SmoothConnectionWithin 1 A s x) (hf : SmoothWithin 2 f s x) {v : X → V} (hv : P.SmoothSectionWithin 2 v s x) :
    P.laplacianWithin g A (f • v) s x =
      f x • P.laplacianWithin g A v s x + laplacianWithin g f s x • v x +
      (2 : ℝ) • P.covariantDerivativeWithin A v s x (gradientWithin g f s x) := by
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  have hP1 := hP.of_le h12
  have hv1 := hv.of_le h12
  have hf1 := hf.of_le h12
  have hd := hA.covariantDerivativeWithin hx hs hP hv
  have hdf : (tangentBundle X).dual.SmoothSectionWithin 1 (diffWithin f s) s x := by
    have e : diffWithin f s = (1 : VectorBundle X ℝ).covariantDerivativeWithin 0 f s :=
      funext fun _ => Bundle.one_covariantDerivativeWithin_zero_conn.symm
    rw [e]
    exact Bundle.SmoothConnectionWithin.covariantDerivativeWithin (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero) hx hs Bundle.regularWithin_one hf
  have he : P.covariantDerivativeWithin A (f • v) s =ᶠ[𝓝[s] x]
      f • P.covariantDerivativeWithin A v s + (fun y => (diffWithin f s y).smulRight (v y)) := by
    filter_upwards [eventually_mem_nhdsWithin, hP1.eventually, hf1.eventually,
      hv1.eventually hP1] with y hy hPy hfy hvy
    exact Bundle.covariantDerivativeWithin_smul hy hs hPy.self hfy hvy
  have hu : ((tangentBundle X).hom P).SmoothSectionWithin 1 (f • P.covariantDerivativeWithin A v s) s x := hd.smul hf1
  have hw : ((tangentBundle X).hom P).SmoothSectionWithin 1 (fun y => (diffWithin f s y).smulRight (v y)) s x :=
    (smoothSectionWithin_line hv1).clm_comp hdf
  rw [laplacianWithin_eq_covariantDivergenceWithin]
  unfold Bundle.laplacianWithin
  rw [Bundle.covariantDivergenceWithin_congr hx .rfl rfl he, Bundle.covariantDivergenceWithin_add hs hx hu hw,
    Bundle.covariantDivergenceWithin_smul hs hx hP1 hg hf1 hd,
    Bundle.covariantDivergenceWithin_smulRight hs hx hP1 hg hdf hv1, two_smul]
  exact add_add_add_comm _ _ _ _

@[aos A] theorem laplacianWithin_mul
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hg : IsGram (g x))
    (hf : SmoothWithin 2 f s x) {k : X → ℝ} (hk : SmoothWithin 2 k s x) :
    laplacianWithin g (f * k) s x =
      f x * laplacianWithin g k s x + laplacianWithin g f s x * k x +
      2 * diffWithin k s x (gradientWithin g f s x) := by
  rw [← Bundle.one_covariantDerivativeWithin_zero_conn]
  exact Bundle.laplacianWithin_smul hs hx Bundle.regularWithin_one hg (Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero)
    hf (Bundle.smoothSectionWithin_one.mpr hk)

/-! ## Pairing -/

variable {h : X → Gram V} {v w : X → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.covariantDerivativeWithin_flat
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x)
    (hh : P.gram.SmoothSectionWithin 1 h s x)
    (hd : P.gram.covariantDerivativeWithin (VectorConnection.gram A) h s x = 0)
    (hv : P.SmoothSectionWithin 1 v s x)
    (u : E) :
    P.dual.covariantDerivativeWithin (A.hom 0) (fun x => h x (v x)) s x u = h x (P.covariantDerivativeWithin A v s x u) := by
  rw [Bundle.covariantDerivativeWithin_apply hx hs hP.self hP.dual.self hh hv A, hd]
  simp

omit [FiniteDimensional ℝ V] in
/-- Integration by parts (integrand form) for covariant gradient
and covariant divergence, paired in a compatible metric. -/
@[aos A] theorem Bundle.covariantDivergenceWithin_pair
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x)
    (hh : P.gram.SmoothSectionWithin 1 h s x)
    (hd : P.gram.covariantDerivativeWithin (VectorConnection.gram A) h s x = 0)
    (hv : P.SmoothSectionWithin 1 v s x)
    (hα : ((tangentBundle X).hom P).SmoothSectionWithin 1 α s x) :
    covariantDivergenceWithin g (fun x => h x (v x) ∘L α x) s x =
      h x (v x) (P.covariantDivergenceWithin g A α s x) +
        Gram.hom (g x) (h x) (P.covariantDerivativeWithin A v s x) (α x) := by
  unfold covariantDivergenceWithin
  rw [Bundle.covariantDivergenceWithin_comp A hs hx hP Bundle.regularWithin_one (hh.clm_apply hv) hα]
  refine congrArg (_ + ·) ?_
  rw [Gram.hom_apply]
  congr 1
  ext a b
  rw [ContinuousLinearMap.comp_apply, Bundle.covariantDerivativeWithin_flat hs hx hP hh hd hv]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[aos A] theorem Bundle.diffWithin_pair_self
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 1 s x)
    (hh : P.gram.SmoothSectionWithin 1 h s x) (hhx : IsGram (h x))
    (hd : P.gram.covariantDerivativeWithin (VectorConnection.gram A) h s x = 0)
    (hv : P.SmoothSectionWithin 1 v s x) :
    diffWithin (fun x => h x (v x) (v x)) s x =
      (2 : ℝ) • (h x (v x) ∘L P.covariantDerivativeWithin A v s x) := by
  ext u
  rw [← Bundle.one_covariantDerivativeWithin_zero_conn, Bundle.covariantDerivativeWithin_apply hx hs hP.self rfl (hh.clm_apply hv) hv A,
    Bundle.covariantDerivativeWithin_flat hs hx hP hh hd hv, hhx.symm _ (v x),
    smul_apply, ContinuousLinearMap.comp_apply, two_smul]

theorem Bundle.laplacianWithin_pair_self
    (hs : UniqueDiffOnLeaves s) (hx : x ∈ s) (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x)
    (hh : P.SmoothFiberMetricWithin 1 h s x)
    (hd : P.gram.covariantDerivativeWithin (VectorConnection.gram A) h s =ᶠ[𝓝[s] x] 0)
    (hv : P.SmoothSectionWithin 2 v s x) :
    laplacianWithin g (fun x => h x (v x) (v x)) s x =
      2 * (h x (v x) (P.laplacianWithin g A v s x) +
        Gram.hom (g x) (h x) (P.covariantDerivativeWithin A v s x) (P.covariantDerivativeWithin A v s x)) := by
  have hP1 := hP.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  have hv1 := hv.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  have he : diffWithin (fun x => h x (v x) (v x)) s =ᶠ[𝓝[s] x]
      (2 : ℝ) • (fun y => h y (v y) ∘L P.covariantDerivativeWithin A v s y) := by
    filter_upwards [eventually_mem_nhdsWithin, hP1.eventually,
      hh.1.eventually (hP1.hom hP1.dual),
      hh.2.filter_mono (nhdsWithin_mono x (subset_insert x s)),
      hd, hv1.eventually hP1] with y hy hPy hhy hh' hdy hvy
    exact Bundle.diffWithin_pair_self hs hy hPy hhy hh' hdy hvy
  rw [laplacianWithin_eq_covariantDivergenceWithin]
  unfold covariantDivergenceWithin
  rw [Bundle.covariantDivergenceWithin_congr hx .rfl rfl he, Bundle.covariantDivergenceWithin_const_smul hs hx, smul_eq_mul]
  exact congrArg (2 * ·) (Bundle.covariantDivergenceWithin_pair hs hx hP1 hh.1 (hd.eq_of_nhdsWithin hx)
    hv1 (hA.covariantDerivativeWithin hx hs hP hv))

theorem Bundle.laplacian_pair_self
    (hP : P.RegularAt 2 x) (hA : P.SmoothConnectionAt 1 A x)
    (hh : P.SmoothFiberMetricAt 1 h x)
    (hd : P.gram.covariantDerivative (VectorConnection.gram A) h =ᶠ[𝓝 x] 0)
    (hv : P.SmoothSectionAt 2 v x) :
    laplacian g (fun x => h x (v x) (v x)) x =
      2 * (h x (v x) (P.laplacian g A v x) +
        Gram.hom (g x) (h x) (P.covariantDerivative A v x) (P.covariantDerivative A v x)) :=
  Bundle.laplacianWithin_pair_self uniqueDiffOnLeaves_univ (mem_univ _) hP hA hh (hd.filter_mono nhdsWithin_le_nhds) hv

end Yamabe.Manifolds

end

end

end OAI
