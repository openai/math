module

import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint
import OAI.Yamabe.Manifolds.Lie.MatrixDerivative
import OAI.Yamabe.Manifolds.SmoothWithin.TangentMap
import OAI.Yamabe.Manifolds.Bundle.Tensors
public import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity

namespace OAI

/-!
# Covariant differential of sections

Given a connection on a vector bundle, we compute the covariant derivative
of a smooth section:

* in any smooth frame (`covariantDerivativeWithin_potentialWithin`), in particular in a normal frame
  (`covariantDerivativeWithin_normal`);
* after base change (`covariantDerivativeWithin_pullWithin`) and after gauge (`covariantDerivativeWithin_gaugeWithin`);
* on multiplying a section by a scalar function (`covariantDerivativeWithin_smul`); see
  Tensor for more product rules.

For these first-order rules we need no regularity hypothesis on the connection.
If the connection and section are sufficiently regular, then so is the covariant
derivative (`SmoothConnectionWithin.covariantDerivativeWithin`).
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Manifolds
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Bundle

variable {P Q : VectorBundle X V} {A B : VectorConnection X V} {v w : X → V}
    {s : Set X} {x : X} {n : ℕ∞}

theorem covariantDerivativeWithin_add_conn :
    P.covariantDerivativeWithin (A + B) v s x = P.covariantDerivativeWithin A v s x + (B x).flip (v x) := by
  ext; simp [covariantDerivativeWithin, add_assoc]

theorem one_covariantDerivativeWithin :
    (1 : VectorBundle X V).covariantDerivativeWithin A v s x =
      diffWithin v s x + (A x).flip (v x) := rfl

@[simp] theorem one_covariantDerivativeWithin_zero_conn :
    (1 : VectorBundle X V).covariantDerivativeWithin 0 v s x = diffWithin v s x := by
  ext; simp [one_covariantDerivativeWithin]

@[simp] theorem covariantDerivativeWithin_zero : P.covariantDerivativeWithin A 0 s = 0 := by
  ext; simp [covariantDerivativeWithin, diffWithin_const]

/-- Covariant derivative determines a connection at a point. -/
theorem ext_covariantDerivativeWithin (P : VectorBundle X V)
    (h : ∀ v, P.SmoothSectionWithin 1 v s x → P.covariantDerivativeWithin A v s x = P.covariantDerivativeWithin B v s x) :
    A x = B x := by
  ext z v
  let f := fun y => P.frame x y ((P.frame x x).symm v)
  have hf : P.SmoothSectionWithin 1 f s x := by
    unfold SmoothSectionWithin
    simp only [f, ContinuousLinearEquiv.symm_apply_apply]
    exact smoothWithin_const
  have := DFunLike.congr_fun (h f hf) z
  simpa [covariantDerivativeWithin, f] using this

variable [RegularModel X 1]

theorem covariantDerivativeWithin_congr (hx : x ∈ s) (hA : A x = B x) (hv : v =ᶠ[𝓝[s] x] w) :
    P.covariantDerivativeWithin A v s x = P.covariantDerivativeWithin B w s x := by
  unfold covariantDerivativeWithin
  rw [hA, hv.eq_of_nhdsWithin hx]
  congr 1
  apply diffWithin_congr hx
  filter_upwards [hv] with y hy using congrArg _ hy

theorem covariantDerivativeWithin_congr_set {r : Set X} (h : s =ᶠ[𝓝 x] r) :
    P.covariantDerivativeWithin A v s x = P.covariantDerivativeWithin A v r x := by
  simp only [covariantDerivativeWithin, diffWithin_congr_set _ h]

theorem covariantDerivativeWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    P.covariantDerivativeWithin A v s x = P.covariantDerivative A v x :=
  covariantDerivativeWithin_congr_set (eventuallyEqSet_univ.mpr hs)

theorem covariantDerivativeWithin_mono_of_mem_nhdsWithin (hv : P.SmoothSectionWithin 1 v s x)
    {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (_hs : UniqueDiffOnLeaves s) (hrs : s ∈ 𝓝[r] x) :
    P.covariantDerivativeWithin A v r x = P.covariantDerivativeWithin A v s x := by
  unfold covariantDerivativeWithin
  rw [diffWithin_mono_uniqueDiffWithinLeaf (hr.uniqueDiffWithinLeaf hx) hv hrs]

theorem covariantDerivativeWithin_add (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hv : P.SmoothSectionWithin 1 v s x) (hw : P.SmoothSectionWithin 1 w s x) :
    P.covariantDerivativeWithin A (v + w) s x = P.covariantDerivativeWithin A v s x + P.covariantDerivativeWithin A w s x := by
  ext
  simp only [add_apply, covariantDerivativeWithin, Pi.add_apply, map_add]
  rw [diffWithin_add_apply hx hs hv hw]
  abel

theorem covariantDerivativeWithin_sub (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hv : P.SmoothSectionWithin 1 v s x) (hw : P.SmoothSectionWithin 1 w s x) :
    P.covariantDerivativeWithin A (v - w) s x = P.covariantDerivativeWithin A v s x - P.covariantDerivativeWithin A w s x := by
  ext
  simp only [add_apply, sub_apply, covariantDerivativeWithin,
    Pi.sub_apply, map_sub]
  rw [diffWithin_sub_apply hx hs hv hw]
  abel

theorem covariantDerivativeWithin_sum {ι : Type*} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    {t : Finset ι} {v : ι → X → V} (hv : ∀ i ∈ t, P.SmoothSectionWithin 1 (v i) s x) :
    P.covariantDerivativeWithin A (∑ i ∈ t, v i) s x = ∑ i ∈ t, P.covariantDerivativeWithin A (v i) s x := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    have hv' : ∀ j ∈ t, P.SmoothSectionWithin 1 (v j) s x := fun j hj => hv j (Finset.mem_insert_of_mem hj)
    have hsum : P.SmoothSectionWithin 1 (∑ j ∈ t, v j) s x := by
      rw [show (∑ j ∈ t, v j) = (fun y => ∑ j ∈ t, v j y) by ext; rw [Finset.sum_apply]]
      exact smoothSectionWithin_sum hv'
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      covariantDerivativeWithin_add hx hs (hv i (Finset.mem_insert_self ..)) hsum, ih hv']

omit [RegularModel X 1] in
theorem covariantDerivativeWithin_const_smul (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (a : ℝ) :
    P.covariantDerivativeWithin A (a • v) s x = a • P.covariantDerivativeWithin A v s x := by
  simp only [covariantDerivativeWithin, Pi.smul_apply, map_smul, smul_add]
  congr 1
  exact fderivWithin_const_smul_field
    (f := (fun y => (P.frame x y).symm (v y)) ∘ inverseCoord x) a (hs x hx)

omit [RegularModel X 1] in
theorem covariantDerivativeWithin_neg (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) :
    P.covariantDerivativeWithin A (-v) s x = -P.covariantDerivativeWithin A v s x := by
  simpa using covariantDerivativeWithin_const_smul (P := P) (A := A) (v := v) hx hs (-1)

theorem covariantDerivativeWithin_smul {f : X → ℝ} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (hf : SmoothWithin 1 f s x) (hv : P.SmoothSectionWithin 1 v s x) :
    P.covariantDerivativeWithin A (fun y => f y • v y) s x =
      f x • P.covariantDerivativeWithin A v s x + (diffWithin f s x).smulRight (v x) := by
  simp only [covariantDerivativeWithin, map_smul]
  ext
  rw [add_apply, diffWithin_smul_apply hx hs hf hv, hP]
  simp [smul_add]
  abel

section
variable {f : Y → X} {t : Set Y} {y : Y} [RegularModel Y 1]

theorem covariantDerivativeWithin_pullWithin' (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (_hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hv : P.SmoothSectionWithin 1 v s (f y)) :
    (P.pull f).covariantDerivativeWithin (Connection.pullWithin f t A) (v ∘ f) t y =
      Connection.pullWithin f t (P.covariantDerivativeWithin A v s) y := by
  unfold covariantDerivativeWithin
  rw [show (fun z => ((P.pull f).frame y z).symm ((v ∘ f) z)) =
      (fun z => (P.frame (f y) z).symm (v z)) ∘ f by rfl,
    diffWithin_comp' hy ht hv hf hm]
  ext; rfl

theorem covariantDerivativeWithin_pullWithin (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : MapsTo f t s)
    (hv : P.SmoothSectionWithin 1 v s (f y)) :
    (P.pull f).covariantDerivativeWithin (Connection.pullWithin f t A) (v ∘ f) t y =
      Connection.pullWithin f t (P.covariantDerivativeWithin A v s) y :=
  covariantDerivativeWithin_pullWithin' hy ht hs hf (eventually_mem_nhdsWithin.mono fun _ hz => hm hz) hv

theorem covariantDerivative_pull (hf : Smooth 1 f) (hv : P.SmoothSection 1 v) :
    (P.pull f).covariantDerivative (Connection.pull f A) (v ∘ f) =
      Connection.pull f (P.covariantDerivative A v) :=
  funext fun y => covariantDerivativeWithin_pullWithin (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf y) (mapsTo_univ ..) (hv _)

end

theorem covariantDerivative_add (hv : P.SmoothSection 1 v) (hw : P.SmoothSection 1 w) :
    P.covariantDerivative A (v + w) = P.covariantDerivative A v + P.covariantDerivative A w :=
  funext fun x => covariantDerivativeWithin_add (mem_univ x) uniqueDiffOnLeaves_univ (hv x) (hw x)

theorem covariantDerivative_const_smul (a : ℝ) :
    P.covariantDerivative A (a • v) = a • P.covariantDerivative A v :=
  funext fun x => covariantDerivativeWithin_const_smul (mem_univ x) uniqueDiffOnLeaves_univ a

variable [CompleteSpace V] {u g : X → V ≃L[ℝ] V}

/-- Gauge covariance. -/
theorem covariantDerivativeWithin_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hQ : Q.frame x x = 1)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) (hv : P.SmoothSectionWithin 1 v s x) :
    Q.covariantDerivativeWithin (P.gaugeWithin Q u A s) (fun y => u y (v y)) s x =
      (u x).toContinuousLinearMap ∘L P.covariantDerivativeWithin A v s x := by
  let H := (P.frame x)⁻¹ * u⁻¹ * Q.frame x
  let R := fun y => (H y).toContinuousLinearMap
  let z := fun y => (Q.frame x y).symm (u y (v y))
  have hHx : H x = (u x)⁻¹ := by simp [H, hP, hQ]
  have hzx : z x = u x (v x) := by simp [z, hQ]
  have hH : SmoothWithin 1 H s x := hu.inv
  have hR : SmoothWithin 1 R s x := hH.cle_coe
  have hz : SmoothWithin 1 z s x := hu.cle_apply hv
  have hvz : (fun y => (P.frame x y).symm (v y)) = (fun y => R y (z y)) := by
    ext; simp [z, R, H]
  simp only [covariantDerivativeWithin, gaugeWithin, hvz]
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply]
  rw [diffWithin_clm_apply_apply hx hs hR hz, Lie.logDerivativeWithin_gl hx hs hH]
  simp [hzx, R, hHx, Lie.Ad_gl]
  abel

theorem covariantDerivativeWithin_potentialWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1)
    (hg : P.SmoothFrameWithin 1 g s x) (hv : P.SmoothSectionWithin 1 v s x) :
    (1 : VectorBundle X V).covariantDerivativeWithin (P.potentialWithin g A s) (fun y => (g y).symm (v y)) s x =
      (g x).symm.toContinuousLinearMap ∘L P.covariantDerivativeWithin A v s x :=
  covariantDerivativeWithin_gaugeWithin hx hs hP rfl hg.smoothBundleMapWithin.inv hv

theorem covariantDerivative_gauge (hP : P.Regular 1) (hQ : Q.Regular 1)
    (hu : P.SmoothBundleMap Q 1 u) (hv : P.SmoothSection 1 v) :
    Q.covariantDerivative (P.gauge Q u A) (fun y => u y (v y)) =
      fun x => (u x).toContinuousLinearMap ∘L P.covariantDerivative A v x :=
  funext fun x => covariantDerivativeWithin_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ (hP x).1 (hQ x).1 (hu x) (hv x)

theorem covariantDerivativeWithin_normal (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.frame x x = 1) (hg : P.SmoothFrameWithin 1 g s x)
    (hgx : g x = 1) (hzero : P.potentialWithin g A s x = 0)
    (hv : P.SmoothSectionWithin 1 v s x) :
    P.covariantDerivativeWithin A v s x = diffWithin (fun y => (g y).symm (v y)) s x := by
  ext z
  have h := DFunLike.congr_fun (covariantDerivativeWithin_potentialWithin (A := A) hx hs hP hg hv) z
  simpa [one_covariantDerivativeWithin, hzero, hgx] using h.symm

/-- Regularity of the covariant differential. -/
@[aos, jet]
theorem SmoothConnectionWithin.covariantDerivativeWithin [RegularModel X (n + 1)]
    (hA : P.SmoothConnectionWithin n A s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n + 1) s x) (hv : P.SmoothSectionWithin (n + 1) v s x) :
    ((tangentBundle X).hom P).SmoothSectionWithin n (P.covariantDerivativeWithin A v s) s x := by
  let z := fun y => (P.frame x y).symm (v y)
  have hz : SmoothWithin (n + 1) z s x := hv
  have hd : ((tangentBundle X).hom 1).SmoothSectionWithin n (diffWithin z s) s x := by
    have h := hz.smoothSectionWithin_diffWithin le_rfl hx hs
    rw [tangentBundle_self] at h
    exact h
  have hz' : (1 : VectorBundle X V).SmoothSectionWithin n z s x :=
    smoothSectionWithin_one.mpr (hz.of_le le_self_add)
  let a := P.potentialWithin (P.frame x) A s
  have ha : ((tangentBundle X).hom ((1 : VectorBundle X V).hom 1)).SmoothSectionWithin n a s x := by
    rw [hom_one_one]
    exact hA
  have h := hd.add (ha.clm_flip.clm_apply hz')
  unfold SmoothSectionWithin at h ⊢
  apply h.congr_of_eventuallyEq
  · filter_upwards [eventually_mem_nhdsWithin, hP.eventually, hP.eventually_frame,
      hv.eventually hP] with y hy hP hfr hv
    have hy' := covariantDerivativeWithin_potentialWithin (A := A) hy hs hP.self
      (hfr.of_le (show 1 ≤ n + 1 from le_add_self)) (hv.of_le le_add_self)
    ext ξ
    exact (DFunLike.congr_fun hy'.symm ((tangentBundle X).frame x y ξ))
  · have hy' := covariantDerivativeWithin_potentialWithin (A := A) hx hs hP.self
      (smoothFrameWithin_frame (P := P)) (hv.of_le le_add_self)
    ext ξ
    exact (DFunLike.congr_fun hy'.symm ((tangentBundle X).frame x x ξ))

end Bundle
end Yamabe.Manifolds

end

end OAI
