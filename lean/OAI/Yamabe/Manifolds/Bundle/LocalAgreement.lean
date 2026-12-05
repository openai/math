module
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Bundle.FormCovariantDerivative

namespace OAI

/-!
# Transfer connection formulas via agreement of bundle germs

Use e.g. when changing base maps of a pullback (`P.agreesWithin_pull`). Importantly, transfer
does not require good bundles or connections; the connection/curvature formulas are
unchanged on the nose.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Filter Set Topology

namespace Yamabe.Manifolds.Bundle

variable {X : Type*} [TopologicalSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {P P' Q Q' : Bundle X G} {L L' : VectorBundle X V} {M M' : VectorBundle X W}
  {s : Set X} {x : X} {n : ℕ∞}

theorem AgreesWithin.hom (h : L.AgreesWithin L' s x) (k : M.AgreesWithin M' s x) :
    (L.hom M).AgreesWithin (L'.hom M') s x :=
  (Eventually.and h k).mono fun _ hy => (hy.1.and hy.2).mono fun _ hz =>
    congrArg₂ ContinuousLinearEquiv.arrowCongr hz.1 hz.2

theorem AgreesWithin.dual (h : L.AgreesWithin L' s x) : L.dual.AgreesWithin L'.dual s x := h.hom .rfl

theorem AgreesWithin.sum (h : L.AgreesWithin L' s x) (k : M.AgreesWithin M' s x) :
    (L.sum M).AgreesWithin (L'.sum M') s x :=
  (Eventually.and h k).mono fun _ hy => (hy.1.and hy.2).mono fun _ hz =>
    congrArg₂ ContinuousLinearEquiv.prodCongr hz.1 hz.2

theorem AgreesWithin.alternatingTensors (h : L.AgreesWithin L' s x) (k : M.AgreesWithin M' s x)
    (p : ℕ) :
    (L.alternatingTensors M p).AgreesWithin (L'.alternatingTensors M' p) s x :=
  (Eventually.and h k).mono fun _ hy => (hy.1.and hy.2).mono fun _ hz =>
    congrArg₂ Alternating.frame hz.1 hz.2

theorem AgreesWithin.ad (h : P.AgreesWithin P' s x) : P.ad.AgreesWithin P'.ad s x := h.push _

theorem AgreesOn.hom (h : L.AgreesOn L' s) (k : M.AgreesOn M' s) :
    (L.hom M).AgreesOn (L'.hom M') s :=
  fun x hx => (h x hx).hom (k x hx)

theorem AgreesOn.dual (h : L.AgreesOn L' s) : L.dual.AgreesOn L'.dual s := h.hom .rfl

theorem AgreesOn.sum (h : L.AgreesOn L' s) (k : M.AgreesOn M' s) :
    (L.sum M).AgreesOn (L'.sum M') s :=
  fun x hx => (h x hx).sum (k x hx)

theorem AgreesOn.alternatingTensors (h : L.AgreesOn L' s) (k : M.AgreesOn M' s) (p : ℕ) :
    (L.alternatingTensors M p).AgreesOn (L'.alternatingTensors M' p) s :=
  fun x hx => (h x hx).alternatingTensors (k x hx) p

theorem AgreesOn.ad (h : P.AgreesOn P' s) : P.ad.AgreesOn P'.ad s := h.push _

variable [Space X] {v v' : X → V}

theorem AgreesWithin.smoothSectionWithin_congr (h : L.AgreesWithin L' s x)
    (e : v =ᶠ[𝓝[insert x s] x] v')
    (hv : L.SmoothSectionWithin n v s x) : L'.SmoothSectionWithin n v' s x := by
  refine SmoothWithin.congr_of_eventuallyEq_insert hv ?_
  filter_upwards [h.frame, e] with y h e
  rw [h, e]

theorem AgreesWithin.smoothSectionWithin (h : L.AgreesWithin L' s x)
    (hv : L.SmoothSectionWithin n v s x) : L'.SmoothSectionWithin n v s x :=
  h.smoothSectionWithin_congr .rfl hv

theorem AgreesOn.smoothSectionOn (h : L.AgreesOn L' s) (hv : L.SmoothSectionOn n v s) :
    L'.SmoothSectionOn n v s :=
  fun x hx => (h x hx).smoothSectionWithin (hv x hx)

variable [Model X E]

theorem AgreesWithin.forms (h : L.AgreesWithin L' s x) (p : ℕ) : (L.forms p).AgreesWithin
    (L'.forms p) s x :=
  AgreesWithin.alternatingTensors .rfl h p

theorem AgreesOn.forms (h : L.AgreesOn L' s) (p : ℕ) : (L.forms p).AgreesOn (L'.forms p) s :=
  AgreesOn.alternatingTensors .rfl h p

variable [RegularModel X 0]
  {u u' : X → G} {A A' : Connection X G}
  {B B' : VectorConnection X V} {φ φ' : X → V ≃L[ℝ] W}

private theorem diffWithin_congr_insert {Y F : Type*} [TopologicalSpace Y] [Space Y]
    [Model Y F] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : X → Y}
    (h : f =ᶠ[𝓝[insert x s] x] g) : diffWithin f s x = diffWithin g s x :=
  diffWithin_congr' (h.filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
    (h.eq_of_nhdsWithin (mem_insert _ _))

open scoped LieCharts in
theorem AgreesWithin.gaugeWithin_congr (h : P.AgreesWithin P' s x) (k : Q.AgreesWithin Q' s x)
    (hu : u =ᶠ[𝓝[insert x s] x] u') (hA : A x = A' x) :
    P.gaugeWithin Q u A s x = P'.gaugeWithin Q' u' A' s x := by
  unfold gaugeWithin
  rw [hu.eq_of_nhdsWithin (mem_insert _ _), hA]
  refine congrArg (_ + ·) (diffWithin_congr_insert ?_)
  filter_upwards [h.frame, k.frame, hu] with y h k e
  simp only [Pi.mul_apply, Pi.inv_apply, h, k, e]

theorem AgreesWithin.gaugeWithin (h : P.AgreesWithin P' s x) (k : Q.AgreesWithin Q' s x) :
    P.gaugeWithin Q u A s x = P'.gaugeWithin Q' u A s x :=
  h.gaugeWithin_congr k .rfl rfl

theorem AgreesOn.gaugeWithin (h : P.AgreesOn P' s) (k : Q.AgreesOn Q' s) :
    EqOn (P.gaugeWithin Q u A s) (P'.gaugeWithin Q' u A s) s :=
  fun {x} hx => (h x hx).gaugeWithin (k x hx)

theorem AgreesWithin.potentialWithin_congr (h : P.AgreesWithin P' s x)
    (hu : u =ᶠ[𝓝[insert x s] x] u') (hA : A x = A' x) :
    P.potentialWithin u A s x = P'.potentialWithin u' A' s x :=
  h.gaugeWithin_congr .rfl (hu.fun_comp (·⁻¹)) hA

theorem AgreesWithin.potentialWithin (h : P.AgreesWithin P' s x) :
    P.potentialWithin u A s x = P'.potentialWithin u A s x :=
  h.potentialWithin_congr .rfl rfl

theorem AgreesOn.potentialWithin (h : P.AgreesOn P' s) :
    EqOn (P.potentialWithin u A s) (P'.potentialWithin u A s) s :=
  fun {x} hx => (h x hx).potentialWithin

theorem AgreesWithin.potentialWithin_frame_congr (h : P.AgreesWithin P' s x)
    (hA : A =ᶠ[𝓝[insert x s] x] A') :
    P.potentialWithin (P.frame x) A s =ᶠ[𝓝[insert x s] x] P'.potentialWithin (P'.frame x) A' s := by
  filter_upwards [eventually_mem_nhdsWithin, h.eventually_insert,
    eventually_eventually_nhdsWithin.mpr h.frame, hA] with y hy h hf e
  exact (h.mono (subset_insert _ _)).potentialWithin_congr
    (hf.filter_mono (nhdsWithin_mono _ (insert_subset hy (subset_insert _ _)))) e

theorem AgreesWithin.smoothConnectionWithin_congr (h : P.AgreesWithin P' s x)
    (e : A =ᶠ[𝓝[insert x s] x] A')
    (hA : P.SmoothConnectionWithin n A s x) : P'.SmoothConnectionWithin n A' s x :=
  AgreesWithin.smoothSectionWithin_congr .rfl (h.potentialWithin_frame_congr e) hA

theorem AgreesWithin.smoothConnectionWithin (h : P.AgreesWithin P' s x)
    (hA : P.SmoothConnectionWithin n A s x) : P'.SmoothConnectionWithin n A s x :=
  h.smoothConnectionWithin_congr .rfl hA

theorem AgreesOn.smoothConnectionOn (h : P.AgreesOn P' s) (hA : P.SmoothConnectionOn n A s) :
    P'.SmoothConnectionOn n A s :=
  fun x hx => (h x hx).smoothConnectionWithin (hA x hx)

theorem AgreesWithin.covariantDerivativeWithin_congr (h : L.AgreesWithin L' s x) (hB : B x = B' x)
    (hv : v =ᶠ[𝓝[insert x s] x] v') :
    L.covariantDerivativeWithin B v s x = L'.covariantDerivativeWithin B' v' s x := by
  unfold covariantDerivativeWithin
  rw [hB, hv.eq_of_nhdsWithin (mem_insert _ _)]
  refine congrArg (· + _) (diffWithin_congr_insert ?_)
  filter_upwards [h.frame, hv] with y h e
  rw [h, e]

theorem AgreesWithin.covariantDerivativeWithin (h : L.AgreesWithin L' s x) :
    L.covariantDerivativeWithin B v s x = L'.covariantDerivativeWithin B v s x :=
  h.covariantDerivativeWithin_congr rfl .rfl

theorem AgreesOn.covariantDerivativeWithin (h : L.AgreesOn L' s) :
    EqOn (L.covariantDerivativeWithin B v s) (L'.covariantDerivativeWithin B v s) s :=
  fun {x} hx => (h x hx).covariantDerivativeWithin

theorem AgreesWithin.transportWithin_congr (h : L.AgreesWithin L' s x) (k : M.AgreesWithin M' s x)
    (hφ : φ =ᶠ[𝓝[insert x s] x] φ') (hB : B x = B' x) :
    L.transportWithin M φ B s x = L'.transportWithin M' φ' B' s x := by
  unfold transportWithin
  rw [hφ.eq_of_nhdsWithin (mem_insert _ _)]
  refine congrArg (fun w => -(_ ∘L w)) ?_
  exact (h.hom k).covariantDerivativeWithin_congr (by unfold VectorConnection.hom; rw [hB])
    (hφ.fun_comp ContinuousLinearEquiv.toContinuousLinearMap)

theorem AgreesWithin.transportWithin (h : L.AgreesWithin L' s x) (k : M.AgreesWithin M' s x) :
    L.transportWithin M φ B s x = L'.transportWithin M' φ B s x :=
  h.transportWithin_congr k .rfl rfl

theorem AgreesOn.transportWithin (h : L.AgreesOn L' s) (k : M.AgreesOn M' s) :
    EqOn (L.transportWithin M φ B s) (L'.transportWithin M' φ B s) s :=
  fun {x} hx => (h x hx).transportWithin (k x hx)

variable {p : ℕ} {ω ω' : Form X V p}

private theorem exteriorDerivativeWithin_congr_insert (h : ω =ᶠ[𝓝[insert x s] x] ω') :
    exteriorDerivativeWithin ω s x = exteriorDerivativeWithin ω' s x := by
  unfold exteriorDerivativeWithin
  refine congrArg _ (diffWithin_congr_insert ?_)
  filter_upwards [h] with y hy
  rw [hy]

theorem AgreesWithin.curvatureWithin_congr (h : P.AgreesWithin P' s x)
    (hA : A =ᶠ[𝓝[insert x s] x] A') :
    P.curvatureWithin A s x = P'.curvatureWithin A' s x := by
  simp only [curvatureWithin]
  have e := h.potentialWithin_frame_congr hA
  rw [e.eq_of_nhdsWithin (mem_insert _ _)]
  exact congrArg (· + _) (exteriorDerivativeWithin_congr_insert (e.fun_comp Alternating.of1))

theorem AgreesWithin.curvatureWithin (h : P.AgreesWithin P' s x) :
    P.curvatureWithin A s x = P'.curvatureWithin A s x :=
  h.curvatureWithin_congr .rfl

theorem AgreesOn.curvatureWithin (h : P.AgreesOn P' s) : EqOn (P.curvatureWithin A s)
    (P'.curvatureWithin A s) s :=
  fun {x} hx => (h x hx).curvatureWithin

theorem AgreesWithin.covariantExteriorWithin_congr (h : L.AgreesWithin L' s x) (hB : B x = B' x)
    (hω : ω =ᶠ[𝓝[insert x s] x] ω') : L.covariantExteriorWithin B ω s x = L'.covariantExteriorWithin B' ω' s x := by
  unfold covariantExteriorWithin
  rw [hB, hω.eq_of_nhdsWithin (mem_insert _ _)]
  refine congrArg (· + _) (exteriorDerivativeWithin_congr_insert ?_)
  filter_upwards [h.frame, hω] with y h e
  rw [h, e]

theorem AgreesWithin.covariantExteriorWithin (h : L.AgreesWithin L' s x) :
    L.covariantExteriorWithin B ω s x = L'.covariantExteriorWithin B ω s x :=
  h.covariantExteriorWithin_congr rfl .rfl

theorem AgreesOn.covariantExteriorWithin (h : L.AgreesOn L' s) : EqOn
    (L.covariantExteriorWithin B ω s) (L'.covariantExteriorWithin B ω s) s :=
  fun {x} hx => (h x hx).covariantExteriorWithin

end Yamabe.Manifolds.Bundle

end

end OAI
