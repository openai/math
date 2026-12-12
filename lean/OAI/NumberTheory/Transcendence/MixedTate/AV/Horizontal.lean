module

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Theta
import OAI.NumberTheory.Transcendence.Curves.Integrals.LocalSolve
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Line connection on a complex vector space

A presentation by charts: over each open set we have a frame `a`
and a connection 1-form `t`. Frame change transforms `t` by the
logarithmic derivative. We want a horizontal frame `p`, i.e.
dlog(p/a) = t.

Calculus: we have a global holomorphic curvature (locally dt).
If curvature vanishes, there is a horizontal frame.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Transcendence.AGp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a b : V → ℂˣ} {x : V} {s t : V →L[ℂ] ℂ}

/-- dlog(a) = t at x. -/
def DLog (a : V → ℂˣ) (t : V →L[ℂ] ℂ) (x : V) : Prop :=
  HasFDerivAt (fun y => (a y).val) ((a x).val • t) x

namespace DLog

lemma has (h : DLog a t x) : HasFDerivAt (fun y => (a y).val) ((a x).val • t) x := h

lemma const (c : ℂˣ) : DLog (fun _ => c) 0 x := by
  unfold DLog
  convert! hasFDerivAt_const (𝕜 := ℂ) c.val x using 1
  ext; simp

lemma exp {f : V → ℂ} (h : HasFDerivAt f t x) : DLog (fun y => expU (f y)) t x := h.cexp

lemma mul (h : DLog a s x) (k : DLog b t x) :
    DLog (fun y => a y * b y) (s+t) x := by
  unfold DLog
  convert! h.has.mul k.has using 1
  ext; simp; ring

lemma inv (h : DLog a s x) :
    DLog (fun y => (a y)⁻¹) (-s) x := by
  unfold DLog; simp only [Units.val_inv_eq_inv_val]
  convert! (hasDerivAt_inv _).comp_hasFDerivAt x h.has using 1
  · ext; simp; field_simp
  · simp

lemma div (h : DLog a s x) (k : DLog b t x) :
    DLog (fun y => a y / b y) (s-t) x := by
  simpa only [div_eq_mul_inv,sub_eq_add_neg] using h.mul k.inv

lemma shift {v} (h : DLog a s (x+v)) : DLog (fun y => a (y+v)) s x :=
  h.has.comp (f := (· + v)) x ((hasFDerivAt_id x).add_const v)

lemma congr (h : DLog a s x) (e : a =ᶠ[𝓝 x] b) : DLog b s x := by
  rw [DLog,← e.eq_of_nhds]
  exact h.has.congr_of_eventuallyEq (e.symm.fun_comp _)

lemma closed {τ : V → V →L[ℂ] ℂ} {dτ : V →L[ℂ] V →L[ℂ] ℂ}
    (h : ∀ᶠ y in 𝓝 x, DLog a (τ y) y) (hd : HasFDerivAt τ dτ x) (v w : V) :
    dτ v w = dτ w v := by
  have e := second_derivative_symmetric_of_eventually (f := fun y => (a y).val)
    (f' := fun y => (a y).val • τ y) h (h.self_of_nhds.has.smul hd) v w
  simp at e
  apply mul_left_cancel₀ (a x).ne_zero
  linear_combination e

lemma is_const {U : Set V} (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ x ∈ U, DLog a 0 x) {x y} (hx : x ∈ U) (hy : y ∈ U) : a x = a y := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  refine Units.ext (ho.is_const_of_fderiv_eq_zero (f := fun z => (a z).val) hc
    (fun z hz => (h z hz).has.differentiableAt.differentiableWithinAt) ?_ hx hy)
  intro z hz
  rw [(h z hz).has.fderiv]
  ext; simp

lemma is_const_univ (h : ∀ x, DLog a 0 x) (x y : V) : a x = a y :=
  is_const isOpen_univ isPreconnected_univ (fun x _ => h x) (Set.mem_univ x) (Set.mem_univ y)

end DLog

structure LineConnection (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (I : Type*) where
  U : I → Set V
  isOpen (i) : IsOpen (U i)
  cover (x : V) : ∃ i, x ∈ U i
  a : I → V → ℂˣ
  t : I → V → V →L[ℂ] ℂ
  analytic {x i} : x ∈ U i → AnalyticAt ℂ (t i) x
  glue {x i j} : x ∈ U i → x ∈ U j → DLog (fun y => a j y / a i y) (t i x - t j x) x

namespace LineConnection

variable {I : Type*} (C : LineConnection V I) {i j : I}

lemma dt (hi : x ∈ C.U i) : DifferentiableAt ℂ (C.t i) x := (C.analytic hi).differentiableAt

def curvAt (i : I) (x v w : V) : ℂ :=
  fderiv ℂ (C.t i) x v w - fderiv ℂ (C.t i) x w v

lemma curvAt_eq (hi : x ∈ C.U i) (hj : x ∈ C.U j) (v w : V) :
    C.curvAt i x v w = C.curvAt j x v w := by
  have e := DLog.closed (a := fun y => C.a j y / C.a i y) (by
    filter_upwards [(C.isOpen i).mem_nhds hi, (C.isOpen j).mem_nhds hj]
    exact fun _ hy hy' => C.glue hy hy')
    ((C.dt hi).hasFDerivAt.sub (C.dt hj).hasFDerivAt) v w
  exact sub_eq_sub_iff_sub_eq_sub.mpr e

def curvature (v w x : V) : ℂ := C.curvAt (C.cover x).choose x v w

lemma curvature_eq (hi : x ∈ C.U i) (v w : V) :
    C.curvature v w x = fderiv ℂ (C.t i) x v w - fderiv ℂ (C.t i) x w v :=
  C.curvAt_eq (C.cover x).choose_spec hi v w

lemma differentiable_curvature (v w : V) : Differentiable ℂ (C.curvature v w) := by
  intro x
  obtain ⟨i,hi⟩ := C.cover x
  have h (u v : V) : DifferentiableAt ℂ (fun y => fderiv ℂ (C.t i) y u v) x :=
    (((C.analytic hi).fderiv.differentiableAt.clm_apply (differentiableAt_const u)).clm_apply
      (differentiableAt_const v))
  apply ((h v w).sub (h w v)).congr_of_eventuallyEq
  filter_upwards [(C.isOpen i).mem_nhds hi] with _ hy using C.curvature_eq hy v w

private lemma monodromy {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {Y : Type*} (P : Curves.LocalSolve X (fun _ => Y))
    (hc : ∀ f g x, P.ok f x → f =ᶠ[𝓝 x] g → P.ok g x)
    (x : X) (y : Y) : ∃ f, (∀ x, P.ok f x) ∧ f x = y := by
  let r (z : X) : Path.Homotopic.Quotient x z := .mk (PathConnectedSpace.somePath x z)
  refine ⟨(fun z => P.transport (r z) y), fun z => ?_, ?_⟩
  · obtain ⟨U,hz,hU,-,d⟩ := P.domains z _ isOpen_univ (Set.mem_univ _)
    obtain ⟨f,hf,hfz⟩ := d.existence z hz (P.transport (r z) y)
    obtain ⟨W,⟨hW,hz',hp⟩,hsub⟩ :=
      (isOpen_isPathConnected_basis z).mem_iff.mp (hU.mem_nhds hz)
    apply hc _ _ _ (hf z hz)
    filter_upwards [hW.mem_nhds hz'] with w hw
    obtain ⟨p,hp⟩ := hp.joinedIn z hz' w hw
    rw [← P.transport_solution p hU (fun t => hsub (hp t)) hf,
      hfz, ← P.transport_trans, Subsingleton.elim ((r z).trans (.mk p)) (r w)]
  · beta_reduce; rw [Subsingleton.elim (r x) (.refl x), P.transport_refl]

/-- Frame p satisfies the horizontal differential condition at x. -/
def Horizontal (p : V → ℂˣ) (x : V) : Prop :=
  ∀ i, x ∈ C.U i → DLog (fun y => p y / C.a i y) (C.t i x) x

variable {p q : V → ℂˣ}

lemma horizontal_iff (hi : x ∈ C.U i) :
    C.Horizontal p x ↔ DLog (fun y => p y / C.a i y) (C.t i x) x := by
  refine ⟨fun h => h i hi, fun h j hj => ?_⟩
  simpa using h.mul (C.glue hj hi)

lemma horizontal_ratio (hp : C.Horizontal p x) (hq : C.Horizontal q x) :
    DLog (fun y => p y / q y) 0 x := by
  obtain ⟨i,hi⟩ := C.cover x
  simpa using (hp i hi).div (hq i hi)

/-- Flatness supplies a global horizontal frame. -/
lemma exists_horizontal (h : ∀ v w x, C.curvature v w x = 0) :
    ∃ p, (∀ x, C.Horizontal p x) ∧ p 0 = 1 := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  refine monodromy ⟨C.Horizontal,?_⟩ ?_ 0 1
  · intro x U ho hx
    obtain ⟨i,hi⟩ := C.cover x
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
      ((ho.inter (C.isOpen i)).mem_nhds ⟨hx,hi⟩)
    refine ⟨_,Metric.mem_ball_self hr,Metric.isOpen_ball,
      hb.trans Set.inter_subset_left,?_,?_⟩
    · obtain ⟨f,hf⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
        (ω := C.t i) Metric.isOpen_ball
        (fun y hy => ((C.dt (hb hy).2).restrictScalars ℝ).differentiableWithinAt)
        (by
          intro y hy v w
          rw [((C.dt (hb hy).2).hasFDerivAt.restrictScalars ℝ).fderiv]
          apply sub_eq_zero.mp
          exact (C.curvature_eq (hb hy).2 v w).symm.trans (h ..))
      intro y _ u
      let c := u / C.a i y / expU (f y)
      refine ⟨fun z => c * expU (f z) * C.a i z, fun z hz => ?_, by simp [c]⟩
      rw [C.horizontal_iff (hb hz).2]
      simpa using (DLog.const c).mul (DLog.exp (hf z hz))
    · intro p q hp hq y hy h z hz
      have e := DLog.is_const Metric.isOpen_ball (convex_ball x r).isPreconnected
        (fun w hw => C.horizontal_ratio (hp w hw) (hq w hw)) hz hy
      exact div_eq_one.mp (e.trans (div_eq_one.mpr h))
  · exact fun p q x hp e i hi => (hp i hi).congr (e.div .rfl)

structure Shift (v : V) (k : V →L[ℂ] ℂ) : Prop where
  domain {i : I} {x : V} : x ∈ C.U i → x + v ∈ C.U i
  frame (i : I) (x : V) : C.a i (x + v) = C.a i x
  translate (i : I) (x : V) : C.t i (x + v) = C.t i x + k

namespace Shift

variable {C} {v : V} {k : V →L[ℂ] ℂ} (h : C.Shift v k)

include h

lemma deriv {x} (hi : x ∈ C.U i) :
    fderiv ℂ (C.t i) (x + v) = fderiv ℂ (C.t i) x := by
  have e := (C.dt (h.domain hi)).hasFDerivAt.comp (f := (· + v)) x
    ((hasFDerivAt_id x).add_const v)
  simp only [Function.comp_def,h.translate] at e
  exact e.unique ((C.dt hi).hasFDerivAt.add_const k)

lemma curvature (z w x : V) : C.curvature z w (x + v) = C.curvature z w x := by
  obtain ⟨i,hi⟩ := C.cover x
  rw [C.curvature_eq (h.domain hi), C.curvature_eq hi,h.deriv hi]

lemma horizontal (hp : ∀ x, C.Horizontal p x) (hp₀ : p 0 = 1) (x : V) :
    p (x+v) = p x * p v * expU (k x) := by
  have d (z) : DLog (fun y => p (y+v) / p y) k z := by
    obtain ⟨i,hi⟩ := C.cover z
    simpa [h.frame,h.translate] using ((hp _ i (h.domain hi)).shift.div (hp z i hi))
  have d' (z) : DLog (fun y => p (y+v) / p y / expU (k y)) 0 z := by
    simpa using (d z).div (DLog.exp k.hasFDerivAt)
  have e := DLog.is_const_univ d' x 0
  rw [zero_add,hp₀,map_zero,expU_zero,div_one,div_one,
    div_eq_iff_eq_mul, div_eq_iff_eq_mul'] at e
  simpa only [mul_assoc] using e

end Shift
end LineConnection
end OAI.NumberTheory.Transcendence.AGp
