module

public import OAI.NumberTheory.Langlands.LMS.KM.KMCore
public import OAI.NumberTheory.Langlands.LMS.KM.KMMoment
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.LMS.BoundCore
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Proof of the dyadic KM principle

Use pure evaluations of a bounded subsystem and the pure system convolution
criterion. Then pass to limits of bounded approximations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.KM

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands
open _root_.MeasureTheory Filter Topology

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {A : Row C}
  (cm : ContinuousMoments.{u})
  {F : (ℕ → Measure ℝ) → ℝ}

section Bounded
variable {b : Bool} {S : LMS C b}

private theorem support (x y : S A) (hb : IsScalarBound x y) :
    ∃ r, ∀ e : Eval S, ∀ᵐ z ∂(displacement (e.f x) (e.f y)), |z| ≤ r := by
  obtain ⟨r, hl, hr⟩ := hb
  refine ⟨r, fun e => ?_⟩
  have hlo := e.f.monotone _ hl
  have hhi := e.f.monotone _ hr
  rw [e.f.map_shift] at hlo hhi
  rw [← le_ae_displacement] at hlo
  rw [← ae_displacement_le] at hhi
  exact (hlo.and hhi).mono fun z => abs_le.mpr

private theorem call (x y : S A) (s : ℝ) (e : Eval S) :
    callPayoff (displacement (e.f x) (e.f y)) s =
      e.val y - e.val (y ⊓ shift x s) := by
  rw [callPayoff_displacement, gap, Eval.val, Eval.val, e.f.map_inf, e.f.map_shift]


include cm

private theorem integral_tendsto (x y : S A) (hb : IsScalarBound x y)
    {ι : Type u} (l : Filter ι) (E : ι → Eval S) (e : Eval S)
    (h : ∀ {A} (z : S A), Tendsto (fun i => (E i).val z) l (𝓝 (e.val z)))
    {f : ℝ → ℝ} (hf : Continuous f) (hg : Growth f) :
    Tendsto (fun i => ∫ t, f t ∂(displacement ((E i).f x) ((E i).f y))) l
      (𝓝 (∫ t, f t ∂(displacement (e.f x) (e.f y)))) := by
  refine cm l (fun i => displacement ((E i).f x) ((E i).f y)) _
    (fun _ => prob ..) (prob ..)
    (fun _ => memLp_displacement ..) (memLp_displacement ..) ?_ ?_ ?_ f hf hg
  · intro s
    simp only [call]
    exact (h y).sub (h _)
  · simp only [integral_displacement]
    exact (h y).sub (h x)
  · obtain ⟨r, hr⟩ := support x y hb
    exact Or.inr ⟨r, fun i => hr (E i), hr e⟩

private theorem cost (hF : MomentExpr F)
    (hb : ∀ {B} (x y : S B), IsScalarBound x y)
    (x y : S A) :
    IsCost (fun e : Eval S => F (e.T.dyadicDisp (e.f x) (e.f y))) where
  split e s := moment_split hF s (e.f x) (e.f y)
  tendsto l E e h := by
    refine moment_tendsto hF l (fun i => (E i).T.dyadicDisp _ _) _ ?_
    intro k f hf hg
    simp only [dyadicDisp, ← map_dyadic]
    exact integral_tendsto cm _ _ (hb ..) l E e h hf hg

omit cm in
private theorem dyadic_conv {T : LMS C} (hv : T.Convolution) (x y : T A) :
    T.dyadicDisp x y = dyadicConv (displacement x y) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    have : IsFiniteMeasure (T.dyadicDisp x y k) := by unfold dyadicDisp; infer_instance
    rw [dyadicConv_succ, ← ih, convOrZero_eq_conv]
    exact hv (T.dyadic x k) (T.dyadic y k) (T.dyadic x k) (T.dyadic y k)

private theorem bounded [RevalueAPI.{u}] [DichotomyAPI.{u}] (ca : ConvolutionAPI.{u})
    (hF : MomentExpr F)
    (hb : ∀ {B} (x y : S B), IsScalarBound x y)
    (x y : S A) (init : Eval S) {r : ℝ}
    (h : ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∃ t, ∀ᵐ z ∂μ, |z| ≤ t) →
      F (dyadicConv μ) ≤ r) :
    F (init.T.dyadicDisp (init.f x) (init.f y)) ≤ r := by
  obtain ⟨e, hp, hm⟩ := exists_pure_max hb (cost cm hF hb x y) init
  suffices F (e.T.dyadicDisp (e.f x) (e.f y)) ≤ r from (hm init).trans this
  rw [dyadic_conv ((ca e.T).mpr hp)]
  obtain ⟨t, ht⟩ := support x y (hb x y)
  exact h _ (prob ..) ⟨t, ht e⟩

end Bounded

section Continuous
open BTMetric
variable (S : LMS C)

private theorem continuous_dyadic (k : ℕ) :
    Continuous (fun x : S A => S.dyadic x k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih => exact (S.continuous_mul _ _).comp (ih.prodMk ih)

include cm

private theorem continuous_integral {f : ℝ → ℝ} (hf : Continuous f) (hg : Growth f) :
    Continuous (fun p : S A × S A => ∫ t, f t ∂(displacement p.1 p.2)) := by
  refine continuous_iff_continuousAt.mpr fun p =>
    cm (𝓝 p) (fun q => displacement q.1 q.2) (displacement p.1 p.2)
      (fun _ => prob ..) (prob ..)
      (fun _ => memLp_displacement ..) (memLp_displacement ..)
      ?_ ?_ (Or.inl ?_) f hf hg
  · intro s
    simp only [callPayoff_displacement]
    exact (continuous_gap.comp
      (continuous_snd.prodMk ((isometry_shift s).continuous.comp continuous_fst))).tendsto p
  · simp only [integral_displacement]
    exact ((continuous_rk.comp continuous_snd).sub
      (continuous_rk.comp continuous_fst)).tendsto p
  · simp only [integral_sq_displacement, ← dist_eq_d₂]
    exact ((continuous_fst.dist continuous_snd).pow 2).tendsto p

private theorem continuous_moment (hF : MomentExpr F) :
    Continuous (fun p : S A × S A => F (S.dyadicDisp p.1 p.2)) := by
  refine continuous_iff_continuousAt.mpr fun p =>
    moment_tendsto hF (𝓝 p) (fun q => S.dyadicDisp q.1 q.2) _ ?_
  intro k f hf hg
  have hc := continuous_dyadic (A := A) S k
  exact ((continuous_integral cm S hf hg).comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))).tendsto p

end Continuous

include cm

public theorem api [RevalueAPI.{u}] [DichotomyAPI.{u}] (ca : ConvolutionAPI.{u}) :
    DyadicKMAPI.{u} where
  dyadic_km {_} _ _ S {A} x y {F} {b} hF h := by
    have d := dense_isScalarBound (0 : S A)
    have cl : IsClosed {p : S A × S A | F (S.dyadicDisp p.1 p.2) ≤ b} :=
      isClosed_le (continuous_moment cm S hF) continuous_const
    refine (d.prod d).induction (P := fun p => F (S.dyadicDisp p.1 p.2) ≤ b) ?_ cl (x, y)
    intro p hp
    exact bounded cm ca hF (S := S.boundCore) (A := A) (S.boundCore_bound)
      ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩ ⟨S, S.boundCoreHom⟩ h

end OAI.NumberTheory.Langlands.LMS.KM
