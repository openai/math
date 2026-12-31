module

public import OAI.NumberTheory.Langlands.Price.Expense
public import OAI.NumberTheory.Langlands.Price.PolyHolo
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# First variation data

We measure normalized derivatives through objects, using the mass
tangent. Disk constraints on these slopes are exactly operator norm
bounds on the corresponding charges.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Filter Set Topology

variable {C : TriCat.{0}} {P : ℂ → Price C} {z : ℂ} {s : Set ℂ}

@[expose] public def jet (P : ℂ → Price C) (z : ℂ) (X : C) : ℂ :=
  deriv (fun w => (P w).Z X) z

@[expose] public def Germ (P : ℂ → Price C) (z : ℂ) : Prop :=
  ∃ s ∈ 𝓝 z, HoloOn P s

@[expose] public def velocities (P : ℂ → Price C) (z : ℂ) : Set ℂ :=
  {v | ∃ X, 0 < (P z).mass X ∧ (P z).tangent (jet P z) X = (P z).mass X * v}

namespace Germ

variable (h : Germ P z)

include h

public lemma continuousAt : ContinuousAt P z := by
  obtain ⟨s,m,f⟩ := h
  exact f.continuousOn.continuousAt m

public lemma hasDeriv (X : C) : HasDerivAt (fun w => (P w).Z X) (jet P z X) z := by
  obtain ⟨s,m,f⟩ := h
  exact ((f.differentiableOn X).differentiableAt m).hasDerivAt

public lemma eventually : ∀ᶠ w in 𝓝 z, Germ P w := by
  obtain ⟨s,m,f⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr m] using fun w hw => ⟨_,hw,f⟩

public lemma diffJet (X : C) : DifferentiableAt ℂ (fun w => jet P w X) z :=
  ((Complex.analyticAt_iff_eventually_differentiableAt).mpr
    (h.eventually.mono (fun _ hw => (hw.hasDeriv X).differentiableAt))).deriv.differentiableAt

open Metric

public lemma jetBound : ∃ K > 0, ∀ᶠ w in 𝓝 z,
    ∀ X, ‖jet P w X‖ ≤ K * (P z).mass X := by
  obtain ⟨r,rp,rh⟩ := eventually_nhds_iff_ball.mp
    (h.eventually.and (h.continuousAt.tendsto.eventually
      ((P z).eventually_close (by norm_num : (0:ℝ) < 1/4))))
  refine ⟨1 / (r/2), by positivity, ?_⟩
  filter_upwards [ball_mem_nhds z (half_pos rp)] with w hw
  have sub : ball w (r/2) ⊆ ball z r := fun a ha => by
    rw [mem_ball] at *
    linarith [dist_triangle a w z]
  intro X
  rw [one_div, ← div_eq_inv_mul]
  apply Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun y hy => ((rh _ (sub hy)).1.hasDeriv X).differentiableAt.differentiableWithinAt)
    _ (half_pos rp)
  have dist {y} (hy : y ∈ ball w (r/2)) :
      dist ((P y).Z X) ((P z).Z X) ≤ 1/3 * (P z).mass X := by
    rw [dist_eq_norm_sub]
    exact (rh _ (sub hy)).2.quarter_error X
  intro y hy
  exact (dist_triangle_right ..).trans (by
    linarith [dist hy, dist (mem_ball_self (half_pos rp)), (P z).mass_nonneg X])

public lemma bddJet : (P z).BddCharge (jet P z) := by
  obtain ⟨_,kp,b⟩ := h.jetBound
  refine ⟨?_, _, kp.le, b.self_of_nhds⟩
  intro A X B t
  exact (h.hasDeriv X).unique (by
    simpa only [fun w => (P w).isCharge t] using! (h.hasDeriv A).add (h.hasDeriv B))

omit h in
public lemma uniform {q : ℂ → C → ℂ} {K ε : ℝ}
    (f : ∀ᶠ w in 𝓝 z, ∀ X, DifferentiableAt ℂ (fun y => q y X) w)
    (b : ∀ᶠ w in 𝓝 z, ∀ X, ‖q w X‖ ≤ K * (P z).mass X)
    (e : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ X, ‖q w X - q z X‖ ≤ ε * (P z).mass X := by
  obtain ⟨r,rp,g⟩ := eventually_nhds_iff_ball.mp (f.and b)
  have c : ContinuousAt (fun w => 2*K/r * dist w z) z := by fun_prop
  filter_upwards [ball_mem_nhds z rp, c.tendsto.eventually_le_const (by simpa using e)]
    with w hw le
  intro X
  calc
    _ ≤ 2*K*(P z).mass X/r * dist w z := by
      rw [← dist_eq_norm_sub]
      apply Complex.dist_le_div_mul_dist_of_mapsTo_ball
        (fun y hy => ((g _ hy).1 X).differentiableWithinAt) _ hw
      intro y hy
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (norm_sub_le ..).trans (by linarith [(g _ hy).2 X, b.self_of_nhds X])
    _ ≤ _ := (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right le ((P z).mass_nonneg X))

public lemma jetUniform {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ X, ‖jet P w X - jet P z X‖ ≤ ε * (P z).mass X := by
  obtain ⟨_,_,b⟩ := h.jetBound
  exact uniform (h.eventually.mono fun _ hw => hw.diffJet) b e

private lemma error {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ X,
      ‖(P w).Z X - (P z).Z X - (w-z) * jet P z X‖ ≤ ε * ‖w-z‖ * (P z).mass X := by
  obtain ⟨r,rp,g⟩ := eventually_nhds_iff_ball.mp (h.eventually.and (h.jetUniform e))
  filter_upwards [ball_mem_nhds z rp] with w hw
  intro X
  let f y := (P y).Z X - (y-z) * jet P z X
  have hf y (hy : y ∈ ball z r) : HasDerivAt f (jet P y X - jet P z X) y := by
    simpa only [one_mul] using! ((g _ hy).1.hasDeriv X).sub
      (((hasDerivAt_id' y).sub_const z).mul_const (jet P z X))
  rw [sub_right_comm, mul_right_comm, show (P z).Z X = f z by simp [f]]
  exact (convex_ball ..).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hf y hy).differentiableAt)
    (fun y hy => by rw [(hf y hy).deriv]; exact (g _ hy).2 X) (mem_ball_self rp) hw

public lemma hasDeriv_tangent (X : C) :
    HasDerivAt (fun w => (P z).tangent (P w).Z X) ((P z).tangent (jet P z) X) z := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε e
  obtain ⟨a,ap,le⟩ : ∃ a > 0, a * (P z).mass X ≤ ε := by
    have := (P z).mass_nonneg X
    refine ⟨ε / ((P z).mass X + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [h.error ap, h.continuousAt.tendsto.eventually
    ((P z).eventually_close zero_lt_one)] with w b c
  rw [smul_eq_mul, ← tangent_mul, ← c.bddCharge.tangent_sub (P z).bddCharge,
    ← (c.bddCharge.sub (P z).bddCharge).tangent_sub (h.bddJet.mul _)]
  refine (((c.bddCharge.sub (P z).bddCharge).sub
    (h.bddJet.mul (w-z))).norm_tangent_le b X).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)


omit h in
public lemma tangentVelocity {X : C} (m : 0 < (P z).mass X) :
    ∃ v ∈ velocities P z, (P z).tangent (jet P z) X = (P z).mass X * v := by
  refine ⟨(P z).tangent (jet P z) X / (P z).mass X, ?_⟩
  exact (fun e => ⟨⟨X,m,e⟩,e⟩) (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr m.ne')).symm

public lemma bddCombo (a b : ℂ) :
    (P z).BddCharge (fun X => a * (P z).Z X + b * jet P z X) :=
  ((P z).bddCharge.mul a).add (h.bddJet.mul b)

public lemma tangentCombo (a b : ℂ) (X : C) :
    (P z).tangent (fun Y => a * (P z).Z Y + b * jet P z Y) X =
      a * (P z).mass X + b * (P z).tangent (jet P z) X := by
  rw [((P z).bddCharge.mul a).tangent_add (h.bddJet.mul b), tangent_mul, tangent_mul, tangent_Z]

omit h in
private lemma tangent_iff {p : Price C} {W : C → ℂ} {K : ℝ} (b : p.BddCharge W) :
    (∀ X, ‖W X‖ ≤ K * p.mass X) ↔
      (∀ X, 0 < p.mass X → ‖p.tangent W X‖ ≤ K * p.mass X) := by
  refine ⟨fun g X _ => b.norm_tangent_le g X, ?_⟩
  intro g X
  obtain ⟨M,m,e⟩ := b.bound
  apply sub_nonpos.mp
  refine p.nonpos_of_narrow (fun X => ‖W X‖ - K * p.mass X) (2 * Real.pi * M)
    (fun a A Y B t => ?_) ?_ X
  · rw [b.charge t.ext, p.mass_split t]
    linarith [norm_add_le (W A) (W B)]
  intro d a Y dp _ y
  rcases (p.mass_nonneg Y).eq_or_lt with z|pos
  · have := e Y
    simpa [← z] using this
  have t := b.norm_tangent_sub_le m e dp.le ⟨p.high_ge y.1,y.2⟩
  have r := norm_sub_norm_le (ray (-a) * W Y) (p.tangent W Y)
  rw [norm_mul, norm_ray, norm_sub_rev] at r
  linarith [g Y pos]

public lemma disk {a b : ℂ} {K : ℝ} :
    (∀ X, ‖a * (P z).Z X + b * jet P z X‖ ≤ K * (P z).mass X) ↔
      ∀ v ∈ velocities P z, ‖a + b * v‖ ≤ K := by
  rw [tangent_iff (h.bddCombo a b)]
  simp only [h.tangentCombo]
  have u (X : C) (m : 0 < (P z).mass X) (v : ℂ)
      (e : (P z).tangent (jet P z) X = (P z).mass X * v) :
      ‖a * (P z).mass X + b * (P z).tangent (jet P z) X‖ ≤ K * (P z).mass X ↔
        ‖a + b*v‖ ≤ K := by
    rw [e, mul_comm _ v, ← mul_assoc, ← add_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg m.le, mul_le_mul_iff_of_pos_right m]
  refine ⟨fun f v ⟨X,m,e⟩ => (u X m v e).mp (f X m), fun f X m => ?_⟩
  obtain ⟨v,w,e⟩ := tangentVelocity m
  exact (u X m v e).mpr (f v w)

public lemma disk' {K : ℝ} :
    (∀ X, ‖jet P z X‖ ≤ K * (P z).mass X) ↔
      ∀ v ∈ velocities P z, ‖v‖ ≤ K := by
  simpa using h.disk (a := 0) (b := 1) (K := K)

end Germ
end OAI.NumberTheory.Langlands.Price
