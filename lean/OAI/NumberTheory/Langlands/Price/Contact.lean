module

public import OAI.NumberTheory.Langlands.Price.Fly
public import OAI.NumberTheory.Langlands.Price.Expansion
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Interior contact estimate

For a price family, suppose a varying charge Q of norm ≤ mass,
with derivative of central charge a linear combination of these
two charges. On an interior disk where coefficients are bounded,
a near-contact object at the center (both charges near mass)
has small residual Q minus a unit times central charge throughout,
if this residual is polynomial.

The proof controls the dispersion on a small fixed disk via covariance;
then the residual via Borel-Carathéodory. An error (radius times prior
bound) is absorbed.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Price

open Filter Set Metric Topology
open scoped ComplexConjugate

variable {C : TriCat.{0}} {P : ℂ → Price C} {z : ℂ} {K : ℝ}

/-- The derivative costs at most K times these two unit charges. -/
public structure Driven (P : ℂ → Price C) (z : ℂ) (K : ℝ) (W : C → ℂ) : Prop where
  germ : Germ P z
  charge : IsCharge W
  unit (X) : ‖W X‖ ≤ (P z).mass X
  combination : ∃ a b : ℂ, ‖a‖ ≤ K ∧ ‖b‖ ≤ K ∧
    jet P z = fun X => a * (P z).Z X + b * W X

namespace Driven

variable {W : C → ℂ} (h : Driven P z K W)

include h

lemma velocity : ∀ v ∈ velocities P z, ‖v‖ ≤ 2*K := by
  obtain ⟨a,b,A,B,e⟩ := h.combination
  apply h.germ.disk'.mp
  intro X
  rw [e,two_mul,add_mul]
  apply norm_add_le_of_le <;> rw [norm_mul]
  · exact mul_le_mul A ((P z).norm_Z_le_mass X) (norm_nonneg _) ((norm_nonneg _).trans A)
  · exact mul_le_mul B (h.unit X) (norm_nonneg _) ((norm_nonneg _).trans B)

omit h in
def cov (p : Price C) (Y : C → ℂ) (X : C) : ℂ :=
  p.mass X * p.tangent Y X - conj (p.Z X) * Y X

lemma covariance_bound {u : ℂ} (un : ‖u‖ = 1) (X : C) :
    ‖cov (P z) (jet P z) X‖ ≤
      K * (2 * (P z).dispersion X + (P z).mass X * ‖W X - u * (P z).Z X‖) := by
  obtain ⟨a,b,A,B,e⟩ := h.combination
  have kp := (norm_nonneg _).trans A
  have m := (P z).mass_nonneg X
  have bw : (P z).BddCharge W := ⟨h.charge,1,zero_le_one,by simpa using h.unit⟩
  have lin : cov (P z) (jet P z) X = a * (P z).dispersion X + b * cov (P z) W X := by
    unfold cov dispersion
    rw [e,((P z).bddCharge.mul a).tangent_add (bw.mul b),tangent_mul,tangent_mul,tangent_Z,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have budget : ‖cov (P z) W X‖ ≤
      (P z).dispersion X + (P z).mass X * ‖W X - u * (P z).Z X‖ := by
    have t := unit_covariance h.charge h.unit X
    have s := norm_sub_norm_le (u * (P z).Z X) (W X)
    rw [norm_mul, un, one_mul, norm_sub_rev] at s
    have v := mul_le_mul s (add_le_add ((P z).norm_Z_le_mass X) (h.unit X))
      (by positivity) (norm_nonneg _)
    unfold dispersion cov
    unfold dispersion at t
    linarith only [v,t]
  rw [lin,two_mul, add_assoc, mul_add]
  apply norm_add_le_of_le <;> rw [norm_mul]
  · rw [Complex.norm_real,Real.norm_of_nonneg ((P z).dispersion_nonneg X)]
    exact mul_le_mul_of_nonneg_right A ((P z).dispersion_nonneg X)
  · exact mul_le_mul B budget (norm_nonneg _) kp


omit h in
lemma disp_subjet {u : ℝ → ℂ} {t : ℝ} {v : ℂ} (du : HasDerivAt u v t)
    (g : Germ P (u t)) (X : C) :
    Subjet (fun s => (P (u s)).dispersion X) t (2 * (v * cov (P (u t)) (jet P (u t)) X).re) := by
  have i (a b : ℂ) : inner ℝ a b = (b * conj a).re := by rfl
  have m := (P (u t)).mass_nonneg X
  refine ⟨fun s => ‖(P (u t)).tangent (P (u s)).Z X‖^2 - ‖(P (u s)).Z X‖^2,
    by simp [tangent_Z,dispersion], ?_, ?_⟩
  · filter_upwards [(g.continuousAt.comp du.continuousAt).tendsto.eventually
      ((P (u t)).eventually_close (by norm_num : (0:ℝ) < 1/4))]
      using fun s c => sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (c.tangent_norm X) 2) le_rfl
  have d := ((g.hasDeriv_tangent X).scomp t du).norm_sq.sub (((g.hasDeriv X).scomp t du).norm_sq)
  rw [i,i, ← mul_sub, ← Complex.sub_re, Function.comp_apply, Function.comp_apply,
    tangent_Z, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
    mul_right_comm v, mul_assoc v, mul_right_comm v (jet ..), mul_assoc v (conj _), ← mul_sub] at d
  exact d


omit h in
lemma step {w : ℂ} {B : ℝ} (X : C) (f : ∀ a ∈ segment ℝ z w, Germ P a)
    (bound : ∀ a ∈ segment ℝ z w, ‖cov (P a) (jet P a) X‖ ≤ B) :
    (P w).dispersion X ≤ (P z).dispersion X + 2 * dist w z * B := by
  let u : ℝ → ℂ := AffineMap.lineMap z w
  let g t := (P (u t)).dispersion X - 2 * dist w z * B * t
  suffices g 1 ≤ g 0 by simpa [g,u,sub_le_iff_le_add] using this
  have h := flight_line f
  have c := h.continuousOn
  apply Subjet.decreasing zero_le_one
  · unfold g dispersion u
    exact ((((continuous_mass X).comp_continuousOn c).pow 2).sub
      ((((continuous_Z X).comp_continuousOn c).norm).pow 2)).sub (by fun_prop)
  intro t i
  refine ⟨_, (disp_subjet (h.der _ i) (h.germ _ i) X).sub
    ((hasDerivAt_id' t).const_mul (2 * dist w z * B)), ?_⟩
  rw [mul_one, sub_nonpos, dist_eq_norm_sub, mul_assoc]
  gcongr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (bound _ (lineMap_mem_segment _ _ _ i)) (norm_nonneg _)

end Driven

namespace Touch

open Polynomial Expansion


variable {p : ℂ[X]} {D : ℕ} {r M : ℝ}

private lemma real_estimate {c : ℂ} (d : p.natDegree ≤ D)
    (rp : 0 < r) (mp : 0 < M) (small : ‖c * p.eval z‖ ≤ M)
    (re : ∀ w ∈ closedBall z r, (c * p.eval w).re ≤ M) :
    ∀ w ∈ closedBall z r, ‖c‖ * ‖p.eval w‖ ≤ Expansion.cost D 2 * (5*M) := by
  have diff : Differentiable ℂ (fun a => c * p.eval (a+z)) :=
    (p.differentiable.comp (differentiable_id.add_const z)).const_mul c
  have half : ∀ w ∈ closedBall z (r/2), ‖(Polynomial.C c * p).eval w‖ ≤ 5*M := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub] at hw
    have v := Complex.borelCaratheodory mp diff.differentiableOn (fun a ha => re _ (by
      simpa [mem_closedBall,dist_eq_norm_sub] using (mem_ball.mp ha).le))
      rp (z := w-z) (by rw [mem_ball,dist_zero_right]; linarith)
    simp only [sub_add_cancel,zero_add] at v
    rw [eval_mul, eval_C]
    refine v.trans ?_
    rw [← add_div, div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hw mp.le,
      mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ r + ‖w-z‖)]
  intro w hw
  simpa using dilate (D := D) (by compute_degree!) (half_pos rp) half w
    (R := 2) (by linarith [mem_closedBall.mp hw])

private lemma absorb {c : ℂ} {e : ℝ} {s : ℂ → ℝ}
    (d : p.natDegree ≤ D) (rp : 0 < r) (mp : 0 < M)
    (small : ‖c * p.eval z‖ ≤ M)
    (ct : ContinuousOn s (closedBall z r)) (pos : ∀ w, 0 ≤ s w)
    (ep : 0 ≤ e) (es : 32 * Expansion.cost D 2 * e ≤ 1)
    (h : ∀ T, (∀ w ∈ closedBall z r, s w + ‖c‖ * ‖p.eval w‖ ≤ T) →
      ∀ w ∈ closedBall z r,
        s w ≤ M + e*T ∧ (c * p.eval w).re ≤ s w + e*T) :
    ∀ w ∈ closedBall z r, ‖c‖ * ‖p.eval w‖ ≤ 12 * Expansion.cost D 2 * M := by
  obtain ⟨a,i,b⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, mem_closedBall_self rp.le⟩
    (ct.add (continuousOn_const (c := ‖c‖) |>.mul p.differentiable.continuous.norm.continuousOn))
  let T := s a + ‖c‖ * ‖p.eval a‖
  have tp : 0 ≤ T := add_nonneg (pos _) (by positivity)
  have v := h T (fun _ j => b j)
  have rle := real_estimate d rp (by positivity : 0 < M + 2*e*T)
    (small.trans (le_add_of_nonneg_right (by positivity)))
    (fun w j => by linarith only [(v w j).1,(v w j).2]) a i
  have g := cost_ge D 2

  have t : T ≤ (M + e*T) + Expansion.cost D 2 * (5*(M + 2*e*T)) :=
    add_le_add (v a i).1 rle
  intro w j
  refine ((le_add_of_nonneg_left (pos w)).trans (show _ ≤ T from b j)).trans ?_
  linarith only [t,tp, mul_le_mul_of_nonneg_right g (mul_nonneg ep tp),
    mul_le_mul_of_nonneg_right g mp.le, mul_le_mul_of_nonneg_right es tp]

private lemma re_bound {z w g h : ℂ} {m : ℝ}
    (eq : h = g - w) (b : ‖g‖ ≤ m) (u : ‖w‖ ≤ m) :
    (conj z * h).re ≤ m^2 - ‖w‖^2 + ‖w-z‖ * ‖h‖ := by
  rw [show conj z * h = conj w * h + conj (z-w) * h by rw [map_sub]; ring,Complex.add_re]
  apply add_le_add
  · rw [eq,mul_sub,Complex.conj_mul',Complex.sub_re,← Complex.ofReal_pow,
      Complex.ofReal_re]
    refine sub_le_sub ((Complex.re_le_norm _).trans ?_) le_rfl
    rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul u b (norm_nonneg _) ((norm_nonneg _).trans b)
  · simpa only [norm_mul,Complex.norm_conj,norm_sub_rev z] using Complex.re_le_norm (conj (z-w) * h)

/-- Coefficient control of the residual in terms of center gaps. The
center gap for Q here is expressed as the residual norm itself. -/
public lemma estimate (D : ℕ) (K : ℝ) (kp : 0 < K) :
    ∃ B > 0, ∀ {C : TriCat.{0}} {P : ℂ → Price C} {W : ℂ → C → ℂ} {z},
      ‖z‖ ≤ 1 →
      (∀ w ∈ closedBall z (1/16), Driven P w K (W w)) →
      ∀ {u : ℂ} {X : C} {p : ℂ[X]} {δ : ℝ},
        ‖u‖ = 1 → p.natDegree ≤ D →
        (∀ w ∈ closedBall z (1/16), p.eval w = W w X - u * (P w).Z X) →
        0 < (P z).mass X → (P z).mass X ≤ 2 * ‖(P z).Z X‖ →
        0 < δ → (P z).mass X - ‖(P z).Z X‖ ≤ δ → ‖p.eval z‖ ≤ δ →
        ∀ k, ‖p.coeff k‖ ≤ B*δ := by
  have gp := cost_pos D 2
  obtain ⟨e,ep,es⟩ := exists_between
    (show 0 < 1 / (32 * Expansion.cost D 2) by positivity)
  rw [lt_div_iff₀' (by positivity)] at es
  have ee : e ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right (cost_ge D 2) ep.le]

  obtain ⟨r,rp,rs,rb,re⟩ : ∃ r > 0, r ≤ 1/16 ∧ 8*K*r ≤ e ∧ Real.exp (2*K*r) ≤ 1+e/2 := by
    have : ∀ᶠ r in 𝓝 (0:ℝ), r ≤ 1/16 ∧ 8*K*r ≤ e ∧ Real.exp (2*K*r) ≤ 1+e/2 := by
      apply Eventually.and (eventually_le_nhds (by norm_num))
      have c : ContinuousAt (fun r => 8*K*r) 0 := by fun_prop
      have c2 : ContinuousAt (fun r => Real.exp (2*K*r)) 0 := by fun_prop
      exact (c.tendsto.eventually_le_const (by simpa)).and (c2.tendsto.eventually_le_const (by simpa))
    exact (eventually_mem_nhdsWithin.and (this.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have g' := cost_pos D (2/r)
  refine ⟨Expansion.cost D (2/r) * (48 * Expansion.cost D 2), by positivity, ?_⟩
  intro C P W z uz f u X p δ un d ev m pure dp gap sm k
  let c := conj (u * (P z).Z X)
  have cn : ‖c‖ = ‖(P z).Z X‖ := by simp [c,un]
  have cm : ‖c‖ ≤ (P z).mass X := cn.le.trans ((P z).norm_Z_le_mass X)
  rw [← cn] at pure
  let M := 2 * (P z).mass X * δ
  have md : (P z).dispersion X ≤ M := by
    rw [dispersion,sq_sub_sq]
    exact mul_le_mul (by linarith) gap (sub_nonneg.mpr (by rwa [← cn])) (by positivity)
  suffices v : ∀ w ∈ closedBall z r, ‖c‖ * ‖p.eval w‖ ≤ 12 * Expansion.cost D 2 * M by

    rw [mul_assoc]
    apply disk_coeff d rp uz
    intro w i
    apply le_of_mul_le_mul_left _ m
    unfold M at v
    linarith only [v w i,mul_le_mul_of_nonneg_right pure (norm_nonneg (p.eval w))]
  have sub := closedBall_subset_closedBall (x := z) rs
  have ct : ContinuousOn P (closedBall z r) := fun w i =>
    (f w (sub i)).germ.continuousAt.continuousWithinAt
  have path {w} (i : w ∈ closedBall z r) : segment ℝ z w ⊆ closedBall z r :=
    (convex_closedBall ..).segment_subset (mem_closedBall_self rp.le) i
  have close {w} (i : w ∈ closedBall z r) : (P z).Close (P w) (2*K*r) :=
    (close_line (fun _ j => (f _ (sub (path i j))).germ) (by positivity)
      (fun _ j => (f _ (sub (path i j))).velocity)).mono
        (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm_sub]) (by positivity))
  refine absorb (s := fun w => (P w).dispersion X) d rp (by unfold M; positivity) ?_ ?_
    (fun w => (P w).dispersion_nonneg X) ep.le es.le ?_
  · rw [norm_mul]; exact mul_le_mul (by linarith) sm (norm_nonneg _) (by positivity)
  · exact (((continuous_mass X).comp_continuousOn ct).pow 2).sub
      (((continuous_Z X).comp_continuousOn ct).norm.pow 2)
  intro T b w i
  have nm : ‖c‖ * ‖p.eval w‖ ≤ T := (le_add_of_nonneg_left ((P w).dispersion_nonneg X)).trans
    (b w i)
  have tp := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans nm
  constructor
  · have bd a (j : a ∈ closedBall z r) :
        ‖Driven.cov (P a) (jet P a) X‖ ≤ K * (4*T) := by
      have ma : (P a).mass X ≤ 4 * ‖c‖ :=
        ((close j).mass X).trans ((mul_le_mul_of_nonneg_right
          (re.trans (show _ ≤ 2 by linarith)) m.le).trans (by linarith))
      refine ((f a (sub j)).covariance_bound un X).trans
        (mul_le_mul_of_nonneg_left ?_ kp.le)
      rw [← ev a (sub j)]
      linarith only [b a j,(P a).dispersion_nonneg X,
        mul_le_mul_of_nonneg_right ma (norm_nonneg (p.eval a))]
    refine (Driven.step X (fun _ j => (f _ (sub (path i j))).germ)
      (fun _ j => bd _ (path i j))).trans (add_le_add md ?_)
    linarith only [mul_le_mul_of_nonneg_right rb tp,
      mul_le_mul_of_nonneg_right (mem_closedBall.mp i) (mul_nonneg kp.le tp)]
  · have zd : ‖(P w).Z X - (P z).Z X‖ ≤ e * ‖c‖ := by
      refine ((close i).error X).trans ?_
      linarith only [mul_le_mul_of_nonneg_left pure ep.le, mul_le_mul_of_nonneg_right re m.le]
    refine (re_bound (ev w (sub i)) ((f w (sub i)).unit X)
      (by rw [norm_mul,un,one_mul]; exact (P w).norm_Z_le_mass X)).trans ?_
    rw [← mul_sub,norm_mul,norm_mul,un,one_mul,one_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right zd (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left nm ep.le))

end Touch
end OAI.NumberTheory.Langlands.Price
