module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SLens
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import Mathlib.Analysis.Complex.AbsMax

/-!
# A tilted maximum principle for a finite atlas

An approximate descent condition after multiplying by an explicit
holomorphic weight is enough; assume this multiplication also renders
values very small deep in the cusps. A strictly subharmonic tilt sets a
precision needed (exponential in the depth where values become small).
At the outside boundary, the tilt would be problematic, but there is
a common high vanishing order.

No contour deformations, and the only chart comparisons used are where
the values are defined at the same point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Curves Filter Metric PowerSeries
open Real (exp)
open scoped ComplexConjugate

section Scalar

variable {f : ℂ → ℂ} {z w : ℂ} {r M : ℝ}

lemma hol_bound (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    (h : ∀ v ∈ sphere z r, ‖f v‖ ≤ M)
    (hw : dist w z ≤ r) : ‖f w‖ ≤ M :=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.differentiableOn.diffContOnCl_ball .rfl)
    (fun v hv => h v (frontier_ball_subset_sphere hv))
    (by rw [closure_ball _ hr.ne']; exact hw)

lemma hol_schwarz (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    {n : ℕ} (hn : ∀ j < n, coeff j (taylorSeries z f) = 0)
    (h : ∀ v ∈ sphere z r, ‖f v‖ ≤ M)
    (hw : dist w z ≤ r) :
    ‖f w‖ ≤ (dist w z / r)^n * M := by
  classical
  have ha := hf _ (mem_closedBall_self hr.le)
  obtain ⟨g,hg,he⟩ := (natCast_le_analyticOrderAt ha).mp
    ((natCast_le_analyticOrderAt_iff_coeff_taylorSeries ha n).mpr hn)
  let q v := if v = z then g v else f v / (v-z)^n
  have hq v : ‖f v‖ = dist v z ^ n * ‖q v‖ := by
    rw [dist_eq_norm, ← norm_pow, ← norm_mul]
    congr 1
    by_cases hv : v = z
    · subst v
      simpa [q] using he.self_of_nhds
    rw [show q v = _ from ite_eq_right hv, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hv))]
  rw [hq, div_pow, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (hol_bound hr ?_ ?_ hw) (by positivity)
  · intro v hv
    by_cases hz : v = z
    · subst v
      refine hg.congr ?_
      filter_upwards [he] with u hu
      dsimp [q]
      split
      · rfl
      · rename_i hne
        rw [hu, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]
    · have ha' : AnalyticAt ℂ (fun u => f u / (u-z)^n) v :=
        (hf v hv).div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _ (sub_ne_zero.mpr hz))
      exact ha'.congr ((eventually_ne_nhds hz).mono fun _ hne => (ite_eq_right hne).symm)
  · intro v hv
    specialize h v hv
    rwa [hq, mem_sphere.mp hv, ← le_div_iff₀' (by positivity)] at h

lemma tilt (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall z r))
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall z r))
    (h : ∀ v ∈ sphere z r, exp (‖g v‖^2) * ‖f v‖ ≤ M)
    {d : ℝ} (hd : 0 ≤ d) (hs : ∀ v ∈ sphere z r, d ≤ dist (g v) (g z)) :
    (1 + d^2) * (exp (‖g z‖^2) * ‖f z‖) ≤ M := by
  let a := g z
  let q v := Complex.exp (2 * conj a * g v - (‖a‖^2:ℝ)) * f v
  have hq v : exp (‖g v‖^2) * ‖f v‖ = exp (dist (g v) a ^ 2) * ‖q v‖ := by
    unfold q
    rw [norm_mul, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
    congr 2
    simp [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hp : 0 < 1 + d^2 := by positivity
  rw [hq, show dist (g z) a = 0 from dist_self _, zero_pow (by decide), Real.exp_zero,
    one_mul, ← le_div_iff₀' hp]
  refine hol_bound (z := z) hr (fun v hv => ?_) (fun v hv => ?_) (by simpa using hr.le)
  · exact (((analyticAt_const.mul (hg v hv)).sub analyticAt_const).cexp).mul (hf v hv)
  · specialize h v hv
    rw [hq] at h
    rw [le_div_iff₀' hp]
    exact (mul_le_mul_of_nonneg_right
      ((add_comm ..).le.trans ((Real.add_one_le_exp _).trans
        (Real.exp_le_exp.mpr (pow_le_pow_left₀ hd (hs v hv) 2)))) (norm_nonneg _)).trans h

end Scalar

namespace Lens

variable {A : Finset ℂ} {x : U A} (l : Lens x)

/-- Decay factor. -/
def poly (w : ℂ) : ℂ := ∏ b ∈ l.poles, (w-b)

def weight (n a : ℕ) (w : ℂ) : ℂ := w ^ n * l.poly w ^ a

lemma analytic_weight (n a : ℕ) (w) : AnalyticAt ℂ (l.weight n a) w := by
  have hp : AnalyticAt ℂ l.poly w :=
    Finset.analyticAt_fun_prod _ (fun _ _ => analyticAt_id.sub analyticAt_const)
  exact (analyticAt_id.pow _).mul (hp.pow _)

lemma poly_small {w} (hw : ‖w‖ ≤ 3/4) : ‖l.poly w‖ ≤ 1 := by
  rw [poly, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun b hb => by linarith [l.pole_small hb, norm_sub_le w b])

lemma poly_decay (c : l.Chart) {u} (hu : 0 ≤ Complex.re u)
    (hc : c.center ∈ l.poles) : ‖l.poly (c.map u)‖ ≤ exp (-u.re) := by
  classical
  rw [poly, norm_prod, ← Finset.mul_prod_erase _ _ hc, ← dist_eq_norm, c.dist_map]
  refine (mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun b hb => ?_))).trans (Real.exp_le_exp.mpr
      (by linarith [c.large]))
  linarith [c.norm hu, l.pole_small (Finset.mem_of_mem_erase hb), norm_sub_le (c.map u) b]

lemma weight_small (n a : ℕ) {w} (hw : ‖w‖ ≤ 3/4) : ‖l.weight n a w‖ ≤ ‖w‖^n := by
  rw [weight, norm_mul, norm_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (l.poly_small hw))

lemma weight_circle (n a : ℕ) {w} (hw : ‖w‖ = 1/4) :
    (4^n * 8^(l.poles.card*a) : ℝ)⁻¹ ≤ ‖l.weight n a w‖ := by
  rw [weight, norm_mul, norm_pow, norm_pow, hw, mul_inv, pow_mul, ← inv_pow,
    ← inv_pow, ← inv_pow, one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [poly, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun b hb => by linarith [l.pole_small hb, norm_sub_norm_le w b])

def cost (n a : ℕ) : ℝ := 4^n * 8^(l.poles.card*a)

lemma cost_pos (n a) : 0 < l.cost n a := by unfold cost; positivity

def extra (a : ℕ) : ℕ := 4 * (l.poles.card * a + 1)

/-- Data for the maximum principle.

* `F` are functions of original z, near the original center.
* `f` are chart functions including weight, arguments log coordinates.
* Errors and deep cutoff `ε`, depth `Y`.
-/
structure Patch {I : Type} (s : Finset l.Chart) (Y ε : ℝ) (n a : ℕ)
    (F : ℂ → I → ℂ) (f : l.Chart → ℂ → I → ℂ) : Prop where
  cover : l.Covers s
  large : 10 ≤ Y
  pos : 0 ≤ ε
  price : ∀ c ∈ s, c.fee ≤ Y
  center (i) : AnalyticOnNhd ℂ (fun z => F z i) (closedBall x (4*l.r))
  low (i) : ∀ j < n + l.extra a, coeff j (taylorSeries x (fun z => F z i)) = 0
  hol : ∀ c ∈ s, ∀ u, c.Window u → ∀ i, AnalyticAt ℂ (fun v => f c v i) u
  bounded : ∃ M : ℝ, ∀ c ∈ s, ∀ u, c.Window u → ∀ i, ‖f c u i‖ ≤ M
  deep : ∀ c ∈ s, ∀ u, c.Window u → Y ≤ u.re → ∀ i, ‖f c u i‖ ≤ ε
  merge : ∀ c ∈ s, ∀ d ∈ s, ∀ u v, c.Window u → d.Window v → c.map u = d.map v →
    ∀ i, ∃ j, ‖f c u i‖ ≤ ‖f d v j‖ + ε
  outer : ∀ c ∈ s, ∀ u, c.Window u → 1/4 ≤ ‖c.map u‖ →
    ∀ i, f c u i = l.weight n a (c.map u) * F (l.z (c.map u)) i

namespace Patch

variable {l} {I : Type} {s : Finset l.Chart} {Y ε : ℝ} {n a : ℕ}
    {F : ℂ → I → ℂ} {f : l.Chart → ℂ → I → ℂ}

def Bound (s : Finset l.Chart) (f : l.Chart → ℂ → I → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ c ∈ s, ∀ u, c.Window u → ∀ i,
    exp (‖c.map u‖^2) * ‖f c u i‖ ≤ M

private lemma factor {c : l.Chart} {u : ℂ} (hu : c.Window u) :
    exp (‖c.map u‖^2) ≤ 3 := by
  rw [← inv_le_inv₀ (by norm_num) (Real.exp_pos _), ← Real.exp_neg]
  nlinarith [Real.add_one_le_exp (-(‖c.map u‖^2)), c.norm hu.nonneg, norm_nonneg (c.map u)]

variable (h : l.Patch s Y ε n a F f)
include h

private lemma best : ∃ M, Bound s f M ∧ ∀ B, Bound s f B → M ≤ B := by
  let S := {M | Bound s f M}
  have hn : S.Nonempty := by
    obtain ⟨k,hk⟩ := h.bounded
    exact ⟨max 0 (3*k), le_max_left .., fun c hc u hu i =>
      (mul_le_mul (factor hu) (hk c hc u hu i) (norm_nonneg _) (by norm_num)).trans
        (le_max_right ..)⟩
  have hn' : 0 ∈ lowerBounds S := fun _ h => h.1
  exact ⟨sInf S, ⟨le_csInf hn (fun _ h => h.1),
    fun c hc u hu i => le_csInf hn (fun _ h => h.2 c hc u hu i)⟩,
    fun _ h => csInf_le ⟨_,hn'⟩ h⟩

variable {M : ℝ} (hm : Bound s f M)
include hm

private lemma circle (i : I) : ∀ z ∈ sphere (x:ℂ) (4*l.r),
    ‖F z i‖ ≤ l.cost n a * M := by
  intro z hz
  have hd : ‖l.inv z‖ = 1/4 := by
    rw [l.norm_inv, mem_sphere.mp hz]
    have := l.pos
    field_simp
  have hp : l.inv z ∉ l.poles := fun hp => by linarith [l.pole_small hp]
  obtain ⟨c,hc,u,he,hu⟩ := h.cover (l.inv z) (by linarith) hp
  have hc' := hu u (mem_closedBall_self (by norm_num))
  have hf : ‖f c u i‖ ≤ M :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sq_nonneg _))).trans
      (hm.2 c hc u hc' i)
  rw [h.outer c hc u hc' (by rw [he, hd]) i, he, l.z_inv, norm_mul] at hf
  rw [← inv_mul_le_iff₀ (l.cost_pos n a)]
  exact (mul_le_mul_of_nonneg_right (l.weight_circle n a hd) (norm_nonneg _)).trans hf

private lemma outside (c) (hc : c ∈ s) (u) (hu : c.Window u) (i)
    (hw : 1/2 ≤ ‖c.map u‖) :
    ‖f c u i‖ ≤ (1/16)*M := by
  rw [h.outer c hc u hu (by linarith) i, norm_mul]
  have hp : 0 < ‖c.map u‖ := by linarith
  let r := dist (l.z (c.map u)) x / (4*l.r)
  have he : ‖c.map u‖ * r * 4 = 1 := by
    unfold r; rw [l.dist_z]
    have := l.pos
    field_simp
  have hpos : 0 ≤ r := by unfold r; have := l.pos; positivity
  have hr : r ≤ 1/2 := by nlinarith
  have hR : 0 < 4 * l.r := by linarith [l.pos]
  apply le_trans (mul_le_mul (l.weight_small n a (c.norm hu.nonneg))
    (hol_schwarz hR (h.center i) (h.low i) (circle h hm i)
      ((div_le_one hR).mp (hr.trans (by norm_num))))
    (norm_nonneg _) (by positivity))
  change ‖c.map u‖^n * (r^(n+l.extra a) * _) ≤ _
  simp only [pow_add, cost]
  calc
    _ = (‖c.map u‖ * r * 4)^n * (r^l.extra a * 8^(l.poles.card*a)) * M := by
      rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by
      rw [he, one_pow, one_mul]
      apply mul_le_mul_of_nonneg_right _ hm.1
      apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos hr _) (by positivity))
      rw [extra, pow_mul, pow_succ', mul_assoc, ← mul_pow]
      apply le_trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num)))
      norm_num

private lemma margin (c) (hc : c ∈ s) (u)
    (hu : ∀ v ∈ closedBall u (1/4), c.Window v) (i) :
    (1 + exp (-6*Y)) * (exp (‖c.map u‖^2) * ‖f c u i‖) ≤ M + 6*ε := by
  have hy := h.large
  have he := h.pos
  have hu' := hu u (mem_closedBall_self (by norm_num))
  rcases le_total Y u.re with hdeep|hs
  · calc
      _ ≤ (1 + 1 : ℝ) * (3 * ε) := by
        gcongr
        · exact Real.exp_le_one_iff.mpr (by linarith)
        · exact factor hu'
        · exact h.deep c hc u hu' hdeep i
      _ ≤ _ := by linarith [hm.1]
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [show -6*Y = (2:ℕ)*(-3*Y) by push_cast; ring, Real.exp_nat_mul]
    refine tilt (by norm_num) (fun v hv => h.hol c hc v (hu v hv) i)
      (fun v _ => c.analytic v) (fun v hv => hm.2 c hc v (hu v (sphere_subset_closedBall hv)) i)
      (by positivity) ?_
    intro v hv
    rw [dist_comm]
    apply le_trans _ (c.separated (mem_sphere'.mp hv))
    apply le_trans (Real.exp_le_exp.mpr
      (show -3*Y ≤ -(c.fee+u.re)-Y by linarith [h.price c hc]))
    rw [Real.exp_sub, div_eq_mul_inv]
    gcongr
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp Y])

private lemma improve :
    Bound s f ((M + 12*ε)/(1 + exp (-6*Y))) := by
  have hm' := hm.1
  have he := h.pos
  have hd : 1 + exp (-6*Y) ≤ 2 := by
    linarith [Real.exp_le_one_iff.mpr (show -6*Y ≤ 0 by linarith [h.large])]
  refine ⟨by positivity, fun c hc u hu i => ?_⟩
  rw [le_div_iff₀' (by positivity)]
  rcases le_total (1/2) ‖c.map u‖ with ho|hi
  · calc
      _ ≤ (2:ℝ) * (3 * ((1/16)*M)) := by
        gcongr
        · exact factor hu
        · exact outside h hm c hc u hu i ho
      _ ≤ _ := by linarith
  · obtain ⟨d,hc',v,hv,hv'⟩ := h.cover _ hi (c.safe hu.nonneg)
    obtain ⟨j,hj⟩ := h.merge c hc d hc' u v hu (hv' v (mem_closedBall_self (by norm_num)))
      hv.symm i
    calc
      _ ≤ (1 + exp (-6*Y)) * (exp (‖c.map u‖^2) * (‖f d v j‖ + ε)) := by gcongr
      _ ≤ (M + 6*ε) + 2 * (3 * ε) := by
        rw [mul_add, mul_add]
        apply add_le_add
        · rw [← hv]
          exact margin h hm d hc' v hv' j
        gcongr
        exact factor hu
      _ ≤ _ := by linarith

omit hm in
/-- Smallness of jets by tilted maximum. -/
lemma estimate {d : ℝ} (hd : 0 ≤ d) (hl : exp (-d) ≤ l.r)
    (he : ε ≤ exp (-(100+2*d)*Y))
    (hn : n ≤ Y) (ha : (l.poles.card*a : ℕ) ≤ Y)
    (i) (j : ℕ) (hj : j ≤ 2*Y) :
    ‖coeff j (taylorSeries x (fun z => F z i))‖ ≤ exp (-Y) := by
  obtain ⟨b,hb,hbest⟩ := best h
  have hb0 := hb.1
  have hi := hbest _ (improve h hb)
  rw [le_div_iff₀' (by positivity)] at hi
  have hy := h.large
  have hb' : b ≤ exp (-(90+2*d)*Y) := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-6*Y))
    apply le_trans (show _ ≤ 12*ε by linarith)
    apply (mul_le_mul (show (12:ℝ) ≤ exp (4*Y) by
      linarith [Real.add_one_le_exp (4*Y)]) he h.pos (by positivity)).trans
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith
  have hc : l.cost n a ≤ exp (12*Y) := by
    calc
      _ ≤ exp 4 ^ n * exp 8 ^ (l.poles.card*a) := by
        unfold cost; gcongr
        · linarith [Real.add_one_le_exp 4]
        · linarith [Real.add_one_le_exp 8]
      _ ≤ _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.exp_le_exp]; linarith
  have hr : 0 < 4*l.r := by linarith [l.pos]
  apply (norm_coeff_taylorSeries_le hr
    ((h.center i).differentiableOn.diffContOnCl_ball .rfl) (circle h hb i) j).trans
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul hc hb' hb0 (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos (-d)).le
    (by linarith [l.pos]) j) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

end Patch
end Lens
end OAI.NumberTheory.Transcendence.Exponential.RR.S
