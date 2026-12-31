module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Lift.Tiny
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.PriceCuts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# One-step estimates for collapse

CR is a finite-difference comparison between prices at three points of a
complex line. The horizontal step gives control on how much mass can grow
along the vertical step. Two cases:

* If phases tighten up in the horizontal direction for sufficiently tiny
  kills, vertical mass grows by only `1 + O(τ²)` on tiny kills.
* If the horizontal step corresponds to a twist with an effective section,
  the vertical mass of the **image** (roughly, in a heart) plus a large
  fraction of the mass of the **kernel** is at most `1 + O(τ²)` times
  the original mass.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
open Filter Topology
open scoped NNRat
variable {C : TriCat} {P H Q : Price C} {X : C} {a τ : ℝ}

/-- A discrete Cauchy-Riemann estimate (and the accompanying phase
and charge control). -/
public structure CR (P H Q : Price C) (τ : ℝ) : Prop where
  pos : 0 < τ
  small : τ ≤ 1/1000
  horizontal : P.Disp H τ
  vertical : P.Disp Q τ
  err (X : C) : ‖Q.Z X - P.Z X‖ ≤ τ * P.mass X
  cr (X : C) : ‖Q.Z X - P.Z X - Complex.I * (H.Z X - P.Z X)‖ ≤ τ^2 * P.mass X

namespace CR

private lemma near_im {t : ℝ} (tn : 0 ≤ t) (ts : t ≤ 1/1000)
    (x : P.Ioc a (a+2*t) X) :
    turnIm a (P.Z X) ≤ 8*t * P.mass X := by
  have w : Real.pi*(2*t) ≤ Real.pi/2 := by
    rw [div_eq_mul_one_div]
    gcongr
    linarith
  rw [turnIm_change a (a+2*t), add_sub_cancel_left]
  refine (add_le_of_nonpos_left ?_).trans ?_
  · exact mul_nonpos_of_nonneg_of_nonpos
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (le_trans (neg_nonpos.mpr (by positivity)) (by positivity)) w)
      (P.turnIm_nonpos ⟨P.high_mono x.1 (by linarith), x.2⟩)
  · have h := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (w.trans (by
      linarith [Real.pi_pos]))
    have h' : Real.pi*(2*t) ≤ 8*t := by
      linear_combination 2*t*Real.pi_le_four
    exact mul_le_mul_of_nonneg_left (P.turnRe_le_mass ..) h |>.trans
      (mul_le_mul_of_nonneg_right ((Real.sin_le (by positivity)).trans h') (P.mass_nonneg X))

private lemma ease (tp : 0 < τ) (ts : τ ≤ 1/1000)
    {x j k : ℝ} (xn : 0 ≤ x) (kn : 0 ≤ k)
    (h : (1-128*τ^2)*j + (1-12*τ)*k ≤ (1+12*τ^2)*x) :
    j + (1-12*τ)*k ≤ (1+200*τ^2)*x := by
  have t2 : τ^2 ≤ τ*(1/1000) := by rw [sq]; gcongr
  apply le_of_mul_le_mul_left _ (show 0 < 1-128*τ^2 by linarith)
  have p : 0 ≤ 1-12*τ := by linarith
  have q : 0 ≤ 60-25600*τ^2 := by linarith
  linear_combination h + 128*τ^2*k*p + τ^2*x*q

variable (s : CR P H Q τ)
include s

private lemma rev (b : ℝ) (X : C) :
    turnRe b (Q.Z X) ≤ (1+τ^2)*P.mass X + turnIm b (P.Z X) - turnIm b (H.Z X) := by
  have t := (abs_le.mp (abs_turnRe_le b _)).2.trans (s.cr X)
  have mul (z : ℂ) : turnRe b (Complex.I * z) = -turnIm b z := by
    simp [turnRe, turnIm]; ring
  rw [turnRe_sub, turnRe_sub, mul, turnIm_sub] at t
  linear_combination t + P.turnRe_le_mass b X

private lemma sec {R : Price C} (x : R.Ioc (a - 4*τ) (a + 4*τ) X) :
    (1-128*τ^2) * R.mass X ≤ turnRe a (R.Z X) := by
  refine le_trans ?_ (R.cos_mul_mass_le_narrow (by linarith [s.pos])
    (by linarith [s.small]) x)
  apply mul_le_mul_of_nonneg_right _ (R.mass_nonneg X)
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  have π2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  linear_combination 8*τ^2*π2

private lemma near_mass (x : P.Ioc a (a+τ^2) X) (h : H.High (a-τ^2) X) :
    Q.mass X ≤ (1+200*τ^2) * P.mass X := by
  have tp := s.pos
  have ts := s.small
  have t2 : τ^2 ≤ τ := by nlinarith
  have t2n := sq_nonneg τ
  suffices e : (1-128*τ^2)*Q.mass X ≤ (1+12*τ^2)*P.mass X by
    simpa using ease tp ts (j := Q.mass X) (k := 0) (P.mass_nonneg X) le_rfl (by simpa)
  refine (s.sec (a := a-τ^2)
    ⟨Q.high_mono (s.vertical.high x.1) (by linarith),
     Q.low_mono (s.vertical.low x.2) (by linarith)⟩).trans ((s.rev _ X).trans ?_)
  have hp := H.turnIm_nonneg ⟨h, H.low_mono (s.horizontal.low x.2) (by linarith)⟩
  have xp := near_im (sq_nonneg τ) (t2.trans ts) (a := a-τ^2)
    ⟨P.high_mono x.1 (by linarith), P.low_mono x.2 (by linarith)⟩
  linear_combination xp + hp + 3*τ^2*P.mass_nonneg X

private lemma kernel_mass {K J : C} (t : C.ext K X J)
    (k : P.Ioc (a-τ) (a+τ) K) (j : P.Ioc a (a+2*τ) J)
    (im : turnIm (a-τ) (P.Z J) ≤ turnIm (a-τ) (H.Z X)) :
    Q.mass J + (1-12*τ)*P.mass K ≤ (1+200*τ^2)*P.mass X := by
  have tp := s.pos
  have ts := s.small
  have kr := s.sec (a := a-τ)
    ⟨P.high_mono k.1 (by linarith), P.low_mono k.2 (by linarith)⟩
  have ki := near_im tp.le ts ⟨k.1, P.low_mono k.2 (by linarith)⟩
  have ek := (abs_le.mp ((abs_turnRe_le (a-τ) _).trans (s.err K))).1
  rw [turnRe_sub] at ek
  have r := s.rev (a-τ) X
  rw [Q.add t, turnRe_add, P.add t, turnIm_add] at r
  have jr := s.sec (a := a-τ)
    ⟨Q.high_mono (s.vertical.high j.1) (by linarith),
     Q.low_mono (s.vertical.low j.2) (by linarith)⟩
  apply ease tp ts (P.mass_nonneg X) (P.mass_nonneg K)
  have gap : 0 ≤ 3*τ-128*τ^2 := by nlinarith only [tp, ts]
  have kn := P.mass_nonneg K
  linear_combination r + jr + kr + ek + im + ki + P.mass K * gap +
    11*τ^2*P.mass_nonneg X

end CR

section

variable {D : TriCat} {E : Type} [AddCommMonoid E] {A : Action D E} {L : Lift C A}
  {s : L.Lens}

open CategoryTheory Limits in
private lemma CR.image (c : CR s.P H Q τ) {d : E}
    (hd : H.Display s.P (L.T d)) (x : s.P.Ioc a (a+τ) X) :
    ∃ K J, C.ext K X J ∧ L.Kill d K ∧ s.P.High (a-τ) K ∧ s.P.Low (a+2*τ) J ∧
      Q.mass J + (1-12*τ)*s.P.mass K ≤ (1+200*τ^2)*s.P.mass X := by
  have tp := c.pos
  have ts := c.small
  obtain ⟨B, f, t⟩ := C.fiber (L.arrow d X)
  obtain ⟨K, W, kh, wl, i, _, u⟩ := s.P.exists_cut (a-τ) B
  obtain ⟨J, _, v⟩ := C.cone (i ≫ f)
  have w := u.oct_ext t v
  have toll : s.Toll d τ := fun _ _ e => hd.low (c.horizontal.low e)
  have jh := s.P.high_right v.ext x.1 kh (by linarith)
  have jl : s.P.Low (a+2*τ) J := s.P.low_ext w
    (s.P.low_mono wl (by linarith)) (s.P.low_mono (toll x.2) (by linarith))
  have kl := s.P.low_left v.ext x.2 jl (by linarith)
  refine ⟨K, J, v.ext, ?_, kh, jl,
    c.kernel_mass v.ext ⟨kh, kl⟩ ⟨jh, jl⟩ ?_⟩
  · apply s.kills_left v kh jl toll (by linarith)
    rw [Category.assoc, t.comp, comp_zero, L.exact_F.map_zero]
  · rw [s.P.add w, hd.charge, turnIm_add]
    refine add_le_of_nonpos_left (s.P.turnIm_nonpos ⟨?_, wl⟩)
    obtain ⟨_, g⟩ := C.exists_loop ((L.T d).obj X)
    refine s.P.high_ext (w.rot' g) ((s.P.high_susp g).mp ?_) (s.P.high_mono jh (by linarith))
    simpa using hd.high (c.horizontal.high x.1)

variable [Module ℚ≥0 E] {M : C → ℂ} {r : List E} {B : ℝ}

public lemma CR.thin_step (c : CR s.P H Q τ)
    (cheap : s.Cheap) (add : C.AddOn (Joint L.Supported r) M) (bn : 0 ≤ B)
    {e : ℚ≥0} (ep : 0 < e)
    (tight : ∀ X, L.On r e X → ∀ a, s.P.High a X → H.High (a-τ^2) X)
    (h : L.Controls Q r M B) :
    L.Controls s.P r M (B * (1+200*τ^2)) := by
  have ev : ∀ᶠ p in 𝓝[>] (0 : ℚ≥0), p ≤ e := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ep)
  obtain ⟨p, hp, pe, small, k⟩ := (eventually_mem_nhdsWithin.and
    (ev.and ((cheap.small r one_pos).and h))).exists
  apply s.controls_narrow add (pow_pos c.pos 2) hp small
  intro a b X _ w x on
  rw [mul_assoc]
  exact (k X on).trans (mul_le_mul_of_nonneg_left
    (c.near_mass ⟨x.1, s.P.low_mono x.2 w⟩ (tight X (on.grow pe) a x.1)) bn)

public lemma CR.section_step (c : CR s.P H Q τ)
    (cheap : s.Cheap) (add : C.AddOn (Joint L.Supported r) M) (bn : 0 ≤ B)
    {e : ℚ≥0} (ep : 0 < e) {d : E} (hd : H.Display s.P (L.T (e • d)))
    {b : ℝ} (gap : b ≤ B * (1-12*τ))
    (overlap : ∀ X, L.On (d :: r) e X → ‖M X‖ ≤ b * s.P.mass X)
    (h : L.Controls Q r M B) :
    L.Controls s.P r M (B * (1+200*τ^2)) := by
  have ev : ∀ᶠ p in 𝓝[>] (0 : ℚ≥0), p ≤ e := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ep)
  obtain ⟨p, hp, pe, small, k⟩ := (eventually_mem_nhdsWithin.and
    (ev.and ((cheap.small r c.pos).and h))).exists
  apply s.controls_narrow add c.pos hp (fun _ i => (small _ i).mono (by linarith [c.small]))
  intro a b X _ w x on
  obtain ⟨K, J, t, kill, kh, jl, fee⟩ := c.image hd ⟨x.1, s.P.low_mono x.2 w⟩
  obtain ⟨kon, jon⟩ := s.retain_on t kh jl small (by linarith [c.small]) on
  have kb := (overlap K ⟨kill, kon.grow pe⟩).trans
    (mul_le_mul_of_nonneg_right gap (s.P.mass_nonneg _))
  rw [add kon.joint on.joint jon.joint t]
  linear_combination norm_add_le (M K) (M J) + kb + k J jon + B*fee

end
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
