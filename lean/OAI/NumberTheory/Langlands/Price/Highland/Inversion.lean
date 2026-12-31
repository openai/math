module

public import OAI.NumberTheory.Langlands.Price.PivotGrowth
import OAI.NumberTheory.Langlands.Price.Scale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Mass monotonicity in dual coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Set Filter Topology

variable {u : ℂ}

def flip (u : ℂ) : ℂ := -u⁻¹

lemma flip_im (u : ℂ) : (flip u).im = u.im / ‖u‖^2 := by
  simp [flip, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div]

lemma flip_norm (u : ℂ) : ‖flip u‖ = ‖u‖⁻¹ := by simp [flip]

lemma normpos (h : u ∈ uhp) : 0 < ‖u‖ := lt_of_lt_of_le h (Complex.im_le_norm u)

lemma nz (h : u ∈ uhp) : u ≠ 0 := norm_pos_iff.mp (normpos h)

lemma flipped (h : u ∈ uhp) : flip u ∈ uhp := by
  change 0 < (flip u).im
  rw [flip_im]
  exact div_pos h (pow_pos (normpos h) _)

@[simp] lemma flip_flip (u : ℂ) : flip (flip u) = u := by simp [flip]

lemma flip_cont (h : u ∈ uhp) : ContinuousAt flip u :=
  (continuousAt_id.inv₀ (nz h)).neg

lemma scale_in {δ : ℝ} (e : 0 < δ) (h : u ∈ uhp) : (δ : ℂ) * u ∈ uhp := by
  change 0 < (_ * _ : ℂ).im
  simpa using mul_pos e h

variable {C : TriCat.{0}} {P : ℂ → Price C} {δ : ℝ} {d : ℕ}

lemma zoom_mass (hu : u ∈ uhp) (h : 0 < δ) (X : C) :
    (zoom P d δ u).mass X = ((δ*‖u‖)^d)⁻¹ * (P (δ*u)).mass X := by
  have := normpos hu
  exact scale_mass _ (by positivity) _ _
private def lg (x t : ℝ) : ℝ := Real.log ‖(⟨x,t⟩ : ℂ)‖

private lemma dual_mass {x t : ℝ} (ht : 0 < t) (h : 0 < δ) (X : C) :
    (zoom P d δ (flip ⟨x,t⟩)).mass X =
      ((δ^d)⁻¹ * Real.exp (d * lg x t)) * (P (δ * flip ⟨x,t⟩)).mass X := by
  have u : ⟨x,t⟩ ∈ uhp := ht
  rw [zoom_mass (flipped u) h, flip_norm, lg, Real.exp_nat_mul,
    Real.exp_log (normpos u), mul_pow, inv_pow, mul_inv, inv_inv]

private lemma dlg (x t : ℝ) (ht : 0 < t) :
    HasDerivAt (lg x) (flip ⟨x,t⟩).im t := by
  have eq (r : ℝ) : ‖(⟨x,r⟩ : ℂ)‖^2 = x*x+r*r :=
    (Complex.normSq_eq_norm_sq _).symm.trans (Complex.normSq_apply _)
  have g : lg x = fun r => Real.log (x*x+r*r) / 2 := by
    ext r; rw [← eq, Real.log_pow]; unfold lg; push_cast; ring
  rw [g, flip_im, eq]
  have p : x*x+t*t ≠ 0 := by
    nlinarith [sq_nonneg x]
  convert ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_add _).log p).div_const 2
    using 1; try rfl
  dsimp
  ring

private lemma dflip (δ x t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t => (δ : ℂ) * flip ⟨x,t⟩)
      (δ * (I * (flip ⟨x,t⟩)^2)) t := by
  have j : HasDerivAt (fun t => (⟨x,t⟩ : ℂ)) I t :=
    Vertical.deriv_pair (hasDerivAt_const ..) (hasDerivAt_id' t)
  have u : ⟨x,t⟩ ∈ uhp := ht
  unfold flip
  convert (j.inv (nz u)).neg.const_mul (δ : ℂ) using 1; try rfl
  rw [neg_sq, inv_pow, neg_div, neg_neg, div_eq_mul_inv]

private lemma bound {a j : ℝ} (ha : 0 < a)
    (piv : Pivot P (δ/a) j) (h : 0 < δ) (hu : a ≤ u.im)
    {v} (hv : v ∈ velocities P (δ * flip u)) :
    -j * (flip u).im ≤ (δ * (I * (flip u)^2) * v).re := by
  let z := (δ : ℂ) * flip u
  have pos : u ∈ uhp := lt_of_lt_of_le ha hu
  have norm : ‖z‖ ≤ δ/a := by
    rw [show z = _ from rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le, flip_norm,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h.le ha (hu.trans (Complex.im_le_norm u))
  have r := piv (scale_in h (flipped pos)) z rfl norm v hv
  apply le_of_mul_le_mul_left _ h
  calc
    δ * (-j * (flip u).im) = -(j * z.im) := by simp [z]; ring
    _ ≤ - (z ^ 2 * v).im := neg_le_neg r
    _ = _ := by simp [z, sq]; ring

/-- Up to factor tending to 1, dual zoom mass increases on vertical rays. -/
theorem invert {F D Y A} (p : Drop P F D d Y A)
    {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) (x : ℝ) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[>] 0) (𝓝 1) ∧
    ∀ δ : ℝ, 0 < δ → ∀ X : C,
      (zoom P d δ (flip ⟨x,a⟩)).mass X ≤ c δ * (zoom P d δ (flip ⟨x,b⟩)).mass X := by
  obtain ⟨α,B,G⟩ := growth D
  let e (δ : ℝ) := B A * ((δ/a)/Y)^α
  refine ⟨fun δ => Real.exp (e δ * (lg x b - lg x a)), ?_, ?_⟩
  · have h : ContinuousAt e 0 := continuousAt_const.mul
      (((continuousAt_id.div_const _).div_const _).rpow_const (.inr G.pos.le))
    simpa [ContinuousWithinAt,e, Real.zero_rpow (ne_of_gt G.pos)] using
      ((h.mul (continuousAt_const (y := lg x b - lg x a))).rexp).continuousWithinAt
        (s := Ioi 0)
  intro δ pos X
  have flight : Flight P a b (fun t => δ * flip ⟨x,t⟩)
      (fun t => δ * (I * (flip ⟨x,t⟩)^2)) := by
    refine ⟨ab, fun t ht => p.vertical.germ (scale_in pos (flipped (ha.trans_le ht.1))),
      fun t ht => dflip _ _ _ (ha.trans_le ht.1), ?_⟩
    intro t ht
    have c : ContinuousAt (fun t => flip ⟨x,t⟩) t := by
      simpa using (dflip 1 x t (ha.trans_le ht.1)).continuousAt
    exact (continuousAt_const.mul (continuousAt_const.mul (c.pow _))).continuousWithinAt

  let j : ℝ := d + e δ
  have piv : Pivot P (δ/a) j := G.pivot p (div_pos pos ha)
  have k := flight.mass_lower
    (fun t ht => (dlg x t (ha.trans_le ht.1)).const_mul (-j))
    (fun t ht _ hv => bound ha piv pos ht.1 hv) X
  rw [dual_mass ha pos, dual_mass (ha.trans_le ab) pos]
  refine (mul_le_mul_of_nonneg_left k (show 0 ≤ (δ^d)⁻¹ * Real.exp (d * lg x a) by positivity)).trans ?_
  apply le_of_eq
  simp only [← mul_assoc]
  conv_rhs => lhs; rw [mul_comm _ (δ^d)⁻¹]
  simp only [mul_assoc (δ^d)⁻¹ (Real.exp _ ) (Real.exp _), ← Real.exp_add]
  unfold j
  ring_nf

end OAI.NumberTheory.Langlands.Price.Highland
