module

public import OAI.NumberTheory.Langlands.Lot
public import OAI.CategoryTheory.Langlands.Reduction

import OAI.CategoryTheory.Langlands.GenRedGap

/-! Contact estimates on width-reductions of physical leaf cuts. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Real

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

/-- The voltage-distance version (takes in the trajectory contact estimate at
a single time T in voltage scaling, i.e. row duration amp·M²·T). -/
def Vox.ContactLaw (D : Vox R p C) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {m : Micro} {l : m.Leaf} {x : Chip} {S S' : h.Songs p m l},
    (D.vibe S).Taut x → (D.vibe S').Taut x →
    ∀ {T d : ℝ} (_ : 0 < T) (_ : 0 < d),
    dist (((D.vibe S).voltage x).point T) (((D.vibe S').voltage x).point T) ≤
      T/(4*m.peak^6) →
    ∀ {s t : ℝ}, d/T + m.peak⁻¹ ≤ s-t →
      gap (genRed d (D.leaf x S s)) (genRed d (D.leaf x S' t)) ≤
        d * exp (-(m.peak^10))

omit [GenericKit] in
theorem Micro.leafTail_drop (m : Micro) (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :

    m.leafTail s - m.leafTail (s+δ) ≤ δ * (m.tail * exp (-s)) := by
  rcases hδ.eq_or_lt with rfl|hδ
  · simp
  have hd (x : ℝ) : HasDerivAt m.leafTail
      (-Normal.density ((m.peak^2+x)/m.peak) * (1/m.peak)) x := by
    rw [show m.leafTail = _ from funext m.leafTail_eq_normal]
    exact (Normal.tail_deriv _).comp x (((hasDerivAt_id' x).const_add _).div_const _)
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope _ _
    (show s < s+δ by linarith)
    ((continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn)
    (fun x _ => hd x)
  rw [← div_le_iff₀' hδ, ← neg_sub, neg_div]
  rw [add_sub_cancel_left] at e
  rw [← e, Normal.density_move m.peak_pos, m.tail_eq_leading]
  have h : exp (-x) * exp (-(x^2/2) / m.peak^2) ≤ exp (-s) :=
    (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr
      (by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))).trans
      (exp_le_exp.mpr (neg_le_neg hx.1.le))
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Normal.leading_pos m.peak_pos).le)
  unfold Normal.leading
  apply le_of_eq
  ring

omit [GenericKit] in
theorem Micro.two_le_peak (m : Micro) : 2 ≤ m.peak :=
  (le_trans (by simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)) m.gt.le).trans
    (le_mul_of_one_le_right m.M_pos.le (one_le_pow₀ m.lg_gt.le))

omit [GenericKit] in
theorem Micro.speck (m : Micro) {s : ℝ} (hs : s ≤ m.peak ^ 2) :
    exp (-(m.peak^10)) ≤ (m.tail * exp (-s)) * m.peak⁻¹ := by
  unfold Micro.tail
  set p := m.peak
  have hp := m.peak_pos
  have h : 2 ≤ p := m.two_le_peak
  rw [div_mul_eq_mul_div, ← exp_add, ← div_eq_mul_inv, div_div,
      neg_div]
  have hh : √(2 * π) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_le_four]⟩
  rw [le_div_iff₀ (by positivity), mul_comm (exp _), ← le_div_iff₀ (exp_pos _),
    ← exp_sub]
  apply le_trans _ (add_one_le_exp _)
  have k : (2:ℝ)^8 ≤ p^8 := pow_le_pow_left₀ (by norm_num) h _
  nlinarith only [hs, mul_le_mul_of_nonneg_right hh (sq_nonneg p),
    mul_le_mul_of_nonneg_right k (sq_nonneg p), sq_nonneg p]

namespace Vox.ContactLaw

variable {D : Vox R p C} (hD : D.ContactLaw) (hr : D.RankLaw)
variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}

include hD hr

lemma slack {m : Micro} {l : m.Leaf} {x : Chip} {S S' : h.Songs p m l}
    (hx : (D.vibe S).Taut x) (hy : (D.vibe S').Taut x)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hxy : dist (((D.vibe S).voltage x).point T) (((D.vibe S').voltage x).point T) ≤
      T/(4*m.peak^6))
    {s t δ : ℝ} (hδ : 0 ≤ δ) (hs : d/T + m.peak⁻¹ ≤ (s+δ)-t) :
    gap (genRed d (D.leaf x S s)) (genRed d (D.leaf x S' t)) ≤
      d * (δ * (m.tail * exp (-s)) + exp (-(m.peak^10))) := by
  rw [mul_add]
  apply (gap_triangle ..).trans
  refine add_le_add ?_ (hD hx hy hT hd hxy hs)
  rw [gap, inf_eq_right.mpr (genRed_mono d (D.leaf_antitone _ _ (le_add_of_nonneg_right hδ))),
    rk_genRed, rk_genRed, hr.rk_leaf _ _ _ hx, hr.rk_leaf _ _ _ hx,
    ← mul_sub, max_eq_left hd.le]
  exact mul_le_mul_of_nonneg_left (m.leafTail_drop _ hδ) hd.le

lemma drift {m : Micro} {l : m.Leaf} {x : Chip} {S S' : h.Songs p m l}
    (hx : (D.vibe S).Taut x) (hy : (D.vibe S').Taut x)
    {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (hxy : dist (((D.vibe S).voltage x).point T) (((D.vibe S').voltage x).point T) ≤
      T/(4*m.peak^6))
    {s : ℝ} (hs : s ≤ m.peak ^ 2) (t : ℝ) :
    gap (genRed d (D.leaf x S s)) (genRed d (D.leaf x S' t)) ≤
      d * (m.tail * exp (-s)) * (max (d/T-(s-t)) 0 + 2 * m.peak⁻¹) := by
  set r := max (d/T-(s-t)) 0
  have h₁ : 0 ≤ r := le_max_right ..
  have h₂ : d/T-(s-t) ≤ r := le_max_left ..
  apply (hD.slack hr hx hy hT hd hxy
    (show 0 ≤ r + m.peak⁻¹ by positivity) (by linarith)).trans
  rw [mul_assoc d]
  apply mul_le_mul_of_nonneg_left _ hd.le
  linarith only [m.speck hs]

end Vox.ContactLaw
end OAI.NumberTheory.Langlands.LatticeModifications
