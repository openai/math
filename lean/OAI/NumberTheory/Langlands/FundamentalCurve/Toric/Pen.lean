module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink

/-!
# Odd finite rounding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Real Set

namespace Pen
variable (p : Pen)

def clamp (x : ℝ) := max (min x p.cap) (-p.cap)
def down (x : ℝ) := p.mesh * ⌊p.clamp x / p.mesh⌋
def mark (x : ℝ) := p.clamp ((p.down x - p.down (-x))/2)

lemma clamp_mem (x : ℝ) : p.clamp x ∈ Icc (-p.cap) p.cap :=
  ⟨le_max_right .., max_le (min_le_right ..) (by linarith [p.pos])⟩

lemma clamp_odd (x : ℝ) : p.clamp (-x) = -p.clamp x := by
  unfold clamp
  grind [p.pos]

lemma clamp_le (x y : ℝ) : p.clamp x - p.clamp y ≤ max (x-y) 0 := by
  unfold clamp
  grind

lemma clamp_mono : Monotone p.clamp := fun _ _ h => max_le_max (min_le_min h le_rfl) le_rfl

lemma odd (x : ℝ) : p.mark (-x) = -p.mark x := by
  unfold mark
  rw [neg_neg, ← clamp_odd]
  congr 1
  ring

lemma down_le (x : ℝ) : p.down x ≤ p.clamp x := by
  rw [down, mul_comm, ← le_div_iff₀ p.fine]
  exact Int.floor_le _

lemma le_down (x : ℝ) : p.clamp x ≤ p.down x + p.mesh := by
  rw [down, ← mul_add_one, mul_comm, ← div_le_iff₀ p.fine]
  exact (Int.lt_floor_add_one _).le

lemma down_mono : Monotone p.down := by
  intro x y h
  unfold down
  apply mul_le_mul_of_nonneg_left _ p.fine.le
  exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (p.clamp_mono h) p.fine.le)

lemma mono : Monotone p.mark := fun _ _ h =>
  p.clamp_mono (div_le_div_of_nonneg_right
    (sub_le_sub (p.down_mono h) (p.down_mono (neg_le_neg h))) (by norm_num))

lemma near (x : ℝ) : |p.mark x - p.clamp x| ≤ p.mesh/2 := by
  have := p.clamp_mem x
  have := p.down_le x
  have := p.down_le (-x)
  have := p.le_down x
  have := p.le_down (-x)
  have := p.clamp_odd x
  have := p.pos
  rw [mark, clamp, abs_le]
  grind

lemma diff (x y : ℝ) : p.mark x - p.mark y ≤ max (x-y) 0 + p.mesh := by
  linarith [p.clamp_le x y, (abs_le.mp (p.near x)).2, (abs_le.mp (p.near y)).1]

lemma finite : (range p.mark).Finite := by
  have h : (range p.down).Finite := by
    apply ((finite_Icc ⌊-p.cap / p.mesh⌋ ⌊p.cap / p.mesh⌋).image
      (fun i : ℤ => p.mesh * i)).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨Int.floor_mono (div_le_div_of_nonneg_right (p.clamp_mem x).1 p.fine.le),
      Int.floor_mono (div_le_div_of_nonneg_right (p.clamp_mem x).2 p.fine.le)⟩, rfl⟩
  apply ((h.prod h).image (fun z => p.clamp ((z.1-z.2)/2))).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(_, _), ⟨mem_range_self x, mem_range_self (-x)⟩, rfl⟩

private lemma sq_tail {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x^2 ≤ (2/a)^2 * exp (a*x) := by
  rw [show exp (a*x) = exp (a*x/2)^2 by rw [← exp_nat_mul]; congr 1; push_cast; ring, ← mul_pow]
  apply pow_le_pow_left₀ hx
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith [add_one_le_exp (a*x/2)]

private lemma clamp_gap_pos {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    (x-p.clamp x)^2 ≤ ((2/a)^2 * exp (-a*p.cap)) * exp (a*x) := by
  rcases le_total x p.cap with h|h
  · rw [clamp, min_eq_left h, max_eq_left (by linarith [p.pos]), sub_self, zero_pow (by decide)]
    positivity
  rw [clamp, min_eq_right h, max_eq_left (by linarith [p.pos]), mul_assoc, ← exp_add,
    show -a*p.cap + a*x = a*(x-p.cap) by ring]
  exact sq_tail (sub_nonneg.mpr h) ha

private lemma clamp_gap (x : ℝ) {a : ℝ} (ha : 0 < a) :
    (x-p.clamp x)^2 ≤ ((2/a)^2 * exp (-a*p.cap)) * (exp (a*x) + exp (-a*x)) := by
  rcases le_total 0 x with h|h
  · apply (p.clamp_gap_pos h ha).trans
    gcongr
    simpa using (exp_pos _).le
  have := p.clamp_gap_pos (neg_nonneg.mpr h) ha
  rw [p.clamp_odd, ← neg_sub', neg_sq, mul_neg, ← neg_mul] at this
  apply this.trans
  gcongr
  simpa using (exp_pos _).le

lemma mark_gap (x : ℝ) {a : ℝ} (ha : 0 < a) :
    (x-p.mark x)^2 ≤ p.mesh^2 +
      (2*(2/a)^2 * exp (-a*p.cap)) * (exp (a*x) + exp (-a*x)) := by
  have hm := pow_le_pow_left₀ (abs_nonneg _) (p.near x) 2
  rw [sq_abs] at hm
  nlinarith only [hm, p.clamp_gap x ha, sq_nonneg p.mesh,
    sq_nonneg ((x-p.clamp x)+(p.mark x-p.clamp x))]

lemma mark_call (x y : ℝ) {a t : ℝ} (ha : 1 ≤ a) (ht : 4*p.mesh ≤ t) :
    max (p.mark x - p.mark y - t) 0 ≤ exp (-a*t/2) * exp (a*(x-y)) := by
  rw [← exp_add, show -a*t/2 + a*(x-y) = a*(x-y-t/2) by ring]
  refine max_le ?_ (exp_pos _).le
  by_cases h : 0 ≤ p.mark x - p.mark y - t
  · have : p.mark x - p.mark y - t ≤ x-y-t/2 := by
      grind [p.diff x y, p.fine]
    exact (this.trans (le_mul_of_one_le_left (h.trans this) ha)).trans
      (by linarith [add_one_le_exp (a*(x-y-t/2))])
  exact (le_of_not_ge h).trans (exp_pos _).le

end Pen
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
