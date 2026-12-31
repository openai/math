module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Large

/-!
# The auxiliary lenses

At any prime in range, construct a volley usable for both rows and columns.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

open Real

namespace Scale

variable (s : Scale) (d : Side)

def power : ℝ := if d = .low then s.M else s.M ^ 75

lemma P_eq : s.P d = exp (s.power d) := by cases d <;> rfl
lemma P_pos : 0 < s.P d := by rw [P_eq]; exact exp_pos _
lemma reward_pos : 0 < s.reward d := exp_pos _

variable {s d} {p : Nat.Primes}

lemma Large.m_power (h : s.Large) (d) : s.M ≤ s.power d := by
  cases d
  · exact le_rfl
  · simpa [power] using h.pow_mono (by decide : 1 ≤ 75)

lemma Range.power (hp : s.Range d p) : s.power d ≤ logPrime p :=
  (le_log_iff_exp_le (by exact_mod_cast p.prop.pos)).mpr (by rw [← P_eq]; exact hp.1)

lemma Range.one (hp : s.Range d p) (h : s.Large) : 1 ≤ logPrime p :=
  h.one.trans ((h.m_power _).trans hp.power)

lemma Range.shift (hp : s.Range d p) (h : s.Large) {j} (hj : j ≤ s.m) :
    j * logPrime p ≤ 2 * s.M * s.power d := by
  have h1 : 1 ≤ s.power d := h.one.trans (h.m_power d)
  have p2 : logPrime p ≤ 2 * s.power d := by
    apply (log_le_iff_le_exp (by exact_mod_cast p.prop.pos)).mpr
    rw [two_mul, exp_add, ← P_eq]
    apply hp.2.trans
    exact mul_le_mul_of_nonneg_right (by rw [P_eq]; linarith [add_one_le_exp (s.power d)])
      (s.P_pos d).le
  rw [mul_comm (2:ℝ), mul_assoc]
  exact mul_le_mul (by unfold M; exact_mod_cast hj) p2 ((hp.one h).trans' zero_le_one) h.pos.le

end Scale

namespace Volley

private abbrev span (v : Volley) (j : ℕ) := (v.target j).age * (v.band j).lower

private lemma of_simple (v : Volley) {s : Scale} {a : Arc} (h : s.Large)
    (count : v.n = s.m) (range : s.Range v.reach v.p)
    (align : ∀ j, (v.target j).band = v.center.band.shift (v.pitch j * logPrime v.p))
    (lower : ∀ j, s.reward v.reach ≤ v.span j)
    (upper : ∀ j, v.span j ≤ (1 + 100*s.d) * v.span 1)
    (avoid : ∀ {j}, 2 ≤ j → j ≤ v.n → Disjoint a.region (v.target j).band.region)
    (remote : ∀ {j}, 2 ≤ j → j ≤ v.n → s.Remote v.reach (v.target j))
    (depth : ∀ j, 2 ≤ j →
      (v.center.age + (v.target 1).age) * (v.band 1).upper ≤
        ((v.target j).age - (v.target 1).age) *
          min (v.target j).band.lower (v.target 1).band.lower) :
    v.Aux s a := by
  let r := v.center.age * (exp v.center.band.len - 1)
  have rpos : v.center.mass ≤ r :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp v.center.band.len]) v.center.pos.le
  have hpos := v.center.mass_pos.le.trans rpos
  have area (j) : v.area j = r * logPrime v.p * v.span j := by
    have hl : (v.band j).len = v.center.band.len := by unfold band; split <;> simp [align]
    rw [Volley.area, moment_eq, hl]; unfold r span; ring

  have hp := mul_nonneg hpos v.log_pos.le
  refine ⟨⟨by rw [count]; exact h.one_nat, fun _ _ => align _, ?_⟩, count, range, remote,
    avoid, ?_, ?_⟩
  · intro j hj _
    refine ⟨?_, sub_pos.mp ?_, v.duration_pos.le, ?_⟩
    · rw [align, align, ← FBand.shift_add]
      congr 1; push_cast; ring
    · have hh := (mul_pos (add_pos v.center.pos (v.target 1).pos)
        (v.band 1).upper_pos).trans_le (depth j hj)
      exact pos_of_mul_pos_left hh
        (le_min (v.target j).band.lower_pos.le (v.target 1).band.lower_pos.le)
    · rw [sub_zero, duration, crossDepth, mul_right_comm,
        mul_right_comm (_ - _)]
      exact mul_le_mul_of_nonneg_right (depth j hj) v.log_pos.le
  · intro j _ _
    rw [area]
    exact mul_le_mul (rpos.trans (le_mul_of_one_le_right hpos (range.one h)))
      (lower j) (s.reward_pos _).le hp
  · intro j _ _
    rw [area, area, mul_left_comm (1 + _)]
    exact mul_le_mul_of_nonneg_left (upper j) hp

end Volley


namespace Scale
variable (s : Scale) (x : Box) (p : Nat.Primes)

def low (j : ℕ) : Box :=
  let a := x.band.shift (-j * logPrime p)
  { band := a
    age := (if j = 1 then 1 else 1+20*s.d) * s.c^2 / a.lower
    pos := by
      have := a.lower_pos; have := s.c_pos; have := s.d_pos
      split <;> positivity }

def high (j : ℕ) : Box where
  band := x.band.shift (j * logPrime p)
  age := if j = 1 then 1 / (1+20*s.d) else 1
  pos := by have := s.d_pos; split <;> positivity

def volley (d : Side) (y : Box) (q : Nat.Primes) : Volley where
  reach := d
  p := q
  n := s.m
  center := y
  target := if d = .low then s.low y q else s.high y q

private lemma low_age (j) :
    (s.low x p j).age * (s.low x p j).band.lower =
      (if j = 1 then 1 else 1+20*s.d) * s.c^2 :=
  div_mul_cancel₀ _ (FBand.lower_pos _).ne'

variable {s x p} (h : s.Large) (hx : s.Mid x) (hx' : s.Mini x.band)
include h hx hx'

private lemma low_depth (hp : s.Range .low p) (j : ℕ) (hj : 2 ≤ j) :
    (x.age + (s.low x p 1).age) * (s.low x p 1).band.upper ≤
      ((s.low x p j).age - (s.low x p 1).age) *
        min (s.low x p j).band.lower (s.low x p 1).band.lower := by
  let u := s.low x p 1
  let v := s.low x p j

  have tu : u.age * u.band.lower = s.c^2 := by simpa using s.low_age x p 1
  have tv : v.age * v.band.lower = (1+20*s.d)*s.c^2 := by
    simpa [show j ≠ 1 by omega] using s.low_age x p j
  have hp' : s.M ≤ logPrime p := hp.power
  have ratio : v.band.lower ≤ u.band.lower * s.d := by
    rw [FBand.lower, FBand.lower, d, ← exp_add, exp_le_exp]
    simp only [v,u,low,FBand.shift_lo, Nat.cast_one]
    nlinarith [h.one, show (2 : ℝ) ≤ j by exact_mod_cast hj]
  rw [min_eq_left (ratio.trans (mul_le_of_le_one_right u.band.lower_pos.le h.d_le))]
  have loss : u.age * v.band.lower ≤ s.c^2 * s.d := by
    rw [← tu, mul_assoc]
    exact mul_le_mul_of_nonneg_left ratio u.pos.le
  have tiny : x.age * u.band.upper ≤ s.c^2 * s.d := calc
    _ = x.band.upper * x.age * exp (-logPrime p) := by
      simp only [u, low, FBand.upper, FBand.shift_hi, Nat.cast_one, neg_one_mul, exp_add]
      ring
    _ ≤ exp (↑(2 : ℕ) * (s.M/100)) * exp (-logPrime p) :=
      mul_le_mul_of_nonneg_right (hx.upper.trans (h.pow_exp 2)) (exp_pos _).le
    _ ≤ _ := by
      rw [c_exp, d, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      push_cast; linarith [h.one]

  have hu : s.Mini u.band := hx'.shift _
  have head : u.age * u.band.upper ≤ (1+4*s.d)*s.c^2 := by
    rw [← tu, mul_left_comm (1+_)]
    exact mul_le_mul_of_nonneg_left hu.upper_le u.pos.le
  change (x.age + u.age) * u.band.upper ≤ (v.age - u.age) * v.band.lower
  rw [sub_mul, tv]
  linarith only [head,tiny,loss, mul_nonneg (sq_nonneg s.c) s.d_pos.le]

private lemma low_remote (hp : s.Range .low p) {j} (hj : 2 ≤ j) (hj' : j ≤ s.m) :
    s.Low (s.low x p j) := by
  have hv : s.Mini (s.low x p j).band := hx'.shift _
  have ht := s.low_age x p j
  rw [ite_eq_right (by omega), mul_comm (s.low x p j).age] at ht
  refine ⟨?_, ?_, ?_, ?_, hv⟩
  · have step : j * logPrime p ≤ 2 * s.M * s.M := hp.shift h hj'
    simp only [low, FBand.shift_lo]
    linarith [hx.left, h.grows 70 72, h.grows 2 70, h.big 2]
  · simp only [low, FBand.shift_hi]
    linarith [hx.right, h.grows 64 65, h.big 64, mul_nonneg (show 0 ≤ (j : ℝ) by positivity)
      (zero_le_one.trans (hp.one h))]
  · rw [ht]
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith [s.d_pos])
  · apply le_trans (mul_le_mul_of_nonneg_right hv.upper_le (s.low x p j).pos.le)
    rw [mul_assoc, ht, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [s.d_pos, h.d_small]) (sq_nonneg _)


private lemma high_remote (hp : s.Range .high p) {j} (hj : 2 ≤ j) (hj' : j ≤ s.m) :
    s.High (s.high x p j) := by
  refine ⟨?_, ?_, ite_eq_right (by omega), hx'.shift _⟩
  · have step : s.M ^ 75 ≤ j * logPrime p := hp.power.trans (le_mul_of_one_le_left
      (zero_le_one.trans (hp.one h)) (by exact_mod_cast (show 1 ≤ j by omega)))
    simp only [high, FBand.shift_lo]
    linarith [hx.left, h.grows 74 75, h.grows 70 74, h.big 70]
  · have step : j * logPrime p ≤ 2 * s.M * s.M ^ 75 := hp.shift h hj'
    simp only [high, FBand.shift_hi]
    linarith [hx.right, h.grows 76 78, h.big 65, h.big 76]

omit hx' in
private lemma high_depth (hp : s.Range .high p) (j : ℕ) (hj : 2 ≤ j) :
    (x.age + (s.high x p 1).age) * x.band.upper ≤
      ((s.high x p j).age - (s.high x p 1).age) *
        min (s.high x p j).band.lower (s.high x p 1).band.lower := by
  have big : ∀ k : ℕ, 1 ≤ k → exp (s.M^75 / 2) ≤ (s.high x p k).band.lower := by
    intro k hk
    rw [FBand.lower, exp_le_exp]
    simp only [high, FBand.shift_lo]
    have step : s.M ^ 75 ≤ k * logPrime p := hp.power.trans (le_mul_of_one_le_left
      (zero_le_one.trans (hp.one h)) (by exact_mod_cast hk))
    linarith [hx.left, h.grows 70 75, h.big 70]

  have h1 : (s.high x p 1).age ≤ 1-s.d := by
    simp only [high, ↓reduceIte]
    rw [div_le_iff₀ (by linarith [s.d_pos])]
    nlinarith [s.d_pos, h.d_small]
  calc
    _ ≤ (x.age + x.age) * x.band.upper :=
      mul_le_mul_of_nonneg_right (by linarith [s.d_pos, hx.age_one h]) x.band.upper_pos.le
    _ ≤ 2 * s.M^2 := by linarith [hx.upper]
    _ ≤ s.M^3 := by linarith [h.grows 2 3, h.big 2]
    _ ≤ s.d * exp (s.M^75 / 2) := by
      apply (h.pow_exp _).trans
      rw [d, ← exp_add, exp_le_exp]
      push_cast; linarith [h.grows 1 75, h.one]
    _ ≤ _ := by
      have hj' : (s.high x p j).age = 1 := ite_eq_right (by omega)
      exact mul_le_mul (by linarith) (le_min (big j (by omega)) (big 1 le_rfl))
        (exp_pos _).le (by linarith [s.d_pos])

theorem aux {a : Arc} {d : Side} (hp : s.Range d p)
    (avoid : ∀ {j}, 2 ≤ j → j ≤ s.m →
      Disjoint a.region ((s.volley d x p).target j).band.region) :
    (s.volley d x p).Aux s a := by
  cases d with
  | low =>
    refine Volley.of_simple _ h rfl hp ?_ ?_ ?_ avoid
      (low_remote h hx hx' hp) (low_depth h hx hx' hp)
    · intro j; simp [volley, Volley.pitch, low]
    · intro j
      change exp (-s.M/2) ≤ (s.low x p j).age * (s.low x p j).band.lower
      rw [s.low_age]
      apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (by split <;> linarith [s.d_pos]))
      rw [c_exp, ← exp_nat_mul, exp_le_exp]
      push_cast; linarith [h.one]
    · intro j
      simp only [Volley.span, Volley.band, volley, ↓reduceIte, s.low_age, one_mul]
      exact mul_le_mul_of_nonneg_right (by split <;> linarith [s.d_pos]) (sq_nonneg _)
  | high =>
    refine Volley.of_simple _ h rfl hp ?_ ?_ ?_ avoid
      (high_remote h hx hx' hp) (high_depth h hx hp)
    · intro j; simp [volley, Volley.pitch, high]
    · intro j
      change exp (- (s.M^75) / 2) ≤ (s.high x p j).age * x.band.lower
      have ge : s.d ≤ (s.high x p j).age := by
        simp only [high]
        split
        · rw [le_div_iff₀ (by linarith [s.d_pos])]
          nlinarith [h.d_small, s.d_pos]
        · exact h.d_le

      apply le_trans _ (mul_le_mul_of_nonneg_right ge x.band.lower_pos.le)
      rw [Scale.d, FBand.lower, ← exp_add, exp_le_exp]
      linarith [hx.left, h.grows 70 75, h.grows 1 70, h.one]
    · intro j
      change (s.high x p j).age * x.band.lower ≤
        (1+100*s.d) * ((s.high x p 1).age * x.band.lower)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ x.band.lower_pos.le
      simp only [high, ↓reduceIte]
      split
      · exact le_mul_of_one_le_left (by have := s.d_pos; positivity) (by linarith [s.d_pos])
      · rw [mul_one_div, le_div_iff₀ (by linarith [s.d_pos])]
        linarith [s.d_pos]

end Scale
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
