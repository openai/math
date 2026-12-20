module
public import OAI.NumberTheory.RankCircuits.Crystal.Kick
public import OAI.NumberTheory.RankCircuits.Crystal.Pier
public import OAI.NumberTheory.RankCircuits.Crystal.Torque

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA

open Growth ScaleSeq Igneous Harp Stencil Port

private lemma duet_boost (a i) : boost (rowBit (duetRow a i)) = span i ^ 2 := by
  rcases legs_cases i with rfl|rfl
  · rw [duetRow_true,boost_true,span_h,reach,mul_pow]
    xtrop +cash
  · simp [span_v]

variable (E : EC.Env) {a b : Duet} (h : Adjacent a b)

include h

lemma depthRate_adjacent : depthRate E (ifst b) = depthRate E (ifst a) * step E ^ 6 := by
  rw [depthRate_pow,depthRate_pow,h]
  standardize; rw [mul_add,mul_one,pow_add]; norm_num

lemma rate_pace (s : Stencil) (c d : Clocks) (i j : Legs) :
    rate s E (duetRow a i) (tick c i) =
      (pace E c d j i)^2 * rate s E (duetRow b j) (tick d j) := by
  unfold rate rowPrice rowRate
  rw [duetRow_level,duetRow_level,duet_boost,duet_boost,depthRate_adjacent E h,
    ← (pulse_sq _ _).2,← (pulse_sq d j).2,pace_apply,speed]
  have e : step E ^ 3 * (pulse d j * span j) ≠ 0 := by trop [pulse_sq d j]
  rw [div_pow]
  conv_rhs =>
    rw [div_mul_eq_mul_div]
  rw [eq_div_iff (pow_ne_zero _ e)]
  ring

omit h in
private lemma pace_sqrt {p q r : ℝˢ} (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) :
    hsqrt (p^2*q) / hsqrt (q/r^2) = p*r := by
  standardize with pp pq pr
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_div pq.le,Real.sqrt_sq pp.le,Real.sqrt_sq pr.le]
  have : Real.sqrt q ≠ 0 := by positivity
  field_simp

lemma aspect_pace {s : Stencil} (hs : Sized s) (c d : Clocks) (j : Legs)
    {r} (hr : Hub r) (k i) :
    aspect E a c s k (rate s E (duetRow b j) (tick d j) / r^2) i =
      pace E c d j i * r * k i := by
  have pq : 0 < rate s E (duetRow b j) (tick d j) :=
    mul_pos (rowPrice_pos ..) (by trop)
  rw [aspect,rate_pace E h s c d i j,pace_sqrt (by rw [pace_apply]; exact speed_pos ..) pq hr.1]

omit h
namespace Kick.Pairing
variable {E} {p o : Dir}

lemma hub_run (n : Pairing (step E) p o) : Hub (run p o) := by trop [n.run_bounds]
lemma hub_walk (n : Pairing (step E) p o) : Hub (walk p o) := by trop [n.walk_bounds]

end Pairing
end Kick

end OAI.NumberTheory.RankCircuits.Crystal.Deck
