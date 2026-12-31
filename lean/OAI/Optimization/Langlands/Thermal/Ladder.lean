module

public import OAI.Optimization.Langlands.Thermal.Shrink

/-!
# Across the scales
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

namespace Climate

variable (C : Climate)

def η (n : ℕ) := 1 / C.p ^ n

theorem ηpos (n) : 0 < C.η n := one_div_pos.mpr (pow_pos C.ppos _)

theorem low (i j) (h : i < j := by decide) : 10 * C.η j ≤ C.η i := by
  unfold η
  rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos C.ppos _) (pow_pos C.ppos _), mul_one, one_mul]
  exact C.high h

theorem down (i j k) (h : i + k = j := by decide) : C.p^i * C.η j = C.η k := by
  rw [← h]
  unfold η
  rw [pow_add, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos C.ppos _).ne',
    one_mul, one_div]

def rung (n : ℕ) := 1 / (1+C.θ)^n

theorem rung_pos (n) : 0 < C.rung n := by have := C.θpos; unfold rung; positivity

theorem step (n) : C.rung (n+1) ≤ C.rung n ∧ C.rung n * C.r < C.rung (n+1) := by
  have e : C.rung (n+1) = C.rung n / (1+C.θ) := by rw [rung, pow_succ, rung, div_div]
  have k := C.rung_pos n
  have := C.θpos
  rw [e, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  unfold r
  constructor
  · linarith [mul_pos k this]
  · linarith [mul_pos k (mul_pos this this)]

def last := C.rung (2*C.P^74)

theorem last_pos : 0 < C.last := C.rung_pos _

theorem reach : C.N * C.last ≤ C.η 40 := by
  have b : 2 ≤ (1+C.θ)^(C.P^34) := by
    have l := one_add_mul_le_pow (show -2 ≤ C.θ by linarith [C.θpos]) (C.P^34)
    rw [Nat.cast_pow, ← show C.p = C.P from rfl, θ, one_div,
      mul_inv_cancel₀ (pow_pos C.ppos _).ne'] at l
    norm_num at l
    simpa [θ] using l
  have h : (C.N : ℝ) ≤ (1+C.θ)^(C.P^74) := by
    rw [C.hN, Nat.cast_pow, Nat.cast_ofNat,
      show C.P^74 = C.P^34 * C.P^40 from pow_add _ 34 40, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) b _
  have k : C.p^40 ≤ C.N := by
    rw [C.hN]
    unfold p
    exact_mod_cast (Nat.lt_two_pow_self (n := C.P^40)).le
  have nn := add_pos zero_lt_one C.θpos
  rw [last, rung, η, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (pow_pos nn _) (pow_pos C.ppos _), one_mul,
    two_mul, pow_add]
  exact mul_le_mul h (k.trans h) (pow_pos C.ppos _).le (pow_pos nn _).le

end Climate

namespace Pulse

variable (s : Pulse P W)

theorem twin (g : s.Good) (hc : 0 < c) (cd : c ≤ d) (near : d*C.r < c) :
    (s.twist c P.tail).d2 (s.twist d P.tail) ≤ 2*C.η 107 := by
  have hd := hc.trans_le cd
  have short (x : ℝ) (h : x^2 ≤ 3*C.ε) : x ≤ C.η 107 := by
    apply le_of_sq_le_sq (h.trans ?_) (C.ηpos _).le
    have e : (C.η 107)^2 = C.η 214 := by
      unfold Climate.η
      rw [div_pow, one_pow, ← pow_mul]
    rw [e]
    change 3 * C.η 1000 ≤ _
    linarith [C.low 214 1000, C.ηpos 1000]
  apply (Score.d2_triangle (s.twist_mint hc P.tail) (s.mint hd P.tail.inwards).l2
    (s.twist_mint hd P.tail)).trans
  rw [Score.d2_comm (s.read ..), two_mul]
  exact add_le_add (short _ (s.almost g hc cd near))
    (short _ (s.almost g hd le_rfl (mul_lt_of_lt_one_right hd C.rone)))

theorem descend (g : s.Good) (n : ℕ) :
    (s.twist (C.rung n) P.tail).d2 (s.twist 1 P.tail) ≤ n*(2*C.η 107) := by
  induction n with
  | zero => simp [Climate.rung]
  | succ n ih =>
    apply (Score.d2_triangle (s.twist_mint (C.rung_pos _) P.tail)
      (s.twist_mint (C.rung_pos n) P.tail) (s.twist_mint zero_lt_one P.tail)).trans
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add (s.twin g (C.rung_pos _) (C.step n).1 (C.step n).2) ih

theorem span (g : s.Good) : (s.pick C.last).d2 (s.pick 1) ≤ C.η 32 := by
  have d : (s.twist C.last P.tail).d2 (s.twist 1 P.tail) ≤ 4*C.η 33 := by
    apply (s.descend g (2*C.P^74)).trans_eq
    push_cast
    rw [← C.down 74 107 33]
    unfold Climate.p
    ring
  have e : C.θ * C.p = C.η 33 := by simpa [mul_comm, Climate.θ, Climate.η] using C.down 1 34 33
  have a := s.twist_mint C.last_pos P.tail
  have b := s.twist_mint zero_lt_one P.tail
  have i := (s.pick_mint C.last_pos).l2
  have j := (s.pick_mint zero_lt_one).l2
  linarith [Score.d2_triangle i a j, Score.d2_triangle a b j, s.untwist C.last_pos,
    s.untwist zero_lt_one, C.low 32 33, C.ηpos 33,
    Score.d2_comm (s.pick C.last) (s.twist C.last P.tail)]

end Pulse
end OAI.Optimization.Langlands.Thermal

