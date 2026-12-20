module

public import OAI.NumberTheory.ShaAV.MX.Eval.Kit
public import OAI.NumberTheory.ShaAV.MX.Eval.Arithmetic
public import OAI.NumberTheory.ShaAV.MX.RI.Short

/-!
# Integral and short coefficients

At places with unit slack and unit budget, all coefficients of packets
on atoms have absolute value at most one. Above the origin, this holds
simultaneously at every unit-slack place, with corresponding global cost bounds.
-/

public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC

private lemma le_exp_bound (s : Slack) (w : World) : s w ≤ Real.exp s.bound :=
  (s.le_bound w).trans (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

private lemma pow_le (s : Slack) (w : World) (i j : ℕ) :
    (s w ^ i) ^ j ≤ Real.exp (s.bound * i * j) := by
  rw [mul_comm _ (j : ℝ), mul_comm _ (i : ℝ), Real.exp_nat_mul, Real.exp_nat_mul]
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_left₀ (s.nonneg w) (le_exp_bound s w) _

variable [NNData] [EvalKit]
variable {X : AV} [X.Standard] [X.Algebraic] [NeZero X.g]
variable {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ} {l m n : ℕ}

lemma Pole.packet_bound (h : Pole X K b) {x : X} {w : World} {D : ℝ}
    (hb : Budget X b ((2 ^ l : ℕ) • x) w D)
    (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    w.v (MvPowerSeries.coeff d (packet X b l (m+n) x (atom X l m n a))) ≤
      evalRate (evalSlack X) l w D ^ (4 ^ l * m + n + d.degree) := by
  have he := (growthProps X).atom (.inl rfl) h hb a d 0
  simpa [pathPacket_lift] using he

lemma Pole.integral_packet (h : Pole X K b) {x : X} {w : World}
    (hs : evalSlack X w = 1)
    (hb : X.size w ((2 ^ l : ℕ) • x) ≤ w.v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)))
    (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    w.v (MvPowerSeries.coeff d
      (packet X b l (m+n) x (atom X l m n a))) ≤ 1 := by
  simpa [evalRate, hs] using h.packet_bound (budget_one hb) a d

lemma Pole.integral_atomEval (h : Pole X K b) {x : X} {w : World}
    (hs : evalSlack X w = 1)
    (hb : X.size w ((2 ^ l : ℕ) • x) ≤ w.v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x)))
    {ι : Type} {g : ι → X} (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (N : ℕ) (i) (a : Atom X l m n) :
    w.v (atomEval X b l m n N g x i a) ≤ 1 := by
  rw [atomEval_apply]
  apply h.integral_packet hs
  rwa [smul_add, hg, zero_add]

variable [MetricKit] {S : Set Nat.Primes}

lemma Pole.short (h : Pole X K b)
    (hS : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, evalSlack X (.fin e) = 1) (i) :
    Short K S (evalSlack X).bound (b i) where
  mem := h.mem i
  integral e hp := (h.bound' _ i).trans_eq (hS _ hp e)
  bound w := (h.bound' w i).trans (le_exp_bound _ w)

lemma Pole.short_packet [NNTheory] [PathKit] (h : Pole X K b)
    [NumberField K] (hX : X.Defined K)
    (hS : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, evalSlack X (.fin e) = 1)
    {x : X} (hx : X.Rat K x) (he : (2 ^ l : ℕ) • x = 0)
    (a : Atom X l m n) (d : Fin X.g →₀ ℕ) :
    Short K S ((evalSlack X).bound * (l+1) * (4 ^ l * m + n + d.degree))
      (MvPowerSeries.coeff d (packet X b l (m+n) x (atom X l m n a))) := by
  have hb (w : World) : Budget X b ((2 ^ l : ℕ) • x) w 1 := he.symm ▸ h.budget_zero w
  refine ⟨h.packet_mem hX hx a d, fun e hp => ?_, fun w => ?_⟩
  · simpa [evalRate, hS _ hp e] using h.packet_bound (hb (.fin e)) a d
  · refine (h.packet_bound (hb w) a d).trans ?_
    simpa [evalRate] using pow_le (evalSlack X) w (l+1) (4 ^ l * m + n + d.degree)

end SAV.MX
