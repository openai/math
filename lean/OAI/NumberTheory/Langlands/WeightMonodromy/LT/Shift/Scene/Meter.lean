module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Scene
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Horizon.Slope

/-!
# Tape and register sizes; prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

set_option autoImplicit false

open Real _root_.Filter Topology _root_.NumberField Incidence Incidence.Packets Packets.Smooth

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

namespace Scene

variable (x : Scene E K)

local notation "D" => (Module.finrank ℚ E : ℝ)
local notation "rnk" => (Fintype.card x.R.ι : ℝ)

open Horizon

private lemma tape {v : ℝ} {f : ℝ → ℕ}
    (h : day.Rate v (fun T => x.c.base ^ f T)) :
    day.Pace (D*v) (fun T => f T * bps K) := by
  have eq : D * log x.c.base = bps K := by
    simpa only [log_pow, bps] using congrArg log x.c.base_pow_degree
  apply (h.pace.cmul D).congr
  intro T
  rw [log_pow, ← eq]
  ring

theorem short_tape : day.Pace x.P.weight (fun T => x.a T * bps K) :=
  x.tape (x.low_rate day)

theorem long_tape : day.Pace (D*(x.α+12)) (fun T => x.n T * bps K) :=
  x.tape (x.long_rate day)

theorem width_b : day.Pace (rnk*(D*x.P.next)) (fun T => width x.R (x.b T)) :=
  (x.tape (f := x.b) (x.high_rate day)).cmul rnk

theorem width_n : day.Pace (rnk*(D*(x.α+12))) (fun T => width x.R (x.n T)) :=
  x.long_tape.cmul rnk

theorem rod : day.Rate (rnk*(D*(x.α+12))) (fun T => Nat.card (Rod x.R (x.n T))) := by
  refine ⟨Eventually.of_forall fun T => by exact_mod_cast Nat.card_pos, ?_⟩
  exact (x.width_n.congr (g := fun T => log (Nat.card (Rod x.R (x.n T)))) (fun T => by
    rw [Rod, Nat.card_fun, Nat.cast_pow, log_pow, log_word, Nat.card_eq_fintype_card, width])).tends

abbrev Reg (T : ℝ) := Cell (Slot E x.P.k) (x.N T)

theorem multiplier :
    day.Pace (x.P.β+x.P.δ) (fun T => log (Nat.card (ZMod (x.N T)))) := by
  have h : day.Pace (x.P.β+x.P.δ) (fun T => log (x.N T)) := (x.modulus_rate day).pace
  apply h.congr
  intro T
  have : NeZero (x.N T) := ⟨(x.modulus_pos _).ne'⟩
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem register :
    day.Pace (x.P.k*D*(x.P.β+x.P.δ)) (fun T => log (Nat.card (x.Reg T))) := by
  apply (x.multiplier.cmul _).congr
  intro T
  rw [Reg, Cell, Nat.card_fun, Nat.cast_pow, log_pow,
    Nat.card_eq_fintype_card (α := Slot E x.P.k), Fintype.card_prod,
    Fintype.card_fin, axis_card, Nat.cast_mul]

theorem hole :
    day.Pace x.P.hole (fun T => width x.R (x.b T) +
      (log (Nat.card (x.Reg T)) - log (Nat.card (ZMod (x.N T))))) := by
  convert x.width_b.add (x.register.sub x.multiplier) using 1
  rw [Tune.hole, Nat.cast_sub x.P.kslots, Nat.cast_mul, Nat.cast_one]
  ring

def cost := rnk*(D*(x.α+12)) +
  (x.P.k*x.P.weight + x.P.k*D*(x.P.β+x.P.δ)) + D*(x.α+12)

private theorem prod (A B : Type) [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    log (Nat.card (A × B)) = log (Nat.card A) + log (Nat.card B) := by
  rw [Nat.card_prod, Nat.cast_mul, log_mul]
  · exact (show (0:ℝ) < Nat.card A by exact_mod_cast Nat.card_pos).ne'
  · exact (show (0:ℝ) < Nat.card B by exact_mod_cast Nat.card_pos).ne'

theorem cost_pace :
    day.Pace x.cost
      (fun T => log (Nat.card (Total x.R (Fin x.P.k) (x.Reg T) (x.a T) (x.n T)))) := by
  apply ((x.width_n.add ((x.short_tape.cmul x.P.k).add x.register)).add x.long_tape).congr
  intro T
  have : NeZero (x.N T) := ⟨(x.modulus_pos _).ne'⟩
  rw [Total, Active, prod, prod, prod, log_word, log_tape,
    U, Nat.card_fun, Nat.cast_pow, log_pow, log_word,
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]

private theorem bits : day.Pace 0 (fun T => bitsFee x.c x.R (x.n T)) := by
  let := x.rank
  have h := ((day.flat 1).add x.width_n).rate (by
    have p : 0 < D := by exact_mod_cast x.P.degree
    have q := x.long_pos
    positivity)
  simpa only [add_zero, bitsFee] using
    (((day.flat 1).add h.pace).add (day.flat (log (resChar K).val))).add
      (day.flat (2 * log x.c.carry))

theorem fees (C) :
    day.Pace 0 (fun T => laneFee x.c x.R C (x.a T) (x.n T) + goodFee x.c 0) := by
  simpa only [laneFee, zero_mul, sqrt_zero, add_zero, mul_zero] using
    ((x.bits.add (x.bits.geo x.short_tape)).cmul C).add (day.flat (goodFee x.c 0))

private theorem rapid_zero : Tendsto rapid atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_log_atTop)

private lemma late {f : ℝ → ℝ} {b a : ℝ} (h : Tendsto f atTop (𝓝 a)) (ha : a < b) :
    ∀ᶠ T in atTop, f T ≤ b :=
  h.eventually (ge_mem_nhds ha)

theorem ticket {A B ε} (hA : x.cost < A) (hB : x.P.hole < B) (hε : 0 < ε)
    (cross : ∃ C, 0 ≤ C ∧ Tile.Cross.{0} C) :
    ∀ᶠ T in atTop, Ticket x.c x.R x.P.η T (x.a T) (x.b T) (x.n T) x.staff.q
      (Nib.tolls x.c x.P.k) T⁻¹ A B x.P.weight ε
      (Fin x.P.k) (ZMod (x.N T)) (x.Reg T) := by
  obtain ⟨C,hC,cross⟩ := cross
  have target := (x.short_tape.normed.sub_const x.P.weight).abs
  rw [sub_self, abs_zero] at target
  have mark := target.const_mul (Fintype.card (x.R.ι ⊕ Fin x.P.k) : ℝ)
  rw [mul_zero] at mark
  have tail := (x.sharp_rate day).up.small (by linarith only [x.η_lt])
  filter_upwards [eventually_ge_atTop 0,
    late (x.fees C).normed hε,
    late tendsto_inv_atTop_zero hε,
    late (day.flat x.staff.q).normed hε,
    late target hε, late mark hε,
    late x.cost_pace.normed hA, late x.hole.normed hB,
    late (day.flat (10 * log (Nib.tolls x.c x.P.k))).normed hε,
    late rapid_zero hε, late tail hε]
    with T hT h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  refine ⟨x.low hT, x.high hT, ⟨C,hC,cross,h₁⟩, h₂,h₃,h₄,h₅,h₆,h₇,?_,h₈,h₉,h₁₀⟩
  unfold Nib.tolls
  omega

theorem level :
    ∀ᶠ T in atTop, ∃ L, x.staff.L₀ ≤ L ∧ Allowed x.staff.bad 2 T L ∧
      Bridge x.c x.R x.staff.χ x.t x.staff.bad L (x.a T) (x.n T) := by
  obtain ⟨b,hb⟩ := exists_gt ((x.α+12) / log x.c.base)
  filter_upwards [x.staff.later b, eventually_gt_atTop 0,
    late (day.layers_slope x.c.one_lt_base x.long_pos.le) hb] with T h hp h'
  exact h _ _ (x.low hp.le) ((div_le_iff₀ hp).mp h')

end Scene
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
