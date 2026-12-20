module

public import OAI.NumberTheory.ShaFiniteness.Activation.Account
public import OAI.NumberTheory.ShaFiniteness.Activation.Eligible
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.ShaFiniteness.Jets.Pool

/-!
# Simultaneous choice of probe and budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation

open OAI.NumberTheory.RankCircuits EC NSA Growth
open Gauge.Ramp Param

variable {E : Geo} {u : Param}

/-- The probe, ordinary ports, Fekete port, and mesh. -/
structure Voucher (d : ActData E u) (q : ℚ) where
  w : Jets.Workshop d (scale q)
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ w.gauge.J
  fine : u.P ^ (100 * A) ≤ (N : ℝ) * slack d.script

attribute [instance] Voucher.pos

namespace Voucher

variable (d : ActData E u) (q : ℚ)

lemma sized : Sized d.n (u.k d.n (scale q)) (scale q * u.L ^ 2) :=
  u.k_sized d.large (scale_pos q)

instance : Nonempty (Voucher d q) := by
  obtain ⟨w⟩ := Jets.Workshop.nonempty d (scale_pos q)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (u.P ^ (100 * A) / slack d.script) (show (1:ℝ)<2 by norm_num)
  let N := 64 * 2 ^ m
  have hp : PowTwo (std N) := PowTwo.std
    ⟨6 + m, by rw [pow_add]; rfl⟩
  have : NeZero N := ⟨by dsimp [N]; positivity⟩
  refine ⟨⟨w, N, dvd_mul_right .., ?_, ?_⟩⟩
  · refine hp.dvd (sized d q).dyadic ?_
    change std N ≤ u.k d.n (scale q)
    suffices h : std (N : ℝ) ≤ (u.k d.n (scale q) : ℝˢ) by
      standardize with h
      exact_mod_cast h
    trop [(sized d q).large]
  · rw [← div_le_iff₀ (slack_pos _)]
    refine hm.le.trans ?_
    unfold N
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

variable {d q}

def plan (v : Voucher d q) : Budget.Plan u d.script q where
  g := v.w.gauge
  ok := v.w.gauge.ok
  lo := (sized d q).lower
  hi := (sized d q).upper.trans_eq (by standardize; ring)
  N := v.N
  many := v.many
  dvd := v.dvd
  fine := v.fine

end Voucher

/-- Account for a voucher family. -/
def account {d : ActData E u} (v : ∀ q, Voucher d q) : Account d where
  bill q := (v q).plan.bill
  isFee q := (v q).plan.bill_isFee
  congr {_} := (v _).plan.bill_congr
  opening hC ho q := (v q).plan.opening hC ho

end OAI.NumberTheory.ShaFiniteness.Activation
