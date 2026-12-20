module

public import OAI.NumberTheory.ShaAV.SF.Activation.Account
public import OAI.NumberTheory.ShaFiniteness.Activation.Eligible
public import OAI.NumberTheory.ShaFiniteness.Gauge.Proof
public import OAI.NumberTheory.ShaAV.SF.Jets.Pool

/- Modified from ShaFiniteness.Activation.Voucher; see also credits in ShaFiniteness. -/

/-!
# Simultaneous choice of probe and budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation

open OAI.NumberTheory.RankCircuits EC NSA Growth
open Gauge.Ramp ParamV

variable {u : ParamV}

/-- The probe, ordinary ports, Fekete port, and mesh. -/
structure VoucherV (d : ActDataV u) (q : ℚ) where
  w : Jets.WorkshopV d (scale q)
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ w.gauge.J
  fine : u.P ^ (100 * A) ≤ (N : ℝ) * slack d.script

attribute [instance] VoucherV.pos

namespace VoucherV

variable (d : ActDataV u) (q : ℚ)

lemma sized : Sized d.n (u.k d.n (scale q)) (scale q * u.L ^ 2) :=
  u.k_sized d.large (scale_pos q)

instance : Nonempty (VoucherV d q) := by
  obtain ⟨w⟩ := Jets.WorkshopV.nonempty d (scale_pos q)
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

lemma mesh_large (v : VoucherV d q) : u.P ^ (100*A) ≤ v.N :=
  v.fine.trans (mul_le_of_le_one_right (by positivity) (slack_le _))

def plan (v : VoucherV d q) : Budget.Plan u.base d.script q where
  g := v.w.gauge
  ok := v.w.gauge.ok
  lo := (sized d q).lower
  hi := (sized d q).upper.trans_eq (by standardize; ring)
  N := v.N
  many := v.many
  dvd := v.dvd
  fine := le_trans (by money) v.fine

end VoucherV

/-- Account for a voucher family. -/
def accountV {d : ActDataV u} (v : ∀ q, VoucherV d q) : AccountV d where
  bill q := (v q).plan.bill
  isFee q := (v q).plan.bill_isFee
  congr {_} := (v _).plan.bill_congr
  opening hC ho q := (v q).plan.opening hC ho

end OAI.NumberTheory.ShaFiniteness.Activation
