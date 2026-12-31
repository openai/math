module

public import OAI.NumberTheory.Langlands.LatticeModifications.Acoustic.Accents
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race

/-!
# Simultaneous calibration of badge widths

A badge in a tray has a prescribed width (`chip.width`) and actual worker
measurement (`Acoustic.width`, using all workers). We price the discrepancy
and even include a budget for scanner rows. The sum of errors on the entire
tray tends to zero, and is eventually smaller than each prescribed width
on that tray.

For interpretation in terms of jump lengths see `Acoustic.paidLength_eq`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WidthSum

open Supply Filter
open scoped Topology

variable {Leg : Type} [Fintype Leg]

lemma worker_ge (c : ClockData Leg) (x : Chip) (m : Micro) :
    x.width ≤ Acoustic.width c x m ⊤ := by
  simpa only [WorkerSet.widthAt_top, mul_one] using (Acoustic.width_range c x m ⊤).1

lemma worker_tendsto (c : ClockData Leg) (x : Chip) {I : Type} {U : UFrame I} {m : I → Micro}
    (hm : BigMicro U m) :
    Tendsto (fun i => Acoustic.width c x (m i) ⊤) U.f (𝓝 x.width) := by
  have he : Tendsto (fun i => Real.exp (-(m i).M)) U.f (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  have ht := (he.const_add 1).const_mul x.width
  rw [add_zero, mul_one] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i => worker_ge ..)
    (fun i => ?_)
  simpa only [WorkerSet.widthAt_top, mul_one] using (Acoustic.width_range c x (m i) ⊤).2

variable {c : ClockData Leg} (h : Chassis c)

def scannerPrice (x : Chip) (m : Micro) (r : h.ScannerRow) : ℝ :=
  m.M ^ 2 * (h.rate x m none r).val * x.leafAmp m none

lemma scannerPrice_pos (x : Chip) (m : Micro) (r : h.ScannerRow) :
    0 < scannerPrice h x m r :=
  mul_pos (h.wt_pos x m none r) (x.leafAmp_pos ..)

/-- Scan at a jump, same convention as the worker payments in `Acoustic.paidLength`. -/
lemma scannerPayment (x : Chip) (m : Micro) (r : h.ScannerRow) (t : c.Color) (j : c.Jump) :
    m.M ^ 2 * (h.rate x m none r).val * x.leafAmp m none *
      Real.exp (c.variantColor t (h.variant m none r) j - h.shift m none r) =
    scannerPrice h x m r * c.len t j := by
  rw [Chassis.shift, sub_zero]
  rfl

def error (x : Chip) (m : Micro) : ℝ :=
  (Acoustic.width c x m ⊤ - x.width) + ∑ r, scannerPrice h x m r

lemma error_nonneg (x : Chip) (m : Micro) : 0 ≤ error h x m :=
  add_nonneg (sub_nonneg.mpr (worker_ge c x m))
    (Finset.sum_nonneg fun _ _ => (scannerPrice_pos ..).le)

variable {I : Type} {U : UFrame I}

lemma error_tendsto (x : Chip) {m : I → Micro} (hm : BigMicro U m) :
    Tendsto (fun i => error h x (m i)) U.f (𝓝 0) := by
  have hs (r : h.ScannerRow) : Tendsto (fun i => scannerPrice h x (m i) r) U.f (𝓝 0) :=
    Acoustic.scanner x h hm r
  have hz := ((worker_tendsto c x hm).sub_const x.width).add
    (tendsto_finsetSum Finset.univ (fun r _ => hs r))
  rw [Finset.sum_const_zero, sub_self, add_zero] at hz
  exact hz

def total (T : Tray) : ℝ :=
  ∑ b ∈ T.badges, error h b.chip (T.micro b)

lemma total_race {T : Tray} {t : I → Tray} (ht : T.Race U t) :
    Tendsto (fun i => total h (t i)) U.f (𝓝 0) ∧
      (∀ᶠ i in U.f, ∀ b ∈ (t i).badges, total h (t i) < b.chip.width) := by
  have hz : Tendsto (fun i => total h (t i)) U.f (𝓝 0) := by
    have H := tendsto_finsetSum T.badges (fun b hb => error_tendsto h b.chip (ht.flight.big b hb))
    rw [Finset.sum_const_zero] at H
    apply H.congr'
    filter_upwards [ht.sync] with i hi
    rw [total, hi.badges]
  constructor
  · exact hz
  have he : ∀ᶠ i in U.f, ∀ b ∈ T.badges, total h (t i) < b.chip.width :=
    (eventually_all_finset _).mpr (fun b _ => hz.eventually (gt_mem_nhds b.chip.width_pos))
  filter_upwards [ht.sync, he] with i hi hi'
  rwa [← hi.badges]

theorem total_inner {D : Deck U} (v : D.Valid) :
    ∀ᶠ i in U.f, Tendsto (fun j => total h (D.tray j)) (D.epoch.inn i).f (𝓝 0) ∧
      (∀ᶠ j in (D.epoch.inn i).f, ∀ b ∈ (D.tray j).badges, total h (D.tray j) < b.chip.width) :=
  v.race.mono (fun _ => total_race h)

theorem total_outer {D : Deck U} (v : D.Valid) :
    Tendsto (fun i => total h (D.tray i)) U.f (𝓝 0) ∧
      (∀ᶠ i in U.f, ∀ b ∈ (D.tray i).badges, total h (D.tray i) < b.chip.width) := by
  constructor
  · intro s hs
    change ∀ᶠ i in U.f, total h (D.tray i) ∈ s
    exact D.epoch.eventually_iff.mpr ((total_inner h v).mono (fun _ hi => hi.1 hs))
  · exact D.epoch.eventually_iff.mpr ((total_inner h v).mono (fun _ hi => hi.2))

end OAI.NumberTheory.Langlands.LatticeModifications.WidthSum
