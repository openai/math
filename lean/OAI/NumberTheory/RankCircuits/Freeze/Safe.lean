/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Torch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square

variable {z : Archive}


/-- Swarm watched at specified width. -/
@[internal] def Signal (r : ℝˢ) (u : Swarm z) : Prop :=
  ∀ σ i, Watch r (u σ i)

/-- Safe for cold slots, far under cost caps. -/
@[internal] def Safe (u : Swarm z) : Prop := Signal (Q 100000000) u

variable {r : ℝˢ} {u : Swarm z} (T : Torch z)

theorem Signal.mono (h : Signal r u) {s : ℝˢ} (e : r ≤ s) : Signal s u :=
  fun σ i => (h σ i).mono e

theorem Signal.safe (h : Signal r u) (e : r ≤ Q 100000000) : Safe u := h.mono e

theorem signal_uniform {v : Vibe z} (h : ∀ i, Watch r (v i)) :
    Signal r (uniform v) := by intro σ i; rw [uniform_apply]; exact h i

theorem Signal.full (h : Signal r u) (σ) :
    z.main.Full (T.branch u σ) := by
  rw [T.branch_apply]; exact T.keys.cast_full fun i => (h σ i).lit

theorem Signal.clear (h : Signal r u) (σ) :
    NF.Clears (T.branch u σ) (bill z.E) (fee z.E + pencilWidth*r) := by
  rw [T.branch_apply]; exact T.keys.cast_clear (h σ)

theorem Signal.price (h : Signal r u) :
    z.main.priceB (T.branch u) ≤ r + fee z.E / pencilWidth := by
  have w : 0 < pencilWidth := by trop
  unfold Params.priceB
  rw [z.main_n,pencilWidthN_cast]
  exact (div_le_div_of_nonneg_right (NF.total_le_of_clears (h.clear T)) w.le).trans_eq
    (by field_simp; ring)

theorem Signal.price_st (h : Signal r u) :
    z.main.priceB (T.branch u) ≤ₐ[z.main.G.v] r := by trop [h.price T]

theorem Safe.price (h : Safe u) :
    z.main.priceB (T.branch u) ≤ z.main.d.v := by trop [Signal.price T h]

theorem Safe.cheap (h : Safe u) : z.main.CheapB (T.branch u) := by trop [h.price T]

theorem Signal.cleared_ok (h : Signal r u) :
    z.main.OkB (bill z.E • T.branch u) := by
  intro σ
  rw [show (bill z.E • T.branch u) σ = bill z.E • T.branch u σ by standardize; rfl]
  exact (h.clear T σ).integral

private theorem htB_le (s : Station) (b : s.k.K) (A : s.branch) (t : ℝˢ)
    (h : ∀ σ, NF.ht (b • A σ) ≤ t) : s.htB (b • A) ≤ t / s.n := by
  unfold Params.htB
  refine div_le_div_of_nonneg_right ?_ (by trop)
  standardize with h
  exact ciSup_le h

theorem Signal.cleared_ht (h : Signal r u) :
    z.main.htB (bill z.E • T.branch u) ≤ₐ[z.main.G.v] r := by
  have g := htB_le z.main _ _ _ (fun σ => (h.clear T σ).ht)
  rw [z.main_n,pencilWidthN_cast] at g
  have w : 0 < pencilWidth := by trop
  rw [add_div,mul_div_cancel_left₀ _ w.ne'] at g
  trop

/-- Step range well within safety. -/
@[internal] def Tunable (k : Steps z) : Prop :=
  ∀ i, |(k i:ℝˢ)| ≤ shearBase * Q 80000000

namespace Torch

/-- Ticket at the usual marker coarsening. -/
@[internal, trop_unfold] def stub (j : ℤˢ) : ℝˢ := ticket z.E T.level T.c j

theorem stub_formula (j : ℤˢ) :
    T.stub j = (rank z.E * ((j:ℝˢ)/shearBase)^2 / T.eta) * (1+1/S) := by
  unfold stub c eta
  rw [ticket_eq,labelCost_ver]; ring

theorem stub_small {k : Steps z} (h : Tunable k) (i) :
    T.stub (k i) ≤ Q 100000000 := by rw [stub_formula]; trop only [h i]

theorem pivot_signal (k : Steps z) : Signal 0 (T.pivot k) := by
  intro σ i; rw [pivot_apply]; exact chip_watch _

theorem flag_signal {k : Steps z} (h : ∀ i, T.stub (k i) ≤ r) :
    Signal r (uniform (T.flag k)) :=
  signal_uniform fun i => by
    rw [flag_apply]; exact (watch_mark_ticket _ T.c_dvd _).mono (h i)

theorem rock_signal {k : Steps z} (h : ∀ i, T.stub (k i) ≤ r) :
    Signal r (T.rock k) := by
  intro σ i
  rw [rock_apply]; exact (watch_tilt_ticket _ T.c_dvd _ _).mono (h i)

theorem pivot_safe (k : Steps z) : Safe (T.pivot k) :=
  (T.pivot_signal k).safe (by trop)

theorem flag_safe {k : Steps z} (h : Tunable k) : Safe (uniform (T.flag k)) :=
  T.flag_signal (T.stub_small h)

theorem rock_safe {k : Steps z} (h : Tunable k) : Safe (T.rock k) :=
  T.rock_signal (T.stub_small h)

end Torch

theorem watch_one {E : EC.Env} : Watch 0 (1 : Wave E) :=
  chip_zero (E := E) ▸ chip_watch 0

theorem safe_one : Safe (1 : Swarm z) := by
  intro σ i
  rw [NF.stack_one,NF.rows_one]
  exact watch_one.mono (by trop)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
