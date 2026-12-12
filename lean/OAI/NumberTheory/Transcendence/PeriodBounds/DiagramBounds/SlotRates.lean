module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparationOrder
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MarkerFunctions
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticGates

/-!
The titles we prepare, e.g. for multiple platter programs on the
same field with common phase conventions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open Seating

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
    {N : ℕ} {Names : Type}

/-- Exactly the titles of one plan, one for each seed slot.
One-block, arithmetic labels via `SectorChart`. -/
abbrev strum (p : Plan a.SectorChart N) (z : V.J × Fin N) :
    WindingLayout (V.oneBlock z.1) a :=
  .single _ _ (p.bin z).g

/-- Requests with possibly many names. -/
abbrev tunes (p : Names → Plan a.SectorChart N) (j : Names × V.J × Fin N) :
    WindingLayout (V.oneBlock j.2.1) a :=
  strum (p j.1) j.2

/-- For `Lineup.length` and slot length. -/
def roomFor (V : Chapel) (N names : ℕ) : ℕ :=
  max N (names * (Nat.card V.J * N))

theorem lineup {D names : ℕ} {k : ℝ} {p : Names → Plan a.SectorChart N}
    (hD : roomFor V N names ≤ D) (hn : Nat.card Names ≤ names)
    (hk : 1 ≤ k) (hp : ∀ x, (p x).Fits k) :
    Lineup k D (tunes p) where
  length := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin]
    exact le_trans (le_trans (Nat.mul_le_mul_right _ hn) (le_max_right ..)) hD
  key _ _ _ _ := Subsingleton.elim ..
  band j := (hp j.1 j.2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((le_max_left ..).trans hD)) (Real.log_nonneg hk))

/-- A single log-size coefficient for the width of one seed across the block range. -/
def seatRate (V : Chapel) (N : ℕ) : ℝ :=
  ∑ j : V.J, Nat.card (V.RankI j × Bool) * (N : ℝ) * |Real.log Digit.val|

lemma seatRate_nonneg : 0 ≤ seatRate V N :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma panel_width {k : ℝ} (hk : 1 ≤ k) (j : V.J)
    {r : Region} (h : r.len ≤ N * Real.log k) :
    width (panel (V.RankI j) r) ≤ seatRate V N * Real.log k := by
  rw [panel, r.width_columns]
  have co : Nat.card (V.RankI j × Bool) * (N : ℝ) * |Real.log Digit.val| ≤ seatRate V N :=
    Finset.single_le_sum
      (f := fun i => Nat.card (V.RankI i × Bool) * (N : ℝ) * |Real.log Digit.val|)
      (fun _ _ => by positivity) (Finset.mem_univ j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right co (Real.log_nonneg hk))
  rw [mul_right_comm _ (abs _), mul_assoc _ (N : ℝ)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) ?_
  gcongr

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
