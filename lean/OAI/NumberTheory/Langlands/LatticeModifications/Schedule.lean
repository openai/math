module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge
public import OAI.NumberTheory.Langlands.LatticeModifications.Gears
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Scheduled color and score parameters

Badge and word level. Definition `force:word` P4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Leg : Type}

@[ext]
structure Schedule (c : ClockData Leg) where
  side : Supply.Col → Bool
  color : Supply.Col → c.Color
  reference : ℕ → Leg → ℝ
  score : Badge → ℝ

namespace Schedule

variable {c : ClockData Leg} (s : Schedule c)

/-- Strict folded chamber, badgewise (for profile given by `order`). -/
def Strict (p : ℕ) (order : ℕ → Bool → List Leg) (A : Badges) : Prop :=
  ∀ b ∈ A, c.Strict (order b.slot (s.side b.col)) (s.color b.col) ∧
    c.Spread (Real.log p) (s.color b.col)

/-- Score multiplier. -/
def weight (A : Badges) : ℝ :=
  Real.exp (-∑ b ∈ A, s.score b)

lemma weight_pos (A : Badges) : 0 < s.weight A := Real.exp_pos _

positivity_by Schedule.weight _ _ using weight_pos

variable [Fintype Leg] (A : Badges) (b : Badge)

/-- The invariant ratio v / ∏ bᵢₕ^{dₕ}. -/
def ratio : ℝ :=
  c.vol (s.reference b.slot) *
    ∏ j : c.Panel, c.speed (s.color b.col) j ^ c.dim j

lemma ratio_pos : 0 < s.ratio b := by
  exact mul_pos (c.vol_pos _) (Finset.prod_pos fun _ _ => pow_pos (c.speed_pos _ _) _)

positivity_by Schedule.ratio _ _ using ratio_pos

/-- Shape normalization over all slots of the word. -/
def vol : ℝ :=
  ∏ i ∈ A.slots, c.vol (s.reference i)

lemma vol_pos : 0 < s.vol A := Finset.prod_pos fun _ _ => c.vol_pos _

positivity_by Schedule.vol _ _ using vol_pos

/-- Density multiplier σ of `force:units`. -/
def sigma : ℝ :=
  s.weight A / s.vol A

lemma sigma_pos : 0 < s.sigma A := by unfold sigma; positivity

positivity_by Schedule.sigma _ _ using sigma_pos

end Schedule

/-- Part on one slot. -/
abbrev Badges.atSlot (A : Badges) (i : ℕ) : Badges :=
  A.onSlots {i}

namespace Badges

variable {c : ClockData Leg} [Fintype Leg] (A : Badges) (q : Gears)
  (s : Schedule c) (x : Badge → Chip) (m : Badge → Micro)

/-- Sample mass unit p_A (without score multiplier). -/
def mass : ℝ := ∏ b ∈ A, (m b).mass

lemma mass_pos : 0 < A.mass m := Finset.prod_pos fun _ _ => Micro.mass_pos _

positivity_by Badges.mass _ _ using mass_pos

/-- Word rank unit d_A; multi-slot, uses the fastest chip slot by slot. -/
def unit : ℝ :=
  ∏ i ∈ A.slots, q.unit c.totalDim (A.atSlot i) s.ratio x m

lemma unit_pos : 0 < A.unit q s x m :=
  Finset.prod_pos fun _ _ => q.unit_pos _ _ _ _ (fun _ _ => s.ratio_pos _)

positivity_by Badges.unit _ _ _ _ _ using unit_pos

@[simp] lemma mem_atSlot {A : Badges} {i : ℕ} {b : Badge} :
    b ∈ A.atSlot i ↔ b ∈ A ∧ b.slot = i := by simp [atSlot, onSlots]

end Badges
end OAI.NumberTheory.Langlands.LatticeModifications
