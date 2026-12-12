module

public import OAI.Yamabe.TorusCap.Chambers.BoxCover

/-!
Conditions under which a table of wall crossings determines all chamber degrees as
multiples of one primary degree.
-/

namespace OAI

@[expose] public section

namespace Yamabe.TorusCap.Chambers.Certificate
open Yamabe.Monopole

def live (f : Floors) : Bool :=
  (0 ≤ f (.inr (0, 1, 0)) && 0 ≤ f (.inr (0, 1, 1))) &&
  (0 ≤ f (.inr (1, 0, 0)) && 0 ≤ f (.inr (1, 0, 1))) &&
  (-1 ≤ f (.inr (1, 2, 0)) && -1 ≤ f (.inr (1, 2, 1))) &&
  0 ≤ f (.inl (0, 1, 0)) && 0 ≤ f (.inl (0, 0, 1))

def color (f : Floors) : ℤ :=
  if live f then
    if 0 ≤ f (.inl (0, 1, 1)) then 2 else 1
  else 0

def Primary (b : Chamber) : Prop :=
  ∀ t ∈ smallBox, ∃ c : Chamber,
    t ∈ c.cell ∧
    (color c.floor = 1 → c = b) ∧
    (∀ d : Chamber → ℤ, SatisfiesComparisons d → d c = color c.floor * d b)

/-! ## Certificate and checks -/

inductive Key (m : ℕ)
  | row (i : Fin m)
  | primary
  | secondary

structure Data (m : ℕ) where
  exists_pathRelations : Fin m → Sample × Instruction m
  primary : Sample
  secondary : Sample
  partner : Fin m
  tree : Tree (Key m)

/-- Comparison at (1,1,0,0)/4 in turns. -/
def special : Crossing :=
  ⟨⟨6, 6, 0, 0⟩, 2, 2, ![.inl (0, 1, 0), .inl (0, 1, 1)]⟩

namespace Data

variable {m : ℕ} (D : Data m)

def sample : Key m → Sample
  | .row i => (D.exists_pathRelations i).1
  | .primary => D.primary
  | .secondary => D.secondary

def keys : Fin 3 → Key m := ![.row D.partner, .primary, .secondary]

def rowCheck (i : Fin m) : Bool :=
  let x := D.sample (.row i)
  x.inside && color x.floors == 0 &&
    Instruction.check (fun j => D.sample (.row j)) i (D.exists_pathRelations i).2

def specialWallCheck : Bool :=
  (D.primary.inside && color D.primary.floors == 1) &&
  (D.secondary.inside && color D.secondary.floors == 2) &&
  special.check (fun k => D.sample (D.keys k))

/-! ## Soundness -/

theorem primary_of_checks
    (hr : allFin D.rowCheck = true)
    (ho : D.specialWallCheck = true)
    (htree : D.tree.check D.sample Tree.start = true) :
    ∃ b, Primary b := by
  simp only [allFin_true, rowCheck, specialWallCheck, Bool.and_eq_true, beq_iff_eq] at hr ho
  rcases ho with ⟨⟨⟨hp, hp1⟩, hs, hs2⟩, hw⟩
  have hi : ∀ j, (D.sample j).inside = true
    | .row i => (hr i).1.1
    | .primary => hp
    | .secondary => hs
  let c (j) := (D.sample j).chamber (hi j)

  -- The ledger justifies all its zeros in order.
  have vanish (d : Chamber → ℤ) (hd : SatisfiesComparisons d) (i : Fin m) : d (c (.row i)) = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih => exact Instruction.sound hd _ _ i _ (hr i).2 ih

  -- Signed identity at the special wall.
  have double (d : Chamber → ℤ) (hd : SatisfiesComparisons d) :
      d (c .secondary) = 2 * d (c .primary) := by
    have h : d (c (.row D.partner)) + d (c .secondary) = 2 * d (c .primary) :=
      (special.wallLaw d hd.1 _ (fun k => hi (D.keys k)) hw).2 rfl rfl
    rwa [vanish d hd, zero_add] at h

  refine ⟨c .primary, fun t ht => ?_⟩
  obtain ⟨j, hj⟩ := D.tree.covers_box D.sample hi htree ht
  refine ⟨c j, hj, ?_⟩
  cases j with
  | row i =>
    rw [show color (c (.row i)).floor = 0 from (hr i).1.2]
    exact ⟨by simp, fun d hd => by rw [vanish d hd, zero_mul]⟩
  | primary =>
    rw [show color (c .primary).floor = 1 from hp1]
    simp
  | secondary =>
    rw [show color (c .secondary).floor = 2 from hs2]
    exact ⟨by simp, double⟩

end Data
end Yamabe.TorusCap.Chambers.Certificate

end

end OAI
