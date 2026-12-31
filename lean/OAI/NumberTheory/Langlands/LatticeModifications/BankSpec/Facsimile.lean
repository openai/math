module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpec
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-!
# Approximate zip input

In split coordinates, a bank of states (one state for each lane and wire
within a lane) is specified at the measuring characteristic. To read it
through depth t, it suffices to have a second bank agreeing columnwise through t
capturing the zip recurrence up to depth t/q entrywise.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BankSpec

open FieldSetup Coil Fr Matrix

variable (p : Nat.Primes)

variable {p} {s : BankSpec}

local notation "R" => FrameC p
local notation "P" => (p.val : ℝ)

def Facsimile (D : ℕ) (t : ℝ) (x T : s.Bank R) : Prop :=
  ∃ y : s.Bank R,
    (∀ b e, Mate t (x b e) (y b e)) ∧
    (∀ b e, Twin (t / P ^ D)
      (y b e * T b e) (twist p (-D) (y b e)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Facsimile.mono {D t} {x T : s.Bank R}
    (h : Facsimile D t x T) {t'} (ht : t' ≤ t) : Facsimile D t' x T :=
  let ⟨_,hm,hn⟩ := h
  ⟨_, fun b e => (hm b e).mono ht, fun b e => (hn b e).mono
    (div_le_div_of_nonneg_right ht (by positivity))⟩

lemma Facsimile.stage {D t} {x T : s.Bank R}
    (h : Facsimile D t x T)
    (b : s.shelf ι) {g : Fr p ι}
    (hg : Twin (t / P ^ D) g (twist p (-D) g)) :
    ∃ y, Mate t (g * b.fill x) y ∧
      Twin (t / P ^ D) (y * b.fill T) (twist p (-D) y) := by
  obtain ⟨y,hy,hT⟩ := h
  refine ⟨g * b.fill y, ((Shelf.mate_fill ..).mpr hy).left _, ?_⟩
  rw [mul_assoc, ← map_mul, map_mul (twist _ _)]
  refine hg.mul ?_
  rw [twist, Shelf.map_fill, Shelf.twin_fill]
  exact hT

end OAI.NumberTheory.Langlands.LatticeModifications.BankSpec
