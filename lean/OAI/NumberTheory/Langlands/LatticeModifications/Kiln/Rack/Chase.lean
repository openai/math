module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Hits
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Dust
import Mathlib.Tactic.Linarith

/-!
# Chasing the binary cube
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open CategoryTheory.Langlands
open Dust
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

variable {α : Type} [DecidableEq α] {J : Finset α}

/-- Entry data of a stacked differential. -/
structure Rack (J : Finset α) (E X : N) (V W : Pair J → N) where
  lo : ∀ i, Mor (X ⊗ₒ E) (W i ⊗ₒ E)
  hi : ∀ i, Mor (X ⊗ₒ E) (W i ⊗ₒ E)
  side : ∀ i, Mor (V i ⊗ₒ E) (W i ⊗ₒ E)

variable {E D : N} {V W : Pair J → N}

namespace Rack

def row (R : Rack J E X V W)
    (p : Bits J → Mor D (X ⊗ₒ E)) (q : ∀ i, Mor D (V i ⊗ₒ E)) (i : Pair J) :
    Mor D (W i ⊗ₒ E) :=
  (p i.lo ≫ₐ R.lo i) - (p i.hi ≫ₐ R.hi i) + (q i ≫ₐ R.side i)

variable {G}

/-- Corner tests. -/
structure Tested (R : Rack J E X V W) (r : Rail G X) (a : ∀ i, Band G (V i))
    (b : ∀ i, Screen G (W i)) (e : ℝ) : Prop where
  low i : Low r (b i) J.card (R.lo i) e
  high i : High r (b i) J.card (R.hi i) e
  side i : Side (a i) (b i) (R.side i) e

variable {R : Rack J E X V W} {r : Rail G X} {a : ∀ i, Band G (V i)}
  {b : ∀ i, Screen G (W i)} {e : ℝ}
variable {k : G.c.Cut D} {p : Bits J → Mor D (X ⊗ₒ E)} {q : ∀ i, Mor D (V i ⊗ₒ E)}

lemma Tested.sends (h : R.Tested r a b e)
    (hp : ∀ z, G.Hits k (p z) (G.c.wr r.cut E) 0)
    (hq : ∀ i, G.Hits k (q i) (G.c.wr (a i).cut E) 0)
    (i : Pair J) :
    G.Hits k (R.row p q i) (G.c.wr (b i).cut E) (3*e) :=
  ((((hp _).seq (h.low i).sends).sub ((hp _).seq (h.high i).sends)).add
    ((hq i).seq (h.side i).sends)).up (by linarith only)

private lemma card (i : Pair J) :
    i.hi.val.card = i.lo.val.card + 1 := by
  rw [← i.mates.eq, Finset.card_insert_of_notMem i.mates.notMem]

private lemma small (i : Pair J) : i.lo.val.card < J.card :=
  (card i ▸ Finset.card_le_card i.hi.sub : i.lo.val.card + 1 ≤ J.card)

private lemma ex_lo {z : Bits J} (h : z ≠ Bits.top J) :
    ∃ i : Pair J, i.lo = z := by
  have : ¬ J ⊆ z.val := fun w => h (Subtype.ext (z.sub.antisymm w))
  obtain ⟨j,hj,hz⟩ := Finset.not_subset.mp this
  exact ⟨⟨j, z, ⟨insert j z.val, Finset.mem_powerset.mpr
    (Finset.insert_subset hj z.sub)⟩, ⟨hz,rfl⟩⟩, rfl⟩

private lemma ex_hi {z : Bits J} (h : z.val.card ≠ 0) :
    ∃ i : Pair J, i.hi = z := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨⟨j, ⟨z.val.erase j, Finset.mem_powerset.mpr
    ((Finset.erase_subset ..).trans z.sub)⟩,
    z, ⟨Finset.notMem_erase _ _, Finset.insert_erase hj⟩⟩, rfl⟩

variable (he : 0 ≤ e) (h : R.Tested r a b e)
  (hp : ∀ z, G.Hits k (p z) (G.c.wr r.cut E) 0)
  (hq : ∀ i, G.Hits k (q i) (G.c.wr (a i).cut E) 0)
  (htop : G.Hits k (p (Bits.top J)) (G.c.wr (r.atK J.card) E) 0)
  (hd : ∀ i, G.Hits k (R.row p q i) (G.c.wr (b i).base E) 0)

def cap (J : Finset α) : ℝ := 3 * J.card + J.card*(3 * J.card+3)

include h hp hq htop hd

private lemma down (z : Bits J) :
    G.Hits k (p z) (G.c.wr (r.atK z.val.card) E) (3*((J.card:ℝ) - z.val.card)*e) := by
  induction hn : J.card - z.val.card using Nat.strong_induction_on generalizing z with
  | h n ih =>
    by_cases hz : z = Bits.top J
    · subst z
      exact htop.up (by simp [Bits.top])
    obtain ⟨i,rfl⟩ := ex_lo hz
    have prior := ih _ (by have := small i; rw [card i]; omega) i.hi rfl
    rw [card i, Nat.cast_add, Nat.cast_one] at prior
    have u := prior.seq ((h.high i).shifts _ (small i))
    have v := (hq i).seq (h.side i).shifts
    have w := (hd i).mono (G.c.wr_mono (b i).base_off)
    have get := u.add ((w.sub v).mono (G.c.wr_mono ((b i).off_le _)))
    rw [row, add_sub_cancel_right, add_comm, sub_add_cancel] at get
    exact (((h.low i).shifts _ (small i)).hit (hp _) get).up (by linarith only)

include he

private lemma down' (z : Bits J) :
    G.Hits k (p z) (G.c.wr (r.atK z.val.card) E) (3*J.card*e) := by
  refine (down h hp hq htop hd z).up (mul_le_mul_of_nonneg_right ?_ he)
  linarith only [Nat.cast_nonneg (α := ℝ) z.val.card]

private lemma up (z : Bits J) :
    G.Hits k (p z) (G.c.wr r.base E)
      ((3*J.card + z.val.card*(3*J.card+3))*e) := by
  induction hn : z.val.card using Nat.strong_induction_on generalizing z with
  | h n ih =>
    have prior := down' he h hp hq htop hd z
    by_cases hz : z.val.card = 0
    · rw [hz, r.zero] at prior
      rw [← hn, hz, Nat.cast_zero, zero_mul, add_zero]
      exact prior
    obtain ⟨i,rfl⟩ := ex_hi hz
    rw [card i] at hn prior
    have u := (ih _ (by omega) i.lo rfl).seq (h.low i).base
    have v := (hq i).seq (h.side i).shifts
    have get := ((u.sub (hd i)).mono (G.c.wr_mono (b i).base_off)).add v
    rw [row, ← sub_sub, sub_add_cancel, sub_sub_cancel] at get
    rw [← hn, Nat.cast_add, Nat.cast_one]
    exact (((h.high i).detects _ (small i)).hit prior get).up (by linarith only)

lemma Tested.dawn (z : Bits J) :
    G.Hits k (p z) (G.c.wr r.base E) (cap J * e) := by
  refine (up he h hp hq htop hd z).up (mul_le_mul_of_nonneg_right ?_ he)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card z.sub)) (by positivity))

lemma Tested.dusk (i : Pair J) :
    G.Hits k (q i) (G.c.wr (a i).base E) ((2*cap J + 3) * e) := by
  have u := (h.dawn he hp hq htop hd i.lo).seq (h.low i).base
  have v := (h.dawn he hp hq htop hd i.hi).seq (h.high i).base
  have get := (hd i).sub (u.sub v)
  rw [row, add_sub_cancel_left] at get
  exact ((h.side i).detects.hit (hq _) get).up (by linarith only)

end Rack
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
