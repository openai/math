module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Batch

/-!
# Incoming mismatch shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections _root_.MeasureTheory Set

variable {K : Sky} {S : Static} {R : Arith} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : Deck k b F} {A : Alphabet}
variable {L X : Shape K}


open Filter

variable {x : (F.slot L).Cut A} {N : D.Negative x} {ε t σ : ℝ}

variable {ι : Type} [Fintype ι]
variable {d : ι → Shot} {Y : ι → Shape K}

/-- Directed error measured via reversed shots. -/
def direction (d : Shot) {X Y : Shape K}
    (u : (F.slot X).Cut A) (v : (F.slot Y).Cut A) : ℝ :=
  F.hit d.flip v (⊤ : (F.slot X).Cut A) - F.hit d.flip v u

theorem Slice.directed (h : Slice N ε t σ X) (hg : (D L.side).Gathers)
    (hd : Shot.Star d X Y) (hr : ∀ i, (Y i).Regular) (ha : ∀ i, L.Apart (Y i)) :
    ∑ i, direction (d i) ((F.reply X x).ge t) ((F.reply (Y i) x).ge t)
       ≤ crude L X ε σ := by
  rcases isEmpty_or_nonempty ι with _ | ne
  · simpa using h.redeemed_le h.zero
  have hy (i : ι) : Slice N ε t σ (Y i) := { h with reg := hr i, apart := ha i }
  let z := fun i (_ : Unit) => (F.reply (Y i) x).ge t
  have bch : Batch (Y := fun i _ => Y i) (fun i => (d i).flip) X z :=
    { spray := ⟨fun i => (hd.on i).flip.valid, hd.inj⟩
      short := (hd.on ne.some).left
      reg := h.reg
      source_short := fun i _ => (hd.on i).right
      source_reg := fun i _ => hr i
      apart := fun _ _ _ ne => (ne (Subsingleton.elim ..)).elim
      bill := fun i _ => (hy i).bill_finite }
  have hin (i : ι) (j) : ∀ᶠ W in atTop, (D L.side).read (z i j) W ≤ N.j t W := by
    filter_upwards [eventually_ge_atTop (breadth L (Y i) t)] with W hw
    exact (N.meet h.mem (Y i) (ha i) hw).symm.le.trans inf_le_left
  simpa [hits, direction, z, Finset.sum_sub_distrib] using
    h.redeemed_le (h.batch hg bch hin)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
