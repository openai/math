module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Mixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Gallery
public import OAI.NumberTheory.Langlands.AG.Branch.Defs

/-!
# Mixed readout for an equivariant subbranch or branch
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

section
variable {R : Roster} {S : Shape R} [Subsingleton R.I]

/-- Use any admissible frame and marker precision at the start,
regardless of any brightness threshold on raw data. -/
def startYear {a t m : ℕ} (i : R.I) (h : MarkRange (S.profile i).word a t m) (l : ℕ) :
    Years S a l := by
  have pt : 0 < t := by exact_mod_cast h.pos
  have pm : 0 < m := by exact_mod_cast h.pos.trans_le h.le
  letI : NeZero t := ⟨by omega⟩
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero (m + S.buffer + l) := ⟨by omega⟩
  refine ⟨⟨t,m,m+S.buffer+l⟩, ⟨⟨h.pos.trans_le h.le, ?_⟩, fun j => ?_⟩, Nat.le_add_left ..⟩
  · change (m : ℕ∞) + S.buffer ≤ ((m + S.buffer + l : ℕ) : ℕ∞)
    exact_mod_cast Nat.le_add_right ..
  · rw [Subsingleton.elim j i]
    exact h

end

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
variable (L : SlotLevel (S.profile i).word)

/-- EG reading for arbitrary, even smaller equivariant branch over the room.
This supplements `Mixed`; that law supplies availability and orientations. -/
def Pan : Prop :=
  ∀ {W : Space R.k} {f : W ⟶ Room L} (_ : (roomAct L).gd.Action f)
    (_ : Branch f)
    (D : View R.p R.k R.n R.E) {N} (_ : D.r.High N) {t} (_ : D.Lifts t),
  Good (pb (f ≫ far L) t) ∧
  ∀ [Good D.S] [Good (pb (f ≫ far L) t)] {b : CH D.S}, Duality b D.m →
    ∀ j : ℤ, j < N →
      Set.BijOn
        (fun z : Op f =>
          ((roomOrient L).thenAs z rfl).act (pb.isPullback (f ≫ far L) t) b)
        {z | z.HasDegree j} (grade (pb (f ≫ far L) t) (D.m + depth L - j))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
