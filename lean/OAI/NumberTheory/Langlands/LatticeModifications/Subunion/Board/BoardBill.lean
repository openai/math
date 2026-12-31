module

public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Subunion.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony

/-!
# The subunion bill

ABI for symbolic subunion refinement and cost control.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Subunion
open Peak

namespace Board

variable {α : Type} {a : Regalia α}
  {Q : Desk} {J : Type} (b : Board a Q J)
  {σ : Type} {L : Lab σ} {d : Direction L}

/-- The canonical bill. -/
def bill (t : Finset J) : Bill Q := ⟨J,t,fun s => (b.post s).script⟩

/-- Entry is properly posted. E.g. transport the unary postings
along links to the joint ones, via `Post.Holds.forward`. -/
structure Posted {t} {p : Invoice d} (l : (b.bill t).Entry p)
    (k : d.desk.Hom Q) : Prop where
  eligible : p.Eligible
  sub (i) : i ∈ p.s → l.mark i ⊆ (t : Set J)
  holds (i) : i ∈ p.s →
    (b.post (l.mark i)).Holds (k.script (p.script i))

/-- Covered colors. -/
def Sees {t} {p : Invoice d} (l : (b.bill t).Entry p) (j : J) :=
  ∃ i ∈ p.s, j ∈ l.mark i

structure Paid (d : Direction L) (b : Board a d.desk J) (t : Finset J)
    (r : ℝ) (y : d.desk.ι → ℝ) : Prop where
  valid : b.Valid
  pos : 0 < r
  nn : d.cone.NN y
  free (i) : d.cone.Fits (r • b.h i) y
  pay (s : Set J) : s ⊆ t → d.cone.Le (r • d.desk.v (b.f s)) y

end Board

/-!
In proof module `BillProof`:

* `Board.Posted.good` proves `Entry.Good`.
* `Board.Paid.bill_valid`: if two entries are posted and each element of
  `t` is seen on at least one side, `Bill.Valid` with budget `⟨tag a k,r⟩`.

Thus for `Peak.Balanced`, additionally prove the weight condition.
-/

end OAI.NumberTheory.Langlands.LatticeModifications.Subunion
