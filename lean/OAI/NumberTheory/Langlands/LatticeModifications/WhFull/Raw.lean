module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.FullTestPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LoosePaint

/-!
# Raw crossing paths, and wages

Single steps of a crossing at the nominal total width: foils (or their inverses)
between positive wide marked sheets. Two regimes: `false` for strict (from above),
`true` for loose (from either side). A crossing is by convention a **nonempty** path.
See `Desk` below: the year arithmetic API (in particular, such paths preserve wages
for **any** valid receipts, given the sending/filling criterion `Paid` at the width).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

open FullTest

abbrev stamp (j : P.V) (p : RollSheet P) := P.bill.plate (P.key j) p

structure Amber (b : Bool) (S : RollSheet P) : Prop where
  loose : GlintL (station P) P.bill.stamp.mark S
  strict : b = false → Glint (station P) P.bill.stamp.mark S

def Paid (b : Bool) (y : Qty) (Q : Fee P) : Prop :=
  ∀ {S S' : RollSheet P}, Amber P b S → Amber P b S' →
    S.tag.width = y → S'.tag.width = y →
    ∀ (f : MX P.M S.box S'.box), Foil P.U f →
      (f.tape P.v.mask).Sends (station P) Q Q ∧ (f.tape P.v.mask).Fills (station P) Q Q

open scoped Ac

inductive Cross (b : Bool) :
    (S S' : RollSheet P) → (deposit P S ≅ deposit P S') → Prop where
  | step {S S' i} : Amber P b S → Amber P b S' → S.tag.width = S'.tag.width →
      ∀ (f : MX P.M S.box S'.box), Foil P.U f → P.bill.reader.map S S' f = i.hom →
        Cross b S S' i
  | symm {S S' i} : Cross b S S' i → Cross b S' S i.symm
  | trans {S S' S'' i k} : Cross b S S' i → Cross b S' S'' k → Cross b S S'' (i ≪≫ k)

section
variable {P} {b : Bool} {S S' : RollSheet P} {i : deposit P S ≅ deposit P S'}

lemma Amber.of_loose (h : GlintL (station P) P.bill.stamp.mark S) :
    Amber P true S :=
  ⟨h, fun h => by cases h⟩

lemma Cross.inflate (c : Cross P b S S' i) : Cross P true S S' i := by
  induction c with
  | step a a' w f l e => exact .step (.of_loose a.loose) (.of_loose a'.loose) w f l e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

lemma Cross.ends (c : Cross P b S S' i) :
    Amber P b S ∧ Amber P b S' ∧ S.tag.width = S'.tag.width := by
  induction c with
  | step a a' w => exact ⟨a,a',w⟩
  | symm _ ih => exact ⟨ih.2.1,ih.1,ih.2.2.symm⟩
  | trans _ _ ih jh => exact ⟨ih.1,jh.2.1,ih.2.2.trans jh.2.2⟩

end
section

/-- Year API, including the customer-facing statement relating readings.
See also `Season` file for criteria to issue `Paid`. -/
structure Desk (s : ℕ → ℕ) : Prop where
  strict {π} (a : (stock P π).Arsenal s) {j p} (h : (roll P π).live j p) :
    Amber P false (stamp P j p.val)
  legacy {w p} (h : P.bill.roll.live w p) :
    Amber P false (P.bill.plate w p.val)
  loose {π} (a : (stock P π).Arsenal s) {j p} (h : (rollL P π).live j p) :
    Amber P true (stamp P j p.val)
  ticket {b S} (h : Amber P b S) : Nonempty (Ticket P S)
  -- One step.
  foil {b S S'} (h : Amber P b S) (k : Amber P b S')
      (w : S.tag.width = S'.tag.width) {f : MX P.M S.box S'.box} (g : Foil P.U f) :
    ∃ i, Cross P b S S' i ∧ P.bill.reader.map S S' f = i.hom
  loyal {b S S' i Q} (c : Cross P b S S' i) (e : Paid P b S.tag.width Q)
      (u : Ticket P S) (v : Ticket P S') :
    Loyal P S S' i Q u v
  saves {b S S' i Q} (c : Cross P b S S' i) (e : Paid P b S.tag.width Q)
      {Y : Mint P.heart} (y : Y.Good 1)
      {C : Type} [Category.{0} C] {F G : C ⥤ Y.metal.C.Obj} {M ff gg}
      (k : Saves F G M ff gg (Y.up.map i.hom))
      {X} (f : X ⟶ M) (u : Ticket P S) (v : Ticket P S') :
    Shows P Y S Q u (F.map f) ff ↔ Shows P Y S' Q v (G.map f) gg
  same {b S S' i Q} (c : Cross P b S S' i) (e : Paid P b S.tag.width Q)
      {Y : Mint P.heart} {X X' Z Z' : Y.metal.C.Obj} {f : X ⟶ Z} {g : X' ⟶ Z'} {ff gg}
      (k : Oriel.Same (f ≫ ff ≫ Y.up.map i.hom) (g ≫ gg))
      (u : Ticket P S) (v : Ticket P S') :
    Shows P Y S Q u f ff ↔ Shows P Y S' Q v g gg

end

class DeskLaw : Prop where
  desk {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
      (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    Desk P s

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
