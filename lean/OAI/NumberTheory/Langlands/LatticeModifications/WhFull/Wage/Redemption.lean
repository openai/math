module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Parley

/-!
# Warrant from Parley for both testers on strict seeds

Proof file. Through the supplied currency conditions
(at an Age; see Closure for issuance).
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Emission PIT Supply FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  {P : Bonus.Port K T} {s : ℕ → ℕ}

open Bursary
open scoped Ac

/-- Ingredients for Cashier. -/
structure Currency (P : Bonus.Port K T) (s : ℕ → ℕ) : Prop where
  line (c Y) : Y.Good 1 → Nonempty (Line P c Y)
  desk : Desk P s
  parley : Parley P s
  pair (π) : (stock P π).Arsenal s → PairLL P s π
  strict {y A} : Squeezed P A y → Paid P false y A
  issue {y A} : Squeezed P A y → ∃ Q, Renewal (station P) y A Q
  loose {y A Q} : Renewal (station P) y A Q → Paid P true y Q
  agrees {S y A Q} (a : Amber P false S) (w : S.tag.width = y)
    (r : Renewal (station P) y A Q) (u : Ticket P S) :
    u.wage A = u.wage Q

variable (g : Currency P s)
include g

-- Avoid some expensive defeq unfolding on evaluation-gears
attribute [local irreducible] DMap.h

private lemma covered {S} (a : Amber P false S)
    (b : Bool) (u : Ticket P S) {y} (w : S.tag.width = y) (A Q : Fee P) (sq : Squeezed P A y)
    (t : if b then Renewal (station P) y A Q else Q = A) :
    Paid P b S.tag.width Q ∧ u.wage A = u.wage Q := by
  subst y
  cases b
  · change Q = A at t
    exact t.symm ▸ ⟨g.strict sq,rfl⟩
  · exact ⟨g.loose t,g.agrees a rfl t u⟩

private lemma link {c} {Y : Mint P.heart} (y : Y.Good 1) {l : Line P c Y} {q r b}
    (rly : Relay b (home l q) r) (j : P.V) (h : r.live j) (v : Ticket P (r.bill j)) :
    ∃ e : Stern.Eyed P.U P.F P.m c (P.key j),
      e.qty = (r.bill j).tag.width ∧ e.Y = Y ∧ P.bill.test.rank e.p = r.rank ∧
      ∀ A Q, Squeezed P A (r.bill j).tag.width →
        (if b then Renewal (station P) (r.bill j).tag.width A Q else Q = A) →
        ∀ {X} (f : X ⟶ gen P c (P.key j)),
          (Shows P Y (r.bill j) Q v (r.seen.map f) (r.frame j h).hom ↔ e.Shows A (f ≫ 𝟙 _)) := by
  have live := rly.live j h
  have a := g.desk.legacy live
  have cross := rly.cross j h
  have width := cross.ends.2.2
  obtain ⟨u⟩ := g.desk.ticket a
  refine ⟨⟨Y,1,y,l,q,live,u.ok,u.r,u.valid⟩,width,rfl,rly.rank,?_⟩
  intro A Q sq t X f
  change _ ↔ Shows P Y ((home l q).bill j) A u ((home l q).seen.map (f ≫ 𝟙 _))
    ((home l q).frame j live).hom
  obtain ⟨p,eq⟩ := covered g a b u width A Q sq t
  rw [Category.comp_id]
  refine (g.desk.saves cross p y (rly.saves j h) f u v).symm.trans ?_
  unfold Shows
  rw [← eq]

theorem Currency.cashier : Cashier P s := by
  constructor
  · intro Y π c e z w j y a cert
    have amp : (reader w j).Ample := fun _ => g.desk.strict a
    refine ⟨{
      ticket := fun p h => g.desk.ticket (amp p h)
      viable := ?_
      inside := ?_
      issue := fun A _ _ => ⟨A,rfl⟩
      link := ?_ },amp⟩
    · intro u hu
      obtain ⟨p,k,h,t⟩ := viable (g.pair π a) (P.inclL.obj j) u hu
      exact ⟨p,k,h.1,t⟩
    · intro p pos
      exact (inside (g.pair π a) (P.inclL.obj j) (Stock.wider p) pos).1
    · intro p h v
      obtain ⟨l⟩ := g.line c Y y
      obtain ⟨q,⟨rly⟩⟩ := g.parley.strict y a cert l w p
      exact link g y rly j h v
  · intro Y π c e z w j y a cert
    have amp : (readerL w j).Ample := fun _ => g.desk.loose a
    refine ⟨{
      ticket := fun p h => g.desk.ticket (amp p h)
      viable := ?_
      inside := inside (g.pair π a) (P.inclL.obj j)
      issue := fun _ _ => g.issue
      link := ?_ },amp⟩
    · intro u hu
      obtain ⟨p,k,h,t⟩ := viable (g.pair π a) (P.inclL.obj j) u hu
      exact ⟨Stock.wider p,k,h,t⟩
    · intro p h v
      obtain ⟨l⟩ := g.line c Y y
      obtain ⟨q,⟨rly⟩⟩ := g.parley.loose y a cert l w p
      exact link g y rly j h v

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
