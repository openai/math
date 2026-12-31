module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Sunlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Invoice

/-!
# Returning to the identity

Compatibility with an unshift on the tester at a chosen mint.
The tester marking and its unshift can be discussed without a
feasibility witness. For application to the `Invoice` data in Encore
we of course need feasibility in the row under discussion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

open _root_.CategoryTheory DG

variable {C : DGCat.{0}} (m : Mark C)

abbrev UnshiftIso := m.T ≅ C.eta

def returned (i : m.UnshiftIso) : EndId C :=
  m.s ≫ i.hom

theorem returned_spec (i : m.UnshiftIso) :
    m.Correspond (centralMark (m.returned i)) :=
  correspond_of_iso i rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open _root_.CategoryTheory Supply Emission Wall Collapse.Mark

set_option backward.isDefEq.lazyProjDelta false -- for performance

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} (D : Deposit (m.station U F) (x.wide w m) P)
    (Y : Mint D.berth.B.reader.heart)

abbrev Unshift (e : P.E) :=
  ((D.berth.relief e).mark Y.metal.C).UnshiftIso

abbrev signed (a : D.Invoice) (s : EndId a.pay.till.home.C) :
    Σ a : D.Invoice, EndId a.pay.till.home.C := ⟨a, s⟩

/-- An endomorphism coming from some unshift satisfying predicate g.
This criterion is a plain equality with data from the tester:
we package the invoice together with the endomorphism so we can
use it even when the invoice was a priori arbitrary. -/
def ReturnsBy (e : P.E) (g : D.Unshift Y e → Prop)
    (a : D.Invoice) (s : EndId a.pay.till.home.C) : Prop :=
  ∃ p, ∃ i : D.Unshift Y e, g i ∧
    D.signed a s = D.signed (D.issue Y p)
      (((D.issue Y p).pay.till.mark e).returned i)

variable {D Y}

/-- Elimination: to work with such an endomorphism, use
the unshift and marking in the tester itself. -/
theorem ReturnsBy.ind {e : P.E} {g : D.Unshift Y e → Prop} {a s}
    (r : D.ReturnsBy Y e g a s)
    (B : (a : D.Invoice) → EndId a.pay.till.home.C → Prop)
    (h : ∀ p (i : D.Unshift Y e), g i →
      B (D.issue Y p) (((D.issue Y p).pay.till.mark e).returned i)) : B a s := by
  obtain ⟨p, i, hi, w⟩ := r
  exact Eq.mpr (congrArg (fun x => B x.1 x.2) w) (h p i hi)

theorem ReturnsBy.correspond {e : P.E} {g : D.Unshift Y e → Prop} {a s}
    (r : D.ReturnsBy Y e g a s) :
    (a.pay.till.mark e).Correspond (centralMark s) :=
  r.ind (fun a s => (a.pay.till.mark e).Correspond (centralMark s))
    fun _ i _ => returned_spec _ i

theorem Certified.returnsBy {n} (h : D.Certified Y n)
    {e : P.E} {g : D.Unshift Y e → Prop} (w : ∃ i, g i) :
    ∃ s, D.ReturnsBy Y e g (D.invoice Y) s := by
  obtain ⟨i, hi⟩ := w
  let p := (h.imprint .finite).priced.feasible
  rw [D.invoice_eq _ p]
  exact ⟨_, p, i, hi, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
