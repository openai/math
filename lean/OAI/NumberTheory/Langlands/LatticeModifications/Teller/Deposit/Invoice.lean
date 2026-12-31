module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Slug
public import OAI.NumberTheory.Langlands.LatticeModifications.Recovery.Flight

/-!
# An invoice

Price at a chosen mint, with the realization of the paid quiver.
The definition works for all rows (even garbage rows), so one
can sample it. It contributes at rows with `Certified`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open _root_.CategoryTheory Supply Emission Wall

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {w : x.Wide}
    {P : Counter S F} (D : Deposit (m.station U F) (x.wide w m) P)
    (Y : Mint D.berth.B.reader.heart)

structure Invoice where
  pay : (x.scene U F m).Passbook P.dir
  row : D.berth.B.seeds.Rep pay.till.home.C.Obj

abbrev issue (p : D.berth.B.test.Feasible Y.metal.C) : D.Invoice :=
  ⟨D.berth.logOver D.door Y p, D.berth.B.studio.shadow Y⟩

open Classical in
open scoped ZeroObject in
def invoice : D.Invoice :=
  if p : D.berth.B.test.Feasible Y.metal.C then
    D.issue Y p
  else
    ⟨Scene.blankPassbook _ _,⟨fun _ => 0,fun _ => 𝟙 _⟩⟩

theorem invoice_eq (p : D.berth.B.test.Feasible Y.metal.C) :
    D.invoice Y = D.issue Y p :=
  dite_eq_left p

theorem master_pay :
    (D.invoice D.berth.mint).pay = D.passbook := by
  by_cases p : D.berth.feasible
  · erw [D.invoice_eq _ p,passbook,D.berth.passbook_eq _ _ p]
    rfl
  · erw [passbook,Berth.passbook,dite_eq_right p,invoice,dite_eq_right p]

/-- Credential for an individual invoice at this dimension. -/
structure Certified (n : ℕ) : Prop where
  imprint (c) : D.berth.Imprinted (A := x.scene U F m) D.door Y c n
  replay : Recovery.Replay P D.passbook (D.invoice Y).pay n

variable {D Y} {n : ℕ}

theorem Certified.receipt (h : D.Certified Y n) (c) :
    (D.invoice Y).pay.till.Receipt (A := x.scene U F m) (D.invoice Y).row D.door c := by
  rw [D.invoice_eq Y (h.imprint c).priced.feasible]
  exact (h.imprint c).receipt

theorem Certified.seed (h : D.Certified Y n) :
    (D.invoice Y).pay.seed = (D.invoice Y).row.pre D.door := by
  rw [D.invoice_eq Y (h.imprint .finite).priced.feasible]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
