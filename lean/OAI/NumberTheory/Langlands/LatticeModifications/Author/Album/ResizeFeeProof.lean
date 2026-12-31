module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.ResizeFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.PremiumAPI.Premium

/-!
# Resizing carries paid bounties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply _root_.Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap}
    {q : a.Photo} {H H' : Legend.Patch l} {n : ℕ → ℕ} {y : b.run.years.Layouts}

private lemma joint [RimLaw] (o : P.win.SideLit) (e : b.ExtendsTo b')
    (f : b.Folio H) (g : b'.Folio H')
    (v : q.Visible H n) (w : (q.resize b').Visible H' n)
    {X} (hx : q.stage.book.ok X) :
    (q.salaryDeposit y X).Shared ((q.resize b').salaryDeposit y X) (b.W / b'.W) :=
  RimLaw.shared (a := a) (G := q.legend) (w := q.stage.price X) o.sideOpen e
    (f.opened v.session hx) (g.opened w.session hx)

private lemma fitting [Serre.Available.{0}] [Period.TillKit] [Teller.AngleLaw]
    (f : b.Folio H) (v : q.Visible H n)
    (age : ∃ d, (b.run.years.resize y).Age U b.run.buttons n d q.g a.m)
    {X} (hx : q.stage.book.ok X) :
    (q.salaryDeposit y X).Fits b.run.buttons n :=
  let h := (v.report f).fits X hx
  ⟨h.toPosted,h.ci,age,h.dim,h.aboard,h.floor,h.shade,h.width⟩

omit [GenericKit] in
theorem resize_fee_law [Period.TillKit] [Teller.AngleLaw] [Teller.PremiumAPI] [RimLaw] :
    ResizeFeeLaw where
  carries o e f g v w a c _ hx _ h :=
    Teller.PremiumAPI.issue ((e.spans o).redress _)
      (fitting f v a.yr hx.ok)
      (fitting g w a.wide hx.ok)
      (joint o e f g v w hx.ok) h c

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
