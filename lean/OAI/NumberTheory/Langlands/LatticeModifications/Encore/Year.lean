module

public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Frames
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-! # Encore for Era -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore

open DG Supply Pair.Illum

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I)
    (c : Seal.Mode)

variable {f U F m} in
/-- Any camera at the objective has authentic action. -/
def Rings (O : Objective (f.years I) U F m) : Prop :=
  ∀ {e : Spool f U} {g : Focus O} (k : Camera e g), Credible k

/-- On either bare or paid cameras in Era. -/
structure Plays : Prop where
  day {p s d} : (f.years I).Age U p s d F m → Rings (f.bare U F m c)
  night {p s} {t : XP.Narrow (f.years I)} {a} :
    t.Backed U F a m p s → Rings (f.paid U F m c t a)

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
