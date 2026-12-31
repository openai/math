module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Canon

/-! # Year kitchen activation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands

open Lander Cuisine Iris Author Mandate BoxOffice
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {V : Vox R p C} {x : Tape P V}
    [Serre.Available.{0}] [LocalCore C] [SemTensor C] [TailTensor C]

variable {I : Type} {U : UFrame I} {b : Album x U} {y : ℕ → S.QuakeShape}
    {a : Persona b y} {B : Board}

lemma Opening.kitchen (civ : P.win.Civil) (cal : P.Caloric)
    (op : a.Opening B) (active : a.year.Active B.c B.g)
    (_rat : a.site.s.Rational) :
    a.Kitchen (Iris.broadcast S B.c) := by
  refine ⟨op.ci, op.toPlaying, civ, cal, op.enlisted.ground,
    op.ready op.toPlaying.twin_good rfl, op.shines, op.rich _rat, ?_⟩
  intro _ pos
  obtain ⟨_,hh⟩ := op.head
  obtain ⟨_,_,a⟩ := op.agency.cast _rat op.good hh pos
  exact ⟨_,(active.prelude.powder _ a).warranty⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
