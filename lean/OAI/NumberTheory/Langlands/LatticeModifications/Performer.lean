module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Career
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Canon

/-!
# Era performance

Activation of the literal choices at an actual Site of a Stage.
Any number of shows can be charged against one credential.

This file handles core credentialing at Performer level.
Grants (e.g. rights to role variants or central income)
may need further authority from the caller.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Lander Author Mandate BoxOffice Cuisine Quest
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
  [LocalCore C] [SemTensor C] [TailTensor C] [Serre.Available.{0}]

structure Lander.Tape.Mail (x : Tape P D) (H : Fleet R p) (B : Board) : Prop where
  mailbox : x.Mailbox H (B.c.emblem l)
  canon : Canon x H B.c B.g
  agency : Agency B l
  cafe : P.Cafe (H.ore S)

namespace Persona

structure Performer (a : Persona b y) (B : Board) : Prop extends a.Opening B where
  active : a.year.Active B.c B.g
  encores (w) : (a.site.drive w).Good →
    (a.drive w).Opening B ∧ (a.drive w).year.Active B.c B.g

variable {a : Persona b y} {B : Board}

omit [Serre.Available] in
theorem Listed.live {c} (h : a.Listed c) : a.year.Live :=
  ⟨h.current, h.ci, h.covers⟩

lemma Performer.drive (h : a.Performer B) {w} (g : (a.site.drive w).Good) :
    (a.drive w).Performer B :=
  ⟨(h.encores w g).1, (h.encores w g).2, h.encores⟩

private lemma Playing.income [CareerLaw] (h : a.Playing)
    (m : x.Mail b.H B) (ci : U.CI) :
    a.Opening B ∧ a.year.Active B.c B.g := by
  have g := h.listed ci m.mailbox
  have perf := m.canon.activate g.live
  refine ⟨CareerLaw.opening m.agency g m.cafe ?_, perf⟩
  intro w hw q ok
  have earned := m.canon.activate (g.drive hw).live
  have paid := earned.prelude.powder _ ok
  exact ⟨(m.agency.vantage ok.accept).valid _,
    rfl, paid.grant.bank, paid.grant.funded.stable, paid.aura⟩

theorem Playing.performer [CareerLaw] (h : a.Playing)
    (m : x.Mail b.H B) (ci : U.CI) :
    a.Performer B :=
  ⟨(h.income m ci).1,(h.income m ci).2,fun _ p => (h.drive p).income m ci⟩

end Persona
end OAI.NumberTheory.Langlands.LatticeModifications
