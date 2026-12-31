module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Curtain

/-!
# The Persona calendar
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona
open Lander Author Mandate
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
variable (a : Persona b y)

abbrev year : Year b a.site where
  d := a.d
  m := a.m
  flap := a.snap.flap
  stay := a.stay

abbrev van := a.year.van
abbrev cab := a.year.cab

theorem Playing.current {a : Persona b y} (h : a.Playing) : a.year.Current :=
  ⟨h.good, h.w, h.clear⟩

abbrev curtain : PIT.Curtain (b.run.paid a.m).lamp (fun i => (b.run.years i).lamp) :=
  a.shade

theorem down (h : b.run.Ground) : a.curtain.Down U :=
  Filter.Eventually.of_forall (a.shade_sound h)

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
