module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Board

/-!
# Shows

End result of a Persona appointment. No roles yet.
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

structure Show where
  j : Jubilee a.site
  px : j.H.Invoice false j.X
  py : j.H.Invoice true j.Y

open BoxOffice

/-- Bundle a placement with its invoices for this actor. -/
abbrev present {H : Head a.site} {L : Layout a.site} {Ω X Y}
    (k : Billboard H L Ω X Y) (px : H.Invoice false X) (py : H.Invoice true Y) :
    a.Show :=
  ⟨k.j, px, py⟩

/-- Horizontal permissions. Does not make the actor a performer;
this must be checked separately. -/
abbrev Show.Accepted {a : Persona b y} (d : a.Show) (B : Board) (μ : ℝ)
    (r : Peak.Budget) (δ : ℝ) :=
  Placed B μ r δ d.j d.px d.py

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
