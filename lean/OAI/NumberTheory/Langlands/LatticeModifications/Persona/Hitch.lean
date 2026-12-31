module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Payroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Site.Good.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Roadtrip

/-!
# Driving the year
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands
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
  {a : Persona b y}

abbrev drive (a : Persona b y) (w : S.clock.Panel → ℝ) : Persona b y :=
  { a with site := a.site.drive w, stay := { a.stay with } }

lemma drive_twice (a : Persona b y) (w w') :
    (a.drive w).drive w' = a.drive w' := rfl

lemma year_drive (a : Persona b y) (w) :
    (a.drive w).year = a.year.drive w := rfl

lemma Playing.drive (h : a.Playing) {w} (g : (a.site.drive w).Good) :
    (a.drive w).Playing :=
  ⟨g,h.w,h.high,h.deep,h.ok,h.covers,h.under⟩

variable [LocalCore C] [SemTensor C] [TailTensor C]

lemma Listed.drive {border} (h : a.Listed border) {w} (g : (a.site.drive w).Good) :
    (a.drive w).Listed border :=
  ⟨h.toPlaying.drive g,h.ci,h.enlisted⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
