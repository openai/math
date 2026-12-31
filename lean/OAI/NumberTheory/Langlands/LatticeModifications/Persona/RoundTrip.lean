module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Hitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Performer

/-!
# On tour

Issued Performer credentials travel even on a tour through
all good drive velocities. At rational velocities this includes
`rich` (via plot access); we use the resulting `Rich` family
on nearby rational velocities.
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

open BoxOffice Cuisine Quest _root_.Filter _root_.Topology

variable [LocalCore C] [SemTensor C] [TailTensor C] [Serre.Available.{0}]
  {B : Board}

def Touring (a : Persona b y) (B : Board) : Prop :=
  ∀ w, (a.site.drive w).Good → (a.drive w).Performer B

lemma Performer.touring (h : a.Performer B) : a.Touring B :=
  fun _ => h.drive

lemma Playing.touring [CareerLaw] (h : a.Playing)
    (m : x.Mail b.H B) (ci : U.CI) :
    a.Touring B :=
  fun _ g => (h.drive g).performer m ci

lemma Touring.performer (h : a.Touring B) (g : a.site.Good) :
    a.Performer B :=
  h a.site.s.w g

lemma Touring.drive (h : a.Touring B) (w) : (a.drive w).Touring B :=
  h

lemma Touring.goodCab (h : a.Touring B) (g : a.site.Good) :
    a.site.Good ∧ ∀ᶠ w in 𝓝 a.site.s.w,
      (a.site.drive w).s.Rational → Rich (a.cab.drive w) a.curtain := by
  refine ⟨g, ?_⟩
  filter_upwards [g.drive_rat] with w good rat
  exact (h w (good rat)).rich rat

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
