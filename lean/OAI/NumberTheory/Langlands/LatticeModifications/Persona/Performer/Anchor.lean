module

public import OAI.NumberTheory.Langlands.LatticeModifications.Performer
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Annual

/-!
# Grounding aperture recipes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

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
  {a : Persona b y} {B : Board}

theorem Performer.anchor [AnnualAnchor] (k : a.Performer B) : Anchor a.cab := by
  obtain ⟨_, h⟩ := k.head
  refine AnnualAnchor.ground (a := a.year) (g := B.g) k.good h ?_
  intro w g rat
  have d := k.drive g
  exact ⟨d.active, ⟨_, d.rich rat⟩, fun _ => k.agency.cast rat g (h.drive w)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
