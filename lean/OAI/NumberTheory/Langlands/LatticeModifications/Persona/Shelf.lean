module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Payroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Brunch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Calories
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Eligibility at the bare Quest shelf

Use Brunch to get live calories at the annual station of the Cab.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands
open Lander Supply Author Mandate PIT Cuisine Quest _root_.Filter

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

abbrev recipe [Serre.Available.{0}] (j : ℚ) := Quest.recipe a.cab a.curtain j
abbrev raw [Serre.Available.{0}] (j : ℚ) := Quest.raw a.cab a.curtain j

lemma Playing.calories [CableKit] [Vacuum.VacuumKit] {a : Persona b y} (h : a.Playing)
    {q} (c : P.Cafe q) (w : P.Warm q) :
    ∃ vol, Calories (Quest.station a.cab) a.cab.bare.lamp vol := by
  obtain ⟨f, u, v⟩ := h.under
  have day := c.day (e := fun _ => b.W) w (v.const U).season (.of_forall (fun _ => h.w))
  obtain ⟨raw, morning, pos⟩ :=
    day.lights u ((v.const U).seasonIn _) h.ok a.nonempty h.covers
  refine ⟨fun x => raw (fun i => (x i : ℝ)),
    Calories.of_positive (morning.positive a.nonempty) rfl zero_lt_one ?_ pos
      (fun _ _ => (one_mul _).symm)⟩
  exact tendsto_const_nhds.congr' (.of_forall (fun i => ((h.age_here w).lamp i).scale.symm))

variable [LocalCore C] [SemTensor C] [TailTensor C]
  {border : Legend.Patch l} {a}

lemma Listed.glass (h : a.Listed border) : Glass U a.curtain :=
  ⟨fun i X => (h.focus.lamp i).dark X, fun i => (h.focus.lamp i).factor, h.down⟩

lemma Listed.fair [Serre.Available.{0}] [CableKit] [Vacuum.VacuumKit] (h : a.Listed border)
    (c : P.Cafe (b.H.ore S)) :
    Fair a.cab a.curtain := by
  obtain ⟨_, k⟩ := h.toPlaying.calories c h.enlisted.warm
  refine ⟨h.glass, h.ci, .of_forall (fun i => (h.focus.lamp i).toFull), ?_⟩
  intro _ _ _ _ _ s
  exact k.worthy.fits s

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
