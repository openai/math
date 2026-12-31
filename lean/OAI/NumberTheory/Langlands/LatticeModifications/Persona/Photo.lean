module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.YearInk

/-!
# Era single photos at a head

Bounty syntax underlies possession and billing.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona
open Lander Supply Author Mandate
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

/-- Literal year photo at one side. -/
abbrev photo (H : Head a.site) (d : Bool) : a.snap.Photo :=
  a.snap.plain (a.site.s.slot d) (a.site.side d) H.table

section
variable [Serre.Available.{0}]
abbrev bounty (H : Head a.site) (d : Bool) (n : Seal.Mode) :=
  (a.photo H d).bounty n
end

lemma Playing.visible {a : Persona b y} (h : a.Playing)
    (ci : U.CI) {q} (w : P.Warm q) (dim : q.d = S.clock.totalDim)
    {border} {H : Head a.site} (lit : H.Lit border) (d : Bool) :
    (a.photo H d).Visible border (fun _ => S.clock.totalDim) := by
  have side : (a.site.side d).Nonempty ∧ a.site.side d ⊆ a.site.F := by
    cases d
    · exact ⟨⟨_, a.site.i.property⟩, a.site.left⟩
    · exact ⟨⟨_, a.site.j.property⟩, a.site.right⟩
  refine ⟨⟨lit d, ?_⟩, ci, ⟨a.d, ?_⟩, rfl⟩
  · obtain ⟨f, hf, le⟩ := h.clear
    exact ⟨f, hf, side.2.trans le⟩
  · have age := h.age w side.1 side.2
    rw [dim] at age
    exact age

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
