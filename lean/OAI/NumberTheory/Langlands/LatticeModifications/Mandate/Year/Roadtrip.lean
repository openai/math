module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Live.Dawn

/-!
# Change velocity in the same year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Lander Author
open scoped Ac

variable {I : Type} {U : UFrame I}
  {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape T D} {b : Album x U}

namespace Year


abbrev drive (a : Year b P) (w) : Year b (P.drive w) :=
  { a with stay := { a.stay with } }

lemma Live.drive {a : Year b P} (h : a.Live) {w} (g : (P.drive w).Good) :
    (a.drive w).Live :=
  { good := g, w := h.w, clear := h.clear, ci := h.ci, covers := h.covers }

/-- All cab and appointment payments can use exactly this cab. -/
lemma cab_drive (a : Year b P) (w) : (a.drive w).cab = a.cab.drive w := rfl

end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
