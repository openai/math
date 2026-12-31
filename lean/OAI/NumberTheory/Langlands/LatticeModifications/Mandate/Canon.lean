module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Prelude
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Year.Matinee

/-!
# Cab and year activation

This is our high receiver layer, ready to use by clients of
actual-era approvals. It serves also as a cut separating receipt usage
from invocation, in particular isolating local users from the annual
heat, sky-enabling authority and fieldwork for badges, civic laws,
geometry activation and geometry-authorizing celestial assemblies.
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

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape T D} {b : Album x U}

structure Year.Active (a : Year b P) (c : Census) (g : Sovereign) : Prop
    extends a.Matinee c where
  prelude : a.cab.Prelude c g

structure Canon (x : Tape T D) (H : Fleet R p) (c : Census) (g : Sovereign) : Prop where
  every {I : Type} {U : UFrame I} {b : Album x U} {y} {P : Site l y} {a : Year b P} :
    b.H = H → a.Live → a.Active c g

lemma Canon.activate {c g} (h : Canon x b.H c g) {a : Year b P}
    (ha : a.Live) : a.Active c g :=
  h.every rfl ha

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
