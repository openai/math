module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Adic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Logic

/-!
# PT interface, computing finite levels

Internal theorem. Input: basic marked system and unary modulus.
Output: table of reduced action via a finite Galois extension,
in AlgebraicNumbers conventions.

The user-facing result is in Spec.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Level

open Polytime Marked

class API : Prop where
  level :
    CanPT (ALLP (K : IntermediateField ℚ ℂ) [NumberField K]
        (n : Type) [DecidableEq n] [Fintype n] [PRep n] (Y : MumfordTate.Sys K n)
        (m : ℕ) [NeZero m],
      StaticFin n ⟶ₚ Basic Y ⟶ₚ Get m ⟶ₚ
      AlgebraicNumbers.galRep K (fun σ => (adicHom Y σ).val.map (ZHat.mod m)))

end OAI.NumberTheory.Transcendence.PeriodRelations.Level
