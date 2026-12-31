module

public import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Witness
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
import OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive.Positive
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Certificate at a step wire system
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open Pair
open scoped Ac

variable {I : Type} (U : UFrame I) (A : I → Ac.{0})
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)] [Serre.Available.{0}] [U.CI]
  {x : Hall (U.ranked A).cat} {y : Hall (U.ranked A).cat}
  {M : Type} [GeneralizedBooleanAlgebra M] {d : Deal x y M}
  {bank : Bank (U.ranked A).cat}

theorem earned (hd : d.Good bank) :
    Witness d bank :=
  witness hd (U.ranked_climb A)

/-- Strengthening of the one orientation statement, with prescribed offers. -/
theorem earned_any (hd : d.Good bank) :
    Pencil d ∧ ∃ r : Atlas d, Accounts r bank ∧
      ∀ offer : ∀ j (_ : M), d.OfferAt j, (∀ j Ω, d.Offered Ω (offer j Ω)) →
        ∃ u : Lifts r, u.offer = offer ∧ Shows u ∧ Positive u := by
  obtain ⟨r,a⟩ := passive hd (U.ranked_climb A)
  refine ⟨pencil hd, r, accounts hd a, fun offer h => ?_⟩
  obtain ⟨u,e,s⟩ := active_any hd a offer h
  exact ⟨u,e,s,positive hd (fun j Ω => e ▸ h j Ω)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
