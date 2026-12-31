module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.WeightMonodromy.ResSlot

/-!
# Arithmetic pads

For a finite list of finite places we can mix any base observable with
an independent integral pad of house ≤ 2 in a fixed extension so as to
obtain a fresh residue at all places on the list, all extensions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open _root_.NumberField

structure PadField {K : Type} [Field K] [NumberField K] (s : Finset (FinPlace K)) where
  E : Type
  [field : Field E]
  [numberField : NumberField E]
  f : K →+* E
  B : Type
  [nonempty : Nonempty B]
  [finite : Finite B]
  z : B → 𝓞 E
  bound : ∀ (σ : E →+* ℂ) b, ‖σ (z b)‖ ≤ 2
  mix (v) (hv : v ∈ s) : ∃ q : ℕ, 2 ≤ q ∧
    ∀ (g : E →+* Cp v.p),
      (∀ x : K, ‖g (f x)‖ = v.toPlace.abv x) →
      (∀ x : 𝓞 E, ‖g x‖ ≤ 1) →
    ∀ (A : Type) [Finite A] (y : A → 𝓞 K),
      ResSlot q (fun ab : A × B => g (f (y ab.1) + z ab.2))

attribute [instance] PadField.field PadField.numberField PadField.finite PadField.nonempty

class PadFieldAPI : Prop where
  obtain_field {K : Type} [Field K] [NumberField K] (s : Finset (FinPlace K)) :
    Nonempty (PadField s)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
