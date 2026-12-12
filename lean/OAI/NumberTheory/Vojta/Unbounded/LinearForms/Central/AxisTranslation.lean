module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List

/-!
# Shifting a grid one axis at a time

For a map from the `r`-dimensional coordinate space into the mask
group, suppose we have rides along every axis for prescribed
shifts. Batch over parallel lines and compose over dimensions.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open OAI.NumberTheory.ABC.Decoder AlgebraicTransport NumberField

variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {r m ν : ℕ} {h ℓ : ℝ}

/-- From axes to grid. -/
theorem shift_grid (g : (Fin r → R) → G d R) (t : Fin r → R)
    (lines : ∀ i base, Ride K P
      (fun j : Fin m × Fin ν ↦ g (Function.update base i (j.1.val : R)))
      (fun j ↦ g (Function.update base i (t i + j.1.val))) h ℓ) :
    Ride K P (fun j : Node r m × Fin ν ↦ g (point R j.1))
      (fun j ↦ g (t + point R j.1)) (r * h) (r * ℓ) := by
  let offset (S : Finset (Fin r)) (k) := if k ∈ S then t k else 0
  let path S (j : Node r m × Fin ν) := g (offset S + point R j.1)
  suffices ∀ S, Ride K P (path ∅) (path S) (S.card * h) (S.card * ℓ) by
    have beg : offset ∅ = 0 := funext fun _ ↦ by simp [offset]
    have last : offset Finset.univ = t := funext fun _ ↦ by simp [offset]
    simpa [path, beg, last] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact Ride.refl _ _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul,
      one_mul, one_mul]
    refine ih.trans ?_
    -- Hold all coordinates except `i` fixed; batch over them.
    let Rest := {k // k ≠ i} → Fin m
    let A := Rest × Fin m × Fin ν
    let base (f : Rest) (k) :=
      if hk : k ≠ i then offset S k + (f ⟨k, hk⟩).val else 0
    have block : Ride K P
        (fun a : A ↦ g (Function.update (base a.1) i (a.2.1.val : R)))
        (fun a ↦ g (Function.update (base a.1) i (t i + a.2.1.val))) h ℓ :=
      Ride.batch fun f ↦ lines i (base f)
    -- Put the batch onto our fixed indexing of the grid.
    let split : Node r m ≃ Rest × Fin m :=
      (Equiv.piSplitAt i _).trans (Equiv.prodComm _ _)
    let e : Node r m × Fin ν ≃ A :=
      (Equiv.prodCongr split (.refl _)).trans (Equiv.prodAssoc _ _ _)
    have fst (j) : (e j).1 = (fun k ↦ j.1 k.val) := rfl
    have snd (j) : (e j).2.1 = j.1 i := rfl
    convert block.reindex e using 1 <;>
      funext j <;>
      simp only [path, Function.comp_apply, fst, snd] <;>
      congr 1 <;>
      funext k <;>
      by_cases hk : k = i <;>
      simp [base, offset, point, hk, hi]

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
