module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Module.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.FilterProduct

/-!
# A common ordered group for values

We use a fixed ultrapower of the reals. This file installs the ordered field
and the sequence map. For performance and robustness the germ
implementation is hidden behind data chosen with the required properties.
-/

noncomputable section

open Filter

namespace OAI.RingTheory

namespace ValueField

/-- Data representing an ordered field ultrapower. -/
public structure UltrapowerSpec where
  carrier : Type
  [field : Field carrier]
  [order : LinearOrder carrier]
  [ordered : IsStrictOrderedRing carrier]
  project : (ℕ → ℝ) →+* carrier
  project_surjective : Function.Surjective project
  project_le (f g : ℕ → ℝ) :
    project f ≤ project g ↔ ∀ᶠ n in hyperfilter ℕ, f n ≤ g n

private theorem exists_ultrapowerSpec : Nonempty UltrapowerSpec :=
  ⟨{ carrier := Germ (hyperfilter ℕ : Filter ℕ) ℝ
     project := {
       toFun := fun f => f
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl }
     project_surjective := Quot.exists_rep
     project_le := fun _ _ => Germ.coe_le }⟩

public def ultrapowerSpec : UltrapowerSpec := Classical.choice exists_ultrapowerSpec

end ValueField

/-- A fixed ultrapower of the reals for comparing values. -/
@[expose] public def ValueField : Type := ValueField.ultrapowerSpec.carrier

namespace ValueField

public section

instance : Field ValueField := ultrapowerSpec.field
instance : LinearOrder ValueField := ultrapowerSpec.order
instance : IsStrictOrderedRing ValueField := ultrapowerSpec.ordered

instance : Algebra ℝ ValueField :=
  (show ℝ →+* ValueField from ultrapowerSpec.project.comp (algebraMap ℝ (ℕ → ℝ))).toAlgebra

/-- Project a real sequence to `ValueField`. -/
def ofSeq : (ℕ → ℝ) →ₐ[ℝ] ValueField where
  toRingHom := ultrapowerSpec.project
  commutes' := fun _ => rfl

theorem ofSeq_surjective : Function.Surjective ofSeq :=
  ultrapowerSpec.project_surjective

theorem ofSeq_const (r : ℝ) : ofSeq (fun _ => r) = algebraMap ℝ ValueField r :=
  ofSeq.commutes r

variable {f g : ℕ → ℝ}

theorem ofSeq_le :
    ofSeq f ≤ ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n ≤ g n :=
  ultrapowerSpec.project_le f g

theorem ofSeq_lt :
    ofSeq f < ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n < g n := by
  simp only [← not_le, ofSeq_le, Ultrafilter.eventually_not]

theorem ofSeq_eq :
    ofSeq f = ofSeq g ↔ ∀ᶠ n in hyperfilter ℕ, f n = g n := by
  simp only [le_antisymm_iff, ofSeq_le, eventually_and]

instance : IsStrictOrderedModule ℝ ValueField := by
  have h : StrictMono (algebraMap ℝ ValueField) := by
    intro a b hab
    rw [← ofSeq_const, ← ofSeq_const, ofSeq_lt]
    exact Eventually.of_forall fun _ => hab
  exact {
    smul_lt_smul_of_pos_left := by
      intro r hr x y hxy
      rw [Algebra.smul_def, Algebra.smul_def]
      exact mul_lt_mul_of_pos_left hxy (by simpa using h hr)
    smul_lt_smul_of_pos_right := by
      intro x hx r s hrs
      rw [Algebra.smul_def, Algebra.smul_def]
      exact mul_lt_mul_of_pos_right (h hrs) hx
  }

instance : IsStrictOrderedModule ℚ ValueField where
  smul_lt_smul_of_pos_right := by
    intro x hx r s hrs
    rw [Rat.smul_def, Rat.smul_def]
    exact mul_lt_mul_of_pos_right (Rat.cast_lt.mpr hrs) hx

end

end ValueField

end OAI.RingTheory
