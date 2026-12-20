module

public import OAI.NumberTheory.ShaFiniteness.Twist.Grid
public import OAI.NumberTheory.RankCircuits.Place.Frobenius
import OAI.NumberTheory.ShaFiniteness.Green.Height
import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Place.Weak
import Mathlib.Analysis.Complex.IsIntegral

/-!
# Starter field and exceptional set
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC IntermediateField Filter

def starter (E : Geo) : Amb := gridField E 15 ⊔ ℚ⟮Complex.I⟯

variable (E : Geo)

lemma starter_grid : grid 15 ≤ Defined E (starter E) := gridField_le.mp le_sup_left

lemma starter_I : Complex.I ∈ starter E := adjoin_simple_le_iff.mp le_sup_right

instance : NumberField (starter E) := by
  have : NumberField ℚ⟮Complex.I⟯ :=
    numberField_adjoin (Set.finite_singleton _) (by
      rintro _ rfl
      exact Complex.isIntegral_I ℚ)
  unfold starter; infer_instance

structure Suitable (S : Finset Nat.Primes) : Prop where
  five : (⟨5, by decide⟩ : Nat.Primes) ∈ S
  good : ∀ q ∉ S, E.Good q
  unram : ∀ q ∉ S, Unram (starter E) q

lemma exists_suitable : ∃ S, Suitable E S := by
  classical
  obtain ⟨S,hS⟩ := out_finset ((cofinite_good E).and (cofinite_unram (starter E)))
  exact ⟨insert ⟨5, by decide⟩ S, Finset.mem_insert_self ..,
    fun q h => (hS q (mt (Finset.mem_insert_of_mem) h)).1,
    fun q h => (hS q (mt (Finset.mem_insert_of_mem) h)).2⟩

end OAI.NumberTheory.ShaFiniteness.Spec
