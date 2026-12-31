module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Theorem
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.PadicLocalField

/-!
# Supplementary checks for reading the SFR statement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Sanity
open scoped _root_.NumberField
open MeasureTheory

/-- Every small Galois number field has an isomorphic representative. -/
theorem representative (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ K : GField, Nonempty (L ≃ₐ[ℚ] K) := by
  let j : L →+* AlgClosure ℚ :=
    (IsAlgClosed.lift (R := ℚ) (S := L) (M := AlgClosure ℚ)).toRingHom
  let e : L ≃ₐ[ℚ] LField.ofEmb j :=
    AlgEquiv.ofRingEquiv (f := LField.ofEmbEquiv j)
      (LField.ofEmbEquiv j).toRingHom.toRatAlgHom.commutes
  exact ⟨⟨_, IsGalois.of_algEquiv e⟩, ⟨e⟩⟩

variable (K : GField)

theorem weight (v : FinPlace K) :
    v.toPlace.weight =
      (Module.finrank ℚ_[v.p.val] v.Comp : ℝ) / Nat.card K.G ∧
    FiniteDimensional ℚ_[v.p.val] v.Comp := by
  refine ⟨?_, inferInstance⟩
  rw [Place.weight, K.card_G, absDegree_eq_padic_finrank v.p.val]

theorem sum_weight (p : Nat.Primes) :
    ∑ v ∈ FinPlace.placesOver K p, v.toPlace.weight = 1 := by
  have : FinPlace.placesOver K p =
      (FinPlace.ratEquiv.symm p).over (algebraMap ℚ K) := by
    ext
    rw [FinPlace.mem_placesOver, FinPlace.mem_over, FinPlace.restrict_rat, Equiv.apply_eq_iff_eq]
  rw [this, FinPlace.sum_weight_over, Place.weight_rat]

theorem frobenius (v : FinPlace K) (z : 𝓞 K) :
    v.arFrob ℚ • z - z ^ v.p.val ∈ v.asIdeal := by
  simpa using FinPlace.arFrob_mod v.restrict_rat z

theorem normal_event {n k : ℕ} (x : Fin k → Fin n → ℝ) (t : Fin k → ℝ)
    (e : Fin k → Bool) :
    IsProbabilityMeasure (normal n) ∧
    MeasurableSet {z : Fin n → ℝ | ∀ i, t i ≤ ∑ j, z j * x i j ↔ e i = true} := by
  refine ⟨by unfold normal; infer_instance, ?_⟩
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have h : MeasurableSet {z : Fin n → ℝ | t i ≤ ∑ j, z j * x i j} :=
    measurableSet_le measurable_const (by fun_prop)
  cases e i
  · simpa [Set.compl_ofPred] using h.compl
  · simpa using h

end Sanity
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
