module

public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.PrimeFact

/-! Completions of ℚ at finite and infinite places. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Equivalence between a completion of the rationals and the standard model `k`. -/
def Place.ratCompEquiv (v : Place ℚ)
    (k : Type) [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra k v.Comp] :
    v.Comp ≃A[k] k := by
  have hi := isometry_algebraMap k v.Comp
  have hb : Function.Bijective (algebraMap k v.Comp) := by
    refine ⟨hi.injective, fun x => v.denseRange.induction_on x
      hi.isClosedEmbedding.isClosed_range ?_⟩
    exact fun x => ⟨_, (IsScalarTower.algebraMap_apply ℚ k v.Comp x).symm⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId k v.Comp) hb
  have h : Isometry e := hi
  refine (ContinuousAlgEquiv.mk e h.continuous ?_).symm
  change Continuous e.symm
  rw [h.isEmbedding.continuous_iff]
  simpa [Function.comp_def] using continuous_id' (X := v.Comp)

private theorem norm_apply_toSelf {k E : Type} [NormedField k]
    [NormedField E] [NormedAlgebra k E] (e : E ≃A[k] k) (x : E) :
    ‖e x‖ = ‖x‖ := by
  rw [← norm_algebraMap' E]
  rw [← e.symm.commutes]
  change ‖e.symm (e x)‖ = _
  rw [e.symm_apply_apply]

namespace FinPlace

instance (p : Nat.Primes) : Fact ((ratEquiv.symm p).p.val = p.val) :=
  ⟨by simp⟩

variable (v : FinPlace ℚ) (p : ℕ) [Fact p.Prime] [Fact (v.p.val = p)]

/-- The completion of ℚ at a finite place is ℚp. -/
def ratCompEquiv : v.Comp ≃A[ℚ_[p]] ℚ_[p] := v.toPlace.ratCompEquiv _

@[simp] lemma norm_ratCompEquiv (x : v.Comp) : ‖v.ratCompEquiv p x‖ = ‖x‖ :=
  norm_apply_toSelf _ _

@[simp] lemma ratCompEquiv_symm (x : ℚ_[p]) :
    (v.ratCompEquiv p).symm x = algebraMap ℚ_[p] _ x :=
  (v.ratCompEquiv p).symm.commutes x

@[simp] lemma ratCompEquiv_algebraMap (x : ℚ_[p]) :
    v.ratCompEquiv p (algebraMap ℚ_[p] _ x) = x :=
  (v.ratCompEquiv p).commutes x

end FinPlace

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.NumberField.InfinitePlace
open _root_.NumberField
open scoped _root_.NumberField.InfinitePlace
open Langlands

variable (v : InfinitePlace ℚ)

/-- The completion of ℚ at infinity is ℝ. -/
def ratCompEquiv : v.Comp ≃A[ℝ] ℝ := v.toPlace.ratCompEquiv _

@[simp] lemma norm_ratCompEquiv (x : v.Comp) : ‖v.ratCompEquiv x‖ = ‖x‖ :=
  norm_apply_toSelf _ _

@[simp] lemma ratCompEquiv_symm (x : ℝ) :
    v.ratCompEquiv.symm x = algebraMap ℝ _ x :=
  v.ratCompEquiv.symm.commutes x

@[simp] lemma ratCompEquiv_algebraMap (x : ℝ) :
    v.ratCompEquiv (algebraMap ℝ _ x) = x :=
  v.ratCompEquiv.commutes x

end OAI.NumberTheory.Langlands.NumberField.InfinitePlace
