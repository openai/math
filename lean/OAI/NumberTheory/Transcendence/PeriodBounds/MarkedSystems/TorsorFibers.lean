module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Torsors: fibers in other fields

For the countable ℚ-bases here the ℂ condition suffices.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor

open Function
open scoped TensorProduct

-- adapted OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Collision.EvalCompare, after OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ModelQ
open Cardinal in
private lemma embed (K : Type) [Field K] [CharZero K] [Countable K] :
    Nonempty (K →+* ℂ) := by
  suffices Nonempty (K →ₐ[ℚ] ℂ) from this.map fun f => f.toRingHom
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  apply Fields.algHom_trdeg
  rw [lift_id, lift_id, ← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg,
    ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 h]
  exact (mk_subtype_le _).trans (mk_le_aleph0.trans h.le)

variable {R : Type} [CommRing R] [Algebra ℚ R] [Countable R]

private lemma intoC {K : Type*} [CommRing K] [IsDomain K] (x : R →+* K) :
    ∃ f : R →+* ℂ, ∀ r s, f r = f s ↔ x r = x s := by
  let I := RingHom.ker x
  have : I.IsPrime := RingHom.ker_isPrime _
  let B := R ⧸ I
  have hB : Countable B := Ideal.Quotient.mk_surjective.countable
  have hc : CharZero B :=
    ⟨fun m n h => Nat.cast_injective (R := ℚ)
      ((algebraMap ℚ B).injective (by simpa))⟩
  let F := FractionRing B
  have : Countable F := (IsLocalization.mk'_surjective (nonZeroDivisors B)).countable
  obtain ⟨σ⟩ := embed F
  refine ⟨(σ.comp (algebraMap B F)).comp (Ideal.Quotient.mk I), fun r s ↦ ?_⟩
  simp only [RingHom.comp_apply, σ.injective.eq_iff, (IsFractionRing.injective B F).eq_iff]
  exact x.kerLift_injective.eq_iff.symm

variable {G : Type} [Group G] (T : Torsor R G)

public lemma nonempty_sol {K : Type*} [Field K] [IsAlgClosed K] (x : R →+* K) :
    Nonempty (Sol x T) := by
  obtain ⟨f, hf⟩ := intoC x
  obtain ⟨y⟩ := T.nonempty f
  have hint : (algebraMap R T).IsIntegral := by exact Algebra.IsIntegral.isIntegral
  have ker : RingHom.ker (algebraMap R T) ≤ RingHom.ker x := by
    intro r hr; change algebraMap R T r = 0 at hr
    simp only [RingHom.mem_ker]
    simpa using (hf r 0).mp (by rw [← y.commutes, hr]; simp)
  obtain ⟨v, rfl⟩ := lift_algClosed_of_integral hint x ker
  exact ⟨v, fun _ => rfl⟩

variable {K : Type*} [CommRing K] [IsDomain K]

public lemma unique_push (y z : T →+* K)
    (h : y.comp (algebraMap R T) = z.comp (algebraMap R T)) :
    ∃! g, T.push g y = z := by
  let := (y.comp (algebraMap R T)).toAlgebra
  let S := T.A ⊗[R] T.A
  let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ R)
  have : Countable S := by
    obtain ⟨_, _, hf⟩ := Module.Finite.exists_fin' R S
    exact hf.countable
  let ya : T →ₐ[R] K := { y with commutes' := fun _ ↦ rfl }
  let za : T →ₐ[R] K := { z with commutes' := fun r ↦ DFunLike.congr_fun h.symm r }
  let w : S →ₐ[R] K := Algebra.TensorProduct.lift ya za (fun _ _ ↦ Commute.all _ _)
  obtain ⟨f,hf⟩ := intoC w.toRingHom
  let i : T →ₐ[R] S := Algebra.TensorProduct.includeLeft
  let j : T →ₐ[R] S := Algebra.TensorProduct.includeRight
  let s (a : T →ₐ[R] S) : Sol (f.comp (algebraMap R S)) T :=
    ⟨f.comp a, by simp⟩
  refine (existsUnique_congr ?_).mp (T.unique _ (s i) (s j))
  intro g
  rw [DFunLike.ext_iff, DFunLike.ext_iff]
  refine forall_congr' fun t ↦ ?_
  change f (i (T.act g⁻¹ t)) = f (j t) ↔ ya (T.act g⁻¹ t) = za t
  rw [hf]
  change w ((T.act g⁻¹ t) ⊗ₜ 1) = w (1 ⊗ₜ t) ↔ _
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
  simp

public lemma unique_pushSol (x : R →+* K) (y z : Sol x T) :
    ∃! g, T.pushSol g y = z := by
  refine (existsUnique_congr ?_).mp (T.unique_push y.toRingHom z.toRingHom (by ext; simp))
  intro g; rw [DFunLike.ext_iff, DFunLike.ext_iff]; exact Iff.rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
