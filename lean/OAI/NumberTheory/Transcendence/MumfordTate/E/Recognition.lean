module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.RecognitionDefs
import OAI.NumberTheory.Transcendence.Groups.Group.Model
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Recognition proofs
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Groups Matrix MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial in
lemma injective_map_mv {σ K L : Type*} [Field K] [Field L] [Algebra K L] :
    Function.Injective (Ideal.map (MvPolynomial.map (σ := σ) (algebraMap K L))) := by
  have : Module.FaithfullyFlat (MvPolynomial σ K) (MvPolynomial σ L) :=
    Module.FaithfullyFlat.of_linearEquiv _ _
      (Algebra.IsPushout.equiv K (MvPolynomial σ K) L (MvPolynomial σ L)).symm.toLinearEquiv
  exact Ideal.map_injective_of_faithfullyFlat

theorem recognition : Recognition := by
  constructor
  · intro Γ n _ _ _ ρ
    constructor
    · refine ⟨⟨glVars_mul_mem_GLRelations _ _, ?_⟩, ⟨glVars_mul_mem_GLRelations _ _, ?_⟩,
        (piGroup_rational ρ).map_GLRelations ℂ, fun _ =>
          (piGroup_closed ρ).mem_iff_GLRelations (piGroup_rational ρ),
        comap_GLRelations .., (piGroup_rational ρ).map_GLRelations_from_int ℚ, ?_⟩
      · intro A _ _
        exact ⟨(piGroup_rational ρ).modelSubgroup A, fun _ => mem_modelPoints⟩
      · intro A _ alg
        obtain rfl : alg = Ring.toIntAlgebra A := Subsingleton.elim _ _
        exact ⟨(piGroup_rational ρ).intModelSubgroup A, fun _ => mem_modelPoints⟩
      · intro h p I hi
        exact injective_map_mv (L := ℚ_[p.val]) (Ideal.ext (fun f => (hi f).trans (h.padic p f).symm))
    · intro b d l h R _ _ hi f
      have he : (rename (Prod.mk false) f).totalDegree = f.totalDegree := by
        refine (totalDegree_rename_le ..).antisymm ?_
        have h₂ := totalDegree_rename_le Prod.snd (rename (Prod.mk false) f)
        simpa [rename_rename, show Prod.snd ∘ Prod.mk false = (id : n × n → _) from rfl] using h₂
      rw [h.span hi, he, mem_GLRelations]
      simp only [aeval_rename]
      rfl
  · intro n _ _ W
    have : {x : n → ℤ | (Int.cast ∘ x : n → ℚ) ∈ W.over ℚ} = W.over ℤ :=
      Set.ext (W.map_mem_over_iff (Int.castRingHom ℚ) Int.cast_injective)
    rw [LatticeFact, this]
    exact W.over_eq_span_map (Int.castRingHom ZHat)

end OAI.NumberTheory.Transcendence.MumfordTate.E
