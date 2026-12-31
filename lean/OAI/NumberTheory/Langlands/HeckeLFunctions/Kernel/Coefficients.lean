module

public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.Langlands.PTensor.Monoidal
public import OAI.NumberTheory.Langlands.PTensor.FiniteSlice
public import Mathlib.LinearAlgebra.Trace

/-!
# Finite coefficients in exterior products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open PTensor Module ContinuousLinearMap

abbrev EndC (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E →L[ℂ] E

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev evaluate : E →L[ℂ] StrongDual ℂ E →L[ℂ] ℂ := apply ℂ ℂ

abbrev outer : StrongDual ℂ E →L[ℂ] E →L[ℂ] EndC E := smulRightL ℂ _ _

abbrev feed : E →L[ℂ] EndC E →L[ℂ] E := apply ℂ E

abbrev thenDo : EndC E →L[ℂ] EndC E →L[ℂ] EndC E := (compL ℂ _ _ _).flip

section

variable [FiniteDimensional ℂ E]

def tr : EndC E →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ E).comp LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

lemma tr_apply (A) : tr E A = LinearMap.trace ℂ E A.toLinearMap := rfl

lemma tr_outer (l x) : tr E (outer E l x) = evaluate E x l := by
  exact LinearMap.trace_smulRight l.toLinearMap x

variable [CompleteSpace E]

def outerEquiv : StrongDual ℂ E ⊗π[ℂ] E ≃L[ℂ] EndC E :=
  let b := finBasis ℂ E
  .equivOfInverse' (PTensor.lift (outer E))
    (∑ i, (tmul ℂ (coeff b i)).comp (feed E (b i)))
    (by
      ext A x
      simpa [feed, outer, coeff_apply, -Basis.sum_repr] using congrArg A (b.sum_repr x))
    (by
      ext l y
      simpa [feed, outer] using congrArg ((tmul ℂ).flip y) (sum_coeff b l))

lemma outerEquiv_tmul (l x) : outerEquiv E (l ⊗πₜ[ℂ] x) = outer E l x :=
  lift_tmul (outer E) l x

end

variable (F G H : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]

def shuffle :
    (E ⊗π[ℂ] F) ⊗π[ℂ] (G ⊗π[ℂ] H) ≃L[ℂ] (E ⊗π[ℂ] G) ⊗π[ℂ] (F ⊗π[ℂ] H) :=
  (assoc ℂ E F _).toContinuousLinearEquiv.trans <|
  (PTensor.congr (.refl ℂ E) <|
    (assoc ℂ F G H).symm.toContinuousLinearEquiv.trans <|
    (PTensor.congr (comm ℂ F G).toContinuousLinearEquiv (.refl ℂ H)).trans <|
    (assoc ℂ G F H).toContinuousLinearEquiv).trans <|
  (assoc ℂ E G _).symm.toContinuousLinearEquiv

lemma shuffle_tmul (w x y z) :
    shuffle E F G H ((w ⊗πₜ[ℂ] x) ⊗πₜ[ℂ] (y ⊗πₜ[ℂ] z)) =
      (w ⊗πₜ[ℂ] y) ⊗πₜ[ℂ] (x ⊗πₜ[ℂ] z) := by
  simp [shuffle, assoc_tmul, assoc_symm_tmul, congr_tmul]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
