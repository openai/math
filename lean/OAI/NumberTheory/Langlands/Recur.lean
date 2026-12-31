module

public import OAI.NumberTheory.Langlands.ArchIndCore

/-!
# Principal series recursion

Interface for the specialization of induction in stages
to blocks `(n,1)`. We require compatibility with evaluation.
The name "tail" here means dropping the *last* character.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

variable {K : Type} [NontriviallyNormedField K]

abbrev lastBlocks (n : ℕ) : Blocks (n+1) Bool := Blocks.bin n 1 rfl

variable {n : ℕ}

/-- Character via the final GL(1) block. -/
def lastChar (χ : LocalChar K) :
    (∀ i, MGL ((lastBlocks n).size i) K) →ₜ* ℂˣ where
  toFun m := χ (MGL.det (m true))
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun :=
    χ.continuous.comp (Matrix.GeneralLinearGroup.continuous_det.comp (continuous_apply true))

/-- Extend by a character on the final block. -/
abbrev extendLast (τ : HilbRep (MGL n K)) (χ : LocalChar K) :
    HilbRep (∀ i, MGL ((lastBlocks n).size i) K) :=
  (τ.comp (Pi.evalMonoidHom _ false) (continuous_apply _)).twist (lastChar χ)

lemma extendLast_ρ (τ : HilbRep (MGL n K)) (χ : LocalChar K) (m) (x : τ) :
    (extendLast τ χ).ρ m x = (χ (MGL.det (m true)) : ℂ) • τ.ρ (m false) x := rfl


variable [LocalFld K] (χ : Fin (n+1) → LocalChar K)

abbrev principalTail : HilbRep (MGL n K) := principal (χ ∘ Fin.castSucc)

abbrev principalStep : HilbRep (∀ i, MGL ((lastBlocks n).size i) K) :=
  extendLast (principalTail χ) (χ (Fin.last n))

abbrev recur : HilbRep (MGL (n+1) K) :=
  (lastBlocks n).lowerInd (principalStep χ)

variable [IsArch K]

/-- Recursion through `(n,1)` with the evaluation formula. -/
def RecIso : Prop :=
  ∃ e : principal χ ≃ₗᵢ[ℂ] recur χ,
    (principal χ).Intertwines (recur χ) e ∧
    ∀ (v : (principal χ).Smooth) (v' : (recur χ).Smooth), e v.val = v'.val →
      ∃ w : (principalTail χ).Smooth,
        w.val = (((lastBlocks n).lowerSpec K).eval (principalStep χ) v').val ∧
        principalSect (χ ∘ Fin.castSucc) w 1 = principalSect χ v 1

end OAI.NumberTheory.Langlands.Arch

namespace OAI.NumberTheory.Langlands

open Arch

/-- Recursion and the tautological identification of smooth vectors
before and after extending by the character. -/
class HasArchRecur : Prop extends HasArchInd where
  recIso {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {n : ℕ} (χ : Fin (n+1) → LocalChar K) : RecIso χ
  extendLast_smooth {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {n : ℕ} (τ : HilbRep (MGL n K)) (χ : LocalChar K) :
    ∃ e : (extendLast τ χ).Smooth ≃L[ℂ] τ.Smooth, ∀ v, (e v).val = v.val

end OAI.NumberTheory.Langlands
