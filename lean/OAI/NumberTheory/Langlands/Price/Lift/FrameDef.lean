module

public import OAI.NumberTheory.Langlands.Price.LiftDef
public import OAI.NumberTheory.Langlands.Price.PolyDef

/-!
# Frame action on an operator

If the operator's action on charges is `X + iY`, formally the frame parameter
`z` in the upper half-plane replaces this by `X + zY`. Here `X` and `Y` are
"real": more precisely use the conjugation on operators coming from both
source and target.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Lift

open scoped ComplexConjugate

variable {C D : TriCat.{0}} (T : Lift C D)

/-- Conjugate operator on charges. -/
@[expose] def barLin : (C → ℂ) →ₗ[ℂ] (D → ℂ) where
  toFun W X := conj (T.lin (fun Y => conj (W Y)) X)
  map_add' W V := by
    ext X : 1
    rw [show (fun Y => conj ((W + V) Y)) = (fun Y => conj (W Y)) + (fun Y => conj (V Y)) from
      funext fun _ => map_add _ _ _, map_add, Pi.add_apply, map_add]
    rfl
  map_smul' c W := by
    ext X : 1
    rw [show (fun Y => conj ((c • W) Y)) = conj c • (fun Y => conj (W Y)) from
      funext fun _ => map_mul _ _ _, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      RCLike.conj_conj]
    rfl

@[expose] def frameLin (z : ℂ) : (C → ℂ) →ₗ[ℂ] (D → ℂ) :=
  ((1 - Complex.I * z)/2) • T.lin + ((1 + Complex.I * z)/2) • T.barLin

lemma barLin_apply (W : C → ℂ) (X : D) :
    T.barLin W X = conj (T.lin (fun Y => conj (W Y)) X) := rfl

lemma frameLin_apply (z : ℂ) (W : C → ℂ) (X : D) :
    T.frameLin z W X =
      ((1 - Complex.I * z)/2) * T.lin W X + ((1 + Complex.I * z)/2) * T.barLin W X := rfl

structure IsFrame (p : ℂ → Lift C D) : Prop where
  variesOn : VariesOn p uhp
  lin ⦃z⦄ : z ∈ uhp → (p z).lin = T.frameLin z
  at_I : p Complex.I = T

/-- Frame transform of the operator (specified on upper half-plane). -/
def frame : ℂ → Lift C D :=
  haveI : Nonempty (ℂ → Lift C D) := ⟨fun _ => T⟩
  Classical.epsilon T.IsFrame

lemma isFrame_frame_of_exists (h : ∃ p, T.IsFrame p) : T.IsFrame T.frame :=
  Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.Price.Lift
