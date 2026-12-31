module

public import OAI.NumberTheory.Langlands.Param.IndDefs
public import Mathlib.GroupTheory.Nilpotent
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.FRep.FRepClass
import OAI.NumberTheory.Langlands.FRep.Brauer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite group Brauer induction on parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param
open scoped _root_.OAI.GroupTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

private def toParam (x : FRep.Class ℂ G) : Param G :=
  x.out.toParam (fun _ _ => continuous_of_discreteTopology)

private theorem char_toParam (x : FRep.Class ℂ G) : (toParam x).char = x.char := rfl

private theorem toParam_zero : toParam (0 : FRep.Class ℂ G) = 0 := by
  apply ext
  simp [char_toParam]

private theorem toParam_one : toParam (1 : FRep.Class ℂ G) = 1 := by
  apply ext
  simp [char_toParam]

private theorem toParam_add (x y : FRep.Class ℂ G) : toParam (x + y) = toParam x + toParam y := by
  apply ext
  simp [char_toParam]

private theorem toParam_cl_rep (P : Param G) : toParam P.rep.cl = P := by
  apply ext
  simp [char_toParam]

variable [Finite G]

private theorem toParam_ind (S : Subgroup G) (X : FRep ℂ S) :
    toParam (X.ind S.subtype).cl = (toParam X.cl).ind ⟨S.subtype, continuous_subtype_val⟩ := by
  let i : S →ₜ* G := ⟨S.subtype, continuous_subtype_val⟩
  have hi : GoodInd i := ⟨(isOpen_discrete _).isOpenEmbedding_subtypeVal, inferInstance⟩
  apply ext
  rw [char_toParam, FRep.Class.char_cl, char_ind_of_char _ hi X (by simp [char_toParam])]

private theorem dim_toParam_line {F : Type*} [Group F] [TopologicalSpace F]
    [DiscreteTopology F] (χ : F →* ℂ) : (toParam (FRep.line χ).cl).dim = 1 := by
  have h := congr_fun (char_toParam (FRep.line χ).cl) 1
  simpa using h

/-- Additive property from tests on monomials. -/
theorem finite_brauer_induction (motive : Param G → Prop)
    (h0 : motive 0)
    (ha : ∀ P Q, motive Q → (motive (P + Q) ↔ motive P))
    (hind : ∀ S : Subgroup G, Group.IsNilpotent S → ∀ P : Param S, P.dim = 1 →
      motive (P.ind ⟨S.subtype, continuous_subtype_val⟩))
    (P : Param G) : motive P := by
  rw [← toParam_cl_rep P]
  refine FRep.Class.brauer_induction (fun x => motive (toParam x)) ?_ ?_ ?_ _
  · rwa [toParam_zero]
  · intro x y h
    rw [toParam_add]
    exact ha _ _ h
  · intro S hs χ
    rw [toParam_ind]
    exact hind S hs _ (dim_toParam_line χ)

/-- Vanishing from dimension-zero tests. -/
theorem finite_brauer_zero {A : Type*} [AddCommGroup A] (u : Param G →+ A)
    (h1 : u 1 = 0)
    (hind : ∀ S : Subgroup G, Group.IsNilpotent S → ∀ P : Param S, P.dim = 1 →
      let i : S →ₜ* G := ⟨S.subtype, continuous_subtype_val⟩
      u (P.ind i) = u ((1 : Param S).ind i))
    (P : Param G) : u P = 0 := by
  let v : FRep.Class ℂ G →+ A := u.comp ⟨⟨toParam, toParam_zero⟩, toParam_add⟩
  suffices v = 0 by
    rw [← toParam_cl_rep P]
    change v _ = 0
    rw [this]
    rfl
  apply FRep.Class.brauer_ext
  · change u (toParam 1) = 0
    rwa [toParam_one]
  · intro S hs χ
    change u (toParam _) - u (toParam _) = 0 - 0
    rw [toParam_ind, toParam_ind, FRep.cl_one, toParam_one,
      hind S hs _ (dim_toParam_line χ), sub_self, sub_self]

end OAI.NumberTheory.Langlands.Param
