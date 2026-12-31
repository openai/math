module

public import OAI.NumberTheory.Langlands.FRep.SchurChar
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.FRep.IsContinuous.ContinuousTensor

/-! # Param Schur operation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Grades

open Equiv (Perm)

variable {G H : Type*} [Group G] [Group H]

lemma power_succ {k : Type} [Field k] (X : FRep k G) (n : ℕ) :
    (X.tensorPower (n+1)).Iso ((X.tensorPower n).tensor X) :=
  (X.tensorPower_add n 1).trans ((FRep.Iso.refl _).tensor X.tensorPower_one)

lemma power_generated {k : Type} [Field k] (X : FRep k G) (n : ℕ) :
    X.TensorGenerated (X.tensorPower n) := by
  induction n with
  | zero => exact .sub .one X.tensorPower_zero.embeds
  | succ n ih => exact .sub (ih.tensor .self) (power_succ X n).embeds

variable {n : ℕ} (s : Perm (Fin n) → ℤ)

lemma schur_generated {k : Type} [Field k] (X : FRep k G) :
    X.TensorGenerated (X.schur s) :=
  .sub (power_generated X n) (X.schur_embeds s)

lemma semisimple_schur {k : Type} [Field k] [CharZero k]
    {X : FRep k G} (h : X.Semisimple) : (X.schur s).Semisimple :=
  h.tensorGenerated (schur_generated s _)

variable [TopologicalSpace G] [TopologicalSpace H] [ContinuousInv G] [ContinuousInv H]

lemma continuous_schur {X : FRep ℂ G} (h : X.IsContinuous) :
    (X.schur s).IsContinuous :=
  h.tensorGenerated (schur_generated s _)

variable (P : Param G)

/-- Schur applied to the semisimple representative. -/
def schur : Param G :=
  (P.rep.schur s).toParam (continuous_schur s P.isContinuous_rep)

lemma rep_schur : (schur s P).rep.Iso (P.rep.schur s) :=
  (semisimple_schur s P.semisimple_rep).rep_toParam _

lemma char_schur (g : G) : (schur s P).char g =
    MvPolynomial.eval₂Hom (Rat.castHom ℂ) (fun i => P.char (g ^ i)) (FRep.schurPoly s) := by
  simp [schur, FRep.char_schur]

lemma comp_schur (f : H →ₜ* G) :
    (schur s P).comp f = schur s (P.comp f) := by
  ext
  simp [char_schur]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Grades
