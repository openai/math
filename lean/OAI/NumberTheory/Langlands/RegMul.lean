module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.RowCore

/-!
# Registers over a symmetric monoidal groupoid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped SG

variable {C : Ac} [Tensor C] [Rows C] {G : SG}

namespace SGFun

variable (F : SGFun G (Row.core C))

theorem mulIso_assoc (A B D : G) :
    ((F.mulIso A B).mul (.refl _)).trans
      ((F.mulIso _ _).trans (F.iso (.assoc A B D))) =
    (Row.Iso.mulAssoc ..).trans (((Row.Iso.refl _).mul (F.mulIso B D)).trans (F.mulIso _ _)) :=
  F.assoc A B D

theorem mulIso_braid (A B : G) :
    (F.mulIso A B).trans (F.iso (.braid A B)) =
    (Row.Iso.mulComm ..).trans (F.mulIso B A) :=
  F.braid A B

theorem mulIso_rUnit (A : G) :
    ((Row.Iso.refl _).mul F.unitIso).trans
      ((F.mulIso _ _).trans (F.iso (.rUnit A))) = .mulOne _ :=
  F.runit A

theorem mulIso_lUnit (A : G) :
    (F.unitIso.mul (.refl _)).trans
      ((F.mulIso _ _).trans (F.iso (.lUnit A))) = .oneMul _ :=
  F.lunit A

end SGFun

namespace LMS

variable {t : Bool} (S : LMS C t) (F : SGFun G (Row.core C)) {A B : G}

def regMul (x : S (F.row A)) (y : S (F.row B)) : S (F.row (A ⋄₉ B)) :=
  S.act (F.mulIso A B) (S.mul x y)

@[simp] theorem regMul_zero_zero (A B : G) :
    S.regMul F (0 : S (F.row A)) (0 : S (F.row B)) = 0 := by
  simp [regMul]

theorem act_regMul {A' B'} (f : GA A A') (g : GA B B')
    (x : S (F.row A)) (y : S (F.row B)) :
    S.act (F.iso (f ⊗₉ g)) (S.regMul F x y) =
      S.regMul F (S.act (F.iso f) x) (S.act (F.iso g) y) := by
  rw [regMul, ← S.act_trans, ← F.mulIso_nat, S.act_trans, S.act_mul, regMul]

theorem act_regMul_assoc {D} (x : S (F.row A)) (y : S (F.row B)) (z : S (F.row D)) :
    S.act (F.iso (.assoc A B D)) (S.regMul F (S.regMul F x y) z) =
      S.regMul F x (S.regMul F y z) := by
  have h := congrArg (fun i => S.act i (S.mul (S.mul x y) z)) (F.mulIso_assoc A B D)
  simp only [S.act_trans, S.act_mul, S.act_mulAssoc, S.act_refl] at h
  exact h

theorem act_regMul_braid (x : S (F.row A)) (y : S (F.row B)) :
    S.act (F.iso (.braid A B)) (S.regMul F x y) = S.regMul F y x := by
  rw [regMul, ← S.act_trans, F.mulIso_braid, S.act_trans, S.act_mulComm, regMul]

theorem act_regMul_rUnit (x : S (F.row A)) :
    S.act (F.iso (.rUnit A)) (S.regMul F x 0) = x := by
  have h := congrArg (fun i => S.act i (S.mul x 0)) (F.mulIso_rUnit A)
  simp only [S.act_trans, S.act_mul, S.act_refl, S.act_zero, S.act_mulOne] at h
  exact h

theorem act_regMul_lUnit (x : S (F.row A)) :
    S.act (F.iso (.lUnit A)) (S.regMul F 0 x) = x := by
  have h := congrArg (fun i => S.act i (S.mul 0 x)) (F.mulIso_lUnit A)
  simp only [S.act_trans, S.act_mul, S.act_refl, S.act_zero, S.act_oneMul] at h
  exact h

end LMS
end OAI.NumberTheory.Langlands
