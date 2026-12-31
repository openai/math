module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer

/-!
# Horizontal width prices on special fibres
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space
variable {R : Roster} (S : Shape R)

namespace Shape

variable {A : Type*} [CommRing A]

/-- Negate the legs but not the auxiliary panels.
Cf. `Clock` signed in the single-slot case. -/
def signed : (S.Panel → A) →ₗ[A] (S.Panel → A) where
  toFun w a :=
    match a with
    | ⟨i, .inl j⟩ => -w ⟨i, .inl j⟩
    | ⟨i, .inr j⟩ => w ⟨i, .inr j⟩
  map_add' _ _ := by funext ⟨i,j⟩; cases j <;> simp [add_comm]
  map_smul' _ _ := by funext ⟨i,j⟩; cases j <;> simp

@[simp] lemma signed_inl (w : S.Panel → A) (i j) :
    S.signed w ⟨i, .inl j⟩ = -w ⟨i, .inl j⟩ := rfl
@[simp] lemma signed_inr (w : S.Panel → A) (i j) :
    S.signed w ⟨i, .inr j⟩ = w ⟨i, .inr j⟩ := rfl

@[simp] lemma signed_signed (w : S.Panel → A) : S.signed (S.signed w) = w := by
  funext ⟨i,j⟩; cases j <;> simp


lemma widthPrice_signed_formula (w) :
    S.widthPrice w = ∑ j, S.signed w j • EPicR.cls (S.panelLine j) := by
  rw [S.widthPrice_eq]
  apply Finset.sum_congr rfl
  rintro ⟨i,j|j⟩ -
  · rw [signed_inl,neg_smul,← smul_neg]; rfl
  · rfl

end Shape

variable {S} {O P : Layer S}

namespace Special

variable (X : Special O) {l : ℕ∞}

def low (h : l ≤ O.level) := X.base ≫ S.forget h

lemma equivariant_low (h : l ≤ O.level) :
    X.act.Equivariant (S.atlasAct l) (X.low h) :=
  X.equivariant_base.trans (S.equivariant_forget h)

def lowMap (h : l ≤ O.level) : GD.Map X.gd (S.gd l) (X.low h) :=
  (X.equivariant_low h).map

lemma lowMap_arr (h : l ≤ O.level) :
    (X.lowMap h).arr = X.baseMap.arr ≫ (S.forgetMap h).arr :=
  congrArg GD.Map.arr (X.equivariant_base.gd_trans (S.equivariant_forget h))

lemma pull_low (h : l ≤ O.level) (w) :
    EPicR.pull (X.lowMap h) w = EPicR.pull X.baseMap (EPicR.pull (S.forgetMap h) w) := by
  rw [← EPicR.pull_comp]
  exact DFunLike.congr_fun (pull_eq_of_arr rfl (X.lowMap_arr h)) _


namespace Map

variable {X} {Y : Special P} {f : O.Map P} (a : Map f X Y)

lemma base : a.map ≫ Y.base = X.low f.le := by
  rw [low, Special.base, ← Category.assoc,a.over,Special.base,Category.assoc,Category.assoc]
  congr 1
  ext _ x : 2
  exact f.base x.val

lemma map_low (h : l ≤ P.level) :
    a.map ≫ Y.low h = X.low (h.trans f.le) := by
  rw [low, ← Category.assoc, a.base, low, low]
  ext _ x : 2
  exact S.forget_forget ..

lemma arr_low (h : l ≤ P.level) :
    a.gdMap.arr ≫ (Y.lowMap h).arr = (X.lowMap (h.trans f.le)).arr :=
  (congrArg GD.Map.arr (a.equivariant.gd_trans (Y.equivariant_low h))).symm.trans
    (Reframe.Equivariant.gd_congr _ _ (a.map_low h))

lemma pull_low (h : l ≤ P.level) (w) :
    EPicR.pull a.gdMap (EPicR.pull (Y.lowMap h) w) =
      EPicR.pull (X.lowMap (h.trans f.le)) w := by
  rw [← EPicR.pull_comp]
  exact DFunLike.congr_fun (pull_eq_of_arr (a.map_low h) (a.arr_low h)) _

end Map

/-- Width price pulled horizontally, at level ≥1 only.
At level zero this is set to zero. -/
def hrz : (S.Panel → ℝ) →ₗ[ℝ] EPicR X.gd :=
  if h : (1 : ℕ∞) ≤ O.level
  then (EPicR.pull (X.lowMap h)).comp S.widthPrice else 0

lemma hrz_eq (h : (1 : ℕ∞) ≤ O.level) (w) :
    X.hrz w = EPicR.pull (X.lowMap h) (S.widthPrice w) := by rw [hrz, dite_eq_left h]; rfl

lemma hrz_signed_formula (h : (1 : ℕ∞) ≤ O.level) (w) :
    X.hrz w = ∑ j, S.signed w j • EPicR.cls ((S.panelLine j).pull (X.lowMap h)) := by
  rw [X.hrz_eq h,S.widthPrice_signed_formula]
  simp

variable {X}

lemma Map.pull_hrz {Y : Special P} {f : O.Map P} (a : Map f X Y)
    (h : (1 : ℕ∞) ≤ P.level) (w) :
    EPicR.pull a.gdMap (Y.hrz w) = X.hrz w := by
  rw [Y.hrz_eq h,Map.pull_low,X.hrz_eq (h.trans f.le)]

end Special

namespace Farm

variable (M : Farm O)

/-- Horizontal price on the special fibre, for level ≥1. -/
def hrz := M.special.hrz

lemma hrz_eq (h : (1 : ℕ∞) ≤ O.level) (w) :
    M.hrz w = EPicR.pull (M.special.lowMap h) (S.widthPrice w) := M.special.hrz_eq h w


lemma Map.pull_hrz {M : Farm O} {N : Farm P} (f : M.Map N) (h : (1 : ℕ∞) ≤ P.level) (w) :
    EPicR.pull f.special.gdMap (N.hrz w) = M.hrz w := f.special.pull_hrz h w

end Farm
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
