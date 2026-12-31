module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSides
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Ordinary matrices acting on reduction windows
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.OC

open ArithmeticIntersections
open scoped Ac

variable {s : Scale} {B : Base} (r : Realization s B)
  {F : LField} (v : Place F) (a b : ℝ)


namespace Realization

local notation "w" => B.place F v

/-- Specify a map by integral squares of global approximants. -/
@[expose] def WinSpec (X Y : Wire s) (M : Mat X.space Y.space v.Comp)
    (f : Mor ((w).reduce a b (r.obj X).obj) ((w).reduce a b (r.obj Y).obj)) : Prop :=
  ∀ N : Mat X.space Y.space F, N.Admissible →
    (M - N.atPlace v).AtMost (-Arith.width a b) →
    ∀ (C : B.R.Bundle) (i : Mor (r.obj Y).obj C.obj) (j : Mor (r.obj X).obj C.obj),
      r.map X Y N ≫ₐ (r.obj Y).map C i = (r.obj X).map C j →
      f ≫ₐ ((w).reduce a b).map i = ((w).reduce a b).map j

def win (X Y : Wire s) (M : Mat X.space Y.space v.Comp) :
    Mor ((w).reduce a b (r.obj X).obj) ((w).reduce a b (r.obj Y).obj) := by
  classical
  exact if h : ∃ f, r.WinSpec v a b X Y M f then h.choose else 0


theorem spec_of_exists (X Y : Wire s) (M : Mat X.space Y.space v.Comp)
    (h : ∃ f, r.WinSpec v a b X Y M f) :
    r.WinSpec v a b X Y M (r.win v a b X Y M) := by
  rw [win, dite_eq_left h]
  exact h.choose_spec

structure WinLaw : Prop where
  spec (X Y) {M} : X.space.grade = Y.space.grade → Mat.AtMost M 0 →
    r.WinSpec v a b X Y M (r.win v a b X Y M)
  congr (X Y) {M N} : X.space.grade = Y.space.grade → Mat.AtMost M 0 →
    (M - N).AtMost (-Arith.width a b) → r.win v a b X Y M = r.win v a b X Y N
  zero (X Y) {M} : X.space.grade = Y.space.grade → Mat.AtMost M (-Arith.width a b) →
    r.win v a b X Y M = 0
  id (X) : r.win v a b X X (.id _) = aid _
  add (X Y) {M N} : X.space.grade = Y.space.grade → Mat.AtMost M 0 → Mat.AtMost N 0 →
    r.win v a b X Y (M + N) = r.win v a b X Y M + r.win v a b X Y N
  seq (X Y Z) {M N} : X.space.grade = Y.space.grade → Y.space.grade = Z.space.grade →
    Mat.AtMost M 0 → Mat.AtMost N 0 →
    r.win v a b X Z (Mat.seq M N) = r.win v a b X Y M ≫ₐ r.win v a b Y Z N
  ker_lft (X Y Z) {M} : X.space.grade = Y.space.grade → Mat.AtMost M 0 →
    (r.win v a b (X.pair Z) (Y.pair Z) (Mat.tensor M (Mat.id _))).ker =
    (w).lft a b (r.obj X) (r.obj Z) (r.win v a b X Y M).ker
  ker_rgt (X Y Z) {M} : Y.space.grade = Z.space.grade → Mat.AtMost M 0 →
    (r.win v a b (X.pair Y) (X.pair Z) (Mat.tensor (Mat.id _) M)).ker =
    (w).rgt a b (r.obj X) (r.obj Y) (r.win v a b Y Z M).ker
  sp (z : Arith.Specialization w) [z.Good] (X Y) {N} :
    Mat.Admissible N → (N.atPlace v).AtMost 0 →
    ∀ U, (r.win v a b X Y (N.atPlace v)).push (z.sp a b (r.obj X) U) ≤
      z.sp a b (r.obj Y) ((r.map X Y N).push U)

end Realization

class WinAPI : Prop where
  win_law {s : Scale} {B : Base} (r : Realization s B) {F : LField} (v : Place F) (a b) :
    r.WinLaw v a b

namespace Realization
export WinAPI (win_law)
end Realization

end OAI.NumberTheory.Langlands.OC
