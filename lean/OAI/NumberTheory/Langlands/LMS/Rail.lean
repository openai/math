module

public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.RayDefs

/-! # Candidate anchor lines in a metric system -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open Lab

variable {C : Ac} [Tensor C] [Rows C] {K : LabelKit}

/-- Requirements on candidate temperature axes. -/
structure Rail (S : LMS C) (F : SGFun K.groupoid (Row.core C))
    (c : ∀ A, ℝ → S (F.row A)) : Prop where
  zero (A) : c A 0 = 0
  line (A) : IsGeoLine (c A)
  centered (A t) : S.Centered (c A t)
  push {A B} (e : Gate A B) (t) : S.act (F.iso e) (c A t) = c B t
  mul (A B t) : S.act (F.mulIso A B) (S.mul (c A t) (c B t)) = c (A.prod B) t
  control {A B : Lab K} (e : Gate (A.prod B) (A.prod B))
      (he : ∀ x y, (e (x,y)).1 = x) (s t : ℝ) (h : t ≤ s) :
    let z := S.act (F.mulIso A B) (S.mul (c A s) (c B t))
    S.act (F.iso e) z = z

end OAI.NumberTheory.Langlands.LMS
