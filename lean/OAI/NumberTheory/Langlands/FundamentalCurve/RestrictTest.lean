module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Test

/-!
# Tests on restrictions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith}

namespace Point

variable {F : TFun R.C S.C} (h : IsPointMap F) (m : Map R S) (x : Point S) {X Y : R.C}

theorem arrow_precomp (f : Mor X Y) :
    (precomp h x).arrow f = x.arrow (F.map f) :=
  x.read.rk_precomp h.rightExact f

theorem arrow_restrict (f : Mor X Y) :
    (restrict m x).arrow f = x.arrow (m.c.map f) :=
  arrow_precomp _ x f

@[simp] theorem restrict_generic : restrict m (generic S) = generic R :=
  isGeneric_iff.mp (isGeneric_generic.restrict m)

end Point

namespace PointTest

variable (m : Map R S) (t : PointTest R)

/-- Push a test to another arithmetic category. -/
def map (m : Map R S) (t : PointTest R) : PointTest S where
  src := m.bundle t.src
  tgt := m.bundle t.tgt
  f := m.c.map t.f
  pos := t.pos.trans_eq ((isPointMap m).rk _).symm

theorem via_map {a : S.C → ℝ} (r : IsReading a) :
    (t.map m).via a = t.via (fun X => a (m.c X)) := by
  exact congrArg (· / a (m.c _)) (r.rk_precomp (isPointMap m).rightExact t.f).symm

theorem resp_map (x : Point S) :
    (t.map m).resp x = t.resp (x.restrict m) :=
  t.via_map m x.read

end PointTest
end OAI.NumberTheory.Langlands.FundamentalCurve
