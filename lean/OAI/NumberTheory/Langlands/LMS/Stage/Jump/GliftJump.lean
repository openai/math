module

public import OAI.NumberTheory.Langlands.LMS.Stage
public import OAI.NumberTheory.Langlands.RowCore

/-!
# Jump between stages

Isometry on centered points over a symmetric monoidal functor on row cores.
The height can only decrease.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {V : Type} {n : V → ℝ}

/-- `map` is only relevant on centered points. -/
structure Jump (S : Stage C n) (T : Stage D n) where
  reg : SGFun (Row.core C) (Row.core D)
  map (p : RefSite V) {A} : S.sys p A → T.sys p (reg.row A)
  centered (p) {A} {x : S.sys p A} (hx : (S.sys p).Centered x) :
    (T.sys p).Centered (map p x)
  map_zero (p) (A) : map p (0 : S.sys p A) = 0
  dist_map (p) {A} {x y : S.sys p A}
      (hx : (S.sys p).Centered x) (hy : (S.sys p).Centered y) :
    dist (map p x) (map p y) = dist x y
  map_act (p) {A B} (e : Row.Iso A B) {x : S.sys p A} (hx : (S.sys p).Centered x) :
    map p ((S.sys p).act e x) = (T.sys p).act (reg.iso e) (map p x)
  map_mul (p) {A B} {x : S.sys p A} {y : S.sys p B}
      (hx : (S.sys p).Centered x) (hy : (S.sys p).Centered y) :
    map p ((S.sys p).mul x y) =
      (T.sys p).act (reg.mulIso A B) ((T.sys p).mul (map p x) (map p y))
  map_sun (p) {A} {x : S.G A} (hx : S.G.Centered x) :
    map p (S.sun p x) = T.sun p (map .gen x)
  d_le {A} {x : S.G A} (hx : S.G.Centered x) :
    S.ht.d x ≤ T.ht.d (map .gen x)

end OAI.NumberTheory.Langlands.LMS.Stage
