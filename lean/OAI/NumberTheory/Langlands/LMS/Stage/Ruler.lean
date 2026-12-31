module

public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
public import OAI.NumberTheory.Langlands.LMS.Height.Rect
public import OAI.NumberTheory.Langlands.Swap

/-! # Stage resize -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.Stage

universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {V : Type v} {n : V → ℝ}

structure Ruler (S : Stage C n) (k : ℝ) (T : Stage C n) where
  gen : Resize (S := S.G) 0 k T.G
  loc (v) : Resize (S := S.L v) 0 k (T.L v)
  solar (v) {A} (x : S.G A) : loc v (S.R v x) = T.R v (gen x)
  d {A} (x : S.G A) : T.ht.d (gen x) = ↑(k ^ 2) * S.ht.d x
  J (v) {A} (x : S.G A) (z : S.L v A) :
    (T.R v).J (gen x) (loc v z) = k ^ 2 * (S.R v).J x z
  rect : S.ht.Rect → T.ht.Rect
  exactHeight : S.ht.Exact → T.ht.Exact
  regular : S.ht.Regular → T.ht.Regular
  stable : S.Stable → T.Stable

/-- See RulerClosure. -/
class HaveRuler : Prop where
  exists_ruler {C : Ac.{u}} [Tensor C] [Rows C] {V : Type v} {n : V → ℝ}
    (S : Stage C n) (k : ℝ) (hk : 0 < k) : ∃ T, Nonempty (S.Ruler k T)

end OAI.NumberTheory.Langlands.LMS.Stage
