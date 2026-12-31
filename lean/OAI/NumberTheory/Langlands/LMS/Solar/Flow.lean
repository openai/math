module

public import OAI.NumberTheory.Langlands.LMS.JAPI

/-!
# Flow along a solar map

`R.flow x z t` runs from z along the Tits direction given by x. Negative time is clamped.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Solar

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] {G L : LMS C}
  (R : G.Solar L)

def flow {A} (x : G A) (z : L A) (t : ℝ) := (R.dir x).ray z t

structure FlowLaws : Prop where
  act {A B} (e : Row.Iso A B) (x : G A) (z : L A) (t : ℝ) :
    R.flow (G.act e x) (L.act e z) t = L.act e (R.flow x z t)
  sum {A B} (h : Row.Same A B) (x : G A) (y : G B) (z : L A) (u : L B) (t : ℝ) :
    R.flow (G.sum h x y) (L.sum h z u) t = L.sum h (R.flow x z t) (R.flow y u t)
  mul {A B} (x : G A) (y : G B) (z : L A) (u : L B) (t : ℝ) :
    R.flow (G.mul x y) (L.mul z u) t = L.mul (R.flow x z t) (R.flow y u t)
  scalar {A} (z : L A) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    R.flow (shift 0 c) z t = shift z (t * c)

end OAI.NumberTheory.Langlands.LMS.Solar
