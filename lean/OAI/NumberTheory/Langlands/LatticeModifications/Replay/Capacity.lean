module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Loud
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Price.Hrank
import OAI.NumberTheory.Langlands.Price.Mass

/-! # Capacity of left wires -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


lemma Film.length (F : Film E P h) (b : Spin h) (rect : P.Rectangular)
    (σ) (A : Blend R) (pos : band R (E.L.obj A.val)) :
    P.rank (F.A σ A) * lengthR R F.B = (R.Q 0).r R.f (E.L.obj A.val) := by
  have w := (lengthR R).iso (F.cast b σ A pos)
  rw [show lengthR R (P.op (F.A σ A) F.B) = _ from rect _ _, lengthR,b.rank] at w
  exact w.trans ((R.Q 0).sine_H ..)

lemma Loud.left {p t : ℝ} (l : Loud F p) (r : Receiver F D) (B : 0 < lengthR R F.B)
    (A : Blend R) (h : (R.X 1).Q.mass A.val ≤ t) :
    len D (r.lhs A) ≤ p * t / lengthR R F.B := by
  rw [le_div_iff₀ B, Receiver.lhs, r.d.left_len,
    F.length r.b l.rect r.σ A (r.pos A)]
  exact ((R.Q 0).r_le_mass ..).trans
    ((l.bound _).trans (mul_le_mul_of_nonneg_left h l.cost))

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
