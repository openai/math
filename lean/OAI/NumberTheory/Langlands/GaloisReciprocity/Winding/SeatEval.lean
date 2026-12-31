module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PassiveSeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-!
# Evaluation and validity of the seat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith EN Lab Meters Passive

variable {B : Base} {N : Sky finiteKit B.R}
    {T : PlaceTower} {M : Sky.Screen B N (Physical.script T)}
    (h : M.Valid Set.univ Physical.rate 1)
    {p : Nat.Primes} (e : (B.prime p).Eval) (ℓ m : ℕ) (t : ℝ) (D E : ALab finiteKit)

include h in
lemma valid_model_eval [Digit.API] :
    (Physical.model (M.eval e)).Valid 1 :=
  Physical.valid (h.good_eval trivial e) zero_lt_one (h.rate_fiber e)

section

variable [N.Good]

include h in
lemma reg_sensor :
    N.reg (sensor (Physical.model (M.prime p)) ℓ m t D) := by
  unfold sensor
  split
  · exact h.reg (p := p) trivial ⟨_,_⟩
  · exact (N.evalGood _).reg_warm t ((N.evalGood _).reg_zero _)

lemma eval_sensor :
    N.eval e (sensor (Physical.model (M.prime p)) ℓ m t D) =
      sensor (Physical.model (M.eval e)) ℓ m t D := by
  unfold sensor
  split
  · rfl
  · have s := N.evalGood (B.prime p)
    rw [anchor,s.eval_warm _ _ (s.reg_zero _),s.eval_zero]
    rfl

end

variable [HaveSys] [B.R.Coherent] (G : GLift N) [G.Sound]
include h

lemma sections_seat : (B.prime p).sections.Good (seat G M p ℓ m t D E) := by
  let := G.blue
  have s := N.evalGood (B.prime p)
  exact G.sections _ _ (s.reg_tens (reg_sensor h ..) (s.reg_zero _))

lemma rep_seat :
    (B.prime p).sections.rep (seat G M p ℓ m t D E) e = seatEval G M e ℓ m t D E := by
  let := G.blue
  have s := N.evalGood (B.prime p)
  have g := reg_sensor h (p := p) ℓ m t D
  rw [seat, G.eval _ _ _ (s.reg_tens g (s.reg_zero _)), s.eval_tens _ g (s.reg_zero _),
    s.eval_zero, eval_sensor]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
