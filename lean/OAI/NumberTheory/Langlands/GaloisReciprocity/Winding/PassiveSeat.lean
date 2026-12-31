module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.API
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical

/-!
# Passive sensor states on graph registers

Reference state for winding payment on a product of two passive
alphabets. To specialize also on an active factor, pad it with zero
on that factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith EN Lab Meters Passive

variable [HaveSys] {B : Base} [LengthComplete B.R.G]
    {N : Sky finiteKit B.R} (G : GLift N)
    {T : PlaceTower} (M : Sky.Screen B N (Physical.script T))

def seat (p : Nat.Primes) (ℓ m : ℕ) (t : ℝ) (D E : ALab finiteKit) :
    (B.prime p).system (G.row 1 (D.prod E).lab) :=
  G.loc 1 _ (sensor (Physical.model (M.prime p)) ℓ m t D ⊗ₑ (0 : State _ E.lab))

def seatEval {p : Nat.Primes} (e : (B.prime p).Eval)
    (ℓ m : ℕ) (t : ℝ) (D E : ALab finiteKit) :
    e.system (G.row 1 (D.prod E).lab) :=
  G.fiber 1 e (sensor (Physical.model (M.eval e)) ℓ m t D ⊗ₑ (0 : State _ E.lab))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
