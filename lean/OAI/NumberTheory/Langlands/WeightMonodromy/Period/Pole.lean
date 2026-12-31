module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Arena
public import OAI.ArithmeticGeometry.Langlands.Adic.Degree
public import OAI.NumberTheory.Langlands.Param.Embedding

/-!
# Pole data

Input to the annulus-motion construction. `Pole` describes the
uniformizer system and the local motion-to-Galois comparison needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

open Adic

variable (P : Spread)

local notation "C♭" => Tilt P.p (Cp P.p)

structure Pole (z : C♭) (K : ℕ) : Prop where
  big : 1 ≤ K
  depth : Depth P.p z (1 / P.ram)
  fixed (i) : P.base.galMap i • z.sharp = z.sharp
  generates : Param.Generates z
  realize (H j : ℕ) (hH : K < H) (y : C♭ →+* C♭)
    (hy : ∀ a, ‖y a‖ = ‖a‖) (hf : FiniteFrob y (P.f * j))
    (hz : Deep P.p ((y z).sharp - z.sharp) H) :
    ∃ g, SharpClose y (P.base.galMap g) H ∧
      AbsGal.degree P.L g = Multiplicative.ofAdd (j : ZHat) ∧
      ∀ l : ℕ, l + K ≤ H → Deep P.p (y z - P.base.galMap g • z) (P.p ^ l)

def PoleAPI : Prop := ∀ P : Spread, ∃ z K, Pole P z K

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
