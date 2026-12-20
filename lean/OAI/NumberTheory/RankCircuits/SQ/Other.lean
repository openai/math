/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA
open scoped Classical

set_option synthInstance.maxSize 4096

variable (z : Station) {p q : HPrime}

theorem integralAt_powMat_other (hne : p ≠ q) (e) :
    z.k.IntegralAt q (z.powMat p e) := by
  standardize with hne
  have h : ‖(p.val : Cp q)‖ = 1 :=
    cp_norm_nat_unit.mpr <| fun hd => Ne.symm hne (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp hd))
  intro v i j
  by_cases hi : i = j
  · simp [hi,h]
  · simp [hi]

end OAI.NumberTheory.RankCircuits.Square.Station
