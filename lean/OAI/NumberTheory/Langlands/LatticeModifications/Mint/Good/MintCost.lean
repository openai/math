module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.PriceCost

/-! Bound on cost (mass of cone) in an exact realization of a heart. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mint.Good

open CategoryTheory
open scoped Ac

variable {H : Heart} {Y : Mint H} (g : Y.Good 1)
include g

lemma mass_up (X : H.C) : Y.metal.price.mass (Y.up.obj X) = len _ X :=
  (g.mass X).trans (one_mul _)

lemma tri_up {A B C : H.C} {a : Mor A B} {b : Mor B C} (h : ShortExactA a b) :
    Y.metal.C.triCat.tri (Y.up.map a) (Y.up.map b) :=
  Cuts.shortExact_iff.mp (g.exact h)

lemma cost_up_end {X : H.C} (f : Mor X X) :
    Y.metal.price.cost (Y.up.map f) ≤ 2 * (len _ X - (len _).rk f) := by
  have e : Y.up.map f = Y.up.map f.factor ≫ Y.up.map f.range.incl :=
    (congrArg (Y.up.map) f.factor_incl.symm).trans (Y.up.map_comp _ _)
  rw [e]
  refine (Y.metal.price.cost_comp_le ..).trans ?_
  rw [Y.metal.price.cost_eq' (g.tri_up f.short_factor),
      Y.metal.price.cost_eq (g.tri_up f.range.short), g.mass_up, g.mass_up]
  rw [two_mul]
  exact add_le_add
    (le_sub_iff_add_le.mpr ((len _).ker_add_rk f).le)
    (le_sub_iff_add_le'.mpr ((len _).sb_add_quot f.range).le)

end OAI.NumberTheory.Langlands.LatticeModifications.Mint.Good
