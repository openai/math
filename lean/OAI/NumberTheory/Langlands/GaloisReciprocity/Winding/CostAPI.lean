module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCost.Cost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GLiftMarkers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Interpolable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds

/-!
# The winding cost theorem (statement)

The constant is uniform also over arithmetic
realizations including Gaussian lifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Mixed Meters

class WindCostAPI : Prop where
  windCost {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) (hρ : Interpolable ρ) (F : GField) :
    ∃ c : ℝ, 0 < c ∧ ∀ [HaveSun]
      {B : Base} [B.Valid] {T : PlaceTower} {s : Spindle B.R} {d : Flow B s}
      {N : Sky finiteKit B.R} {G : GLift N} {M : Sky.Screen B N (Physical.script T)},
      s.Valid B.pal Set.univ 1 → d.Good T → G.Good → M.Valid Set.univ Physical.rate 1 →
      Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil) →
      WindCost B (markers G) ρ F c

export WindCostAPI (windCost)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
