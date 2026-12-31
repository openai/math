module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.SatakeEq.Defs

/-!
# Placement data for the simultaneous Satake equations

Use all Lie quotients of the ambient compact group as levels. In particular one can
work with arbitrarily high levels where the preimage of the F subgroup is exact.
Frobenius representatives are all actual placements in the full group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.SatakeEq

open _root_.Filter

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Projection at one level. -/
def levelMap (q : LieQuotient K) : ZF K ι →ₜ* TimeGroup q.G :=
  (TimeGroup.map q.proj).comp (ZF.subtype K ι)

variable [Stabilizers K]

/-- Placement data. -/
def motionPlacements : PlacementData (ZF K ι) (FinPlace F) where
  levels := map (fun q ↦ (levelMap K ι q).toMonoidHom.ker) atTop
  places := cofinite
  frobs := frobs K ι

theorem hasLifts_motion (p : FinPlace F → ZF K ι → Prop) :
    HasLifts (motionPlacements K ι) p ↔
      ∀ᶠ q in atTop, ∀ᶠ v in cofinite, ∀ f₀ ∈ frobs K ι v,
        ∃ f, levelMap K ι q f = levelMap K ι q f₀ ∧ p v f := by
  have e (q) (x y) :
      x⁻¹ * y ∈ (levelMap K ι q).toMonoidHom.ker ↔ levelMap K ι q y = levelMap K ι q x := by
    change levelMap K ι q _ = 1 ↔ _
    rw [map_mul, map_inv, inv_mul_eq_one, eq_comm]
  simp only [HasLifts, motionPlacements, eventually_map, e]

end OAI.NumberTheory.Langlands.SatakeEq
