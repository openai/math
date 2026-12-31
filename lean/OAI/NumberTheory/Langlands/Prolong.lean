module

public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.ArchClosure
public import OAI.Topology.Langlands.ClosedSubgroup

/-!
# Prolongations

To speak of points above a fixed place with a chosen projection to the
local Galois group, one should not record just a point: also choose an
embedding into a local algebraic closure inducing the correct absolute value.
We package such choices here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F]

/-- Place point with a compatible localization. -/
@[ext] structure Prolong (ι : ClosureHom ℚ F) (v : Place F) where
  pt : PlacePt K
  place : pt.place ι = v
  loc : ClosureHom F v.Comp
  loc_base : loc.base = algebraMap F v.Comp
  abv (x) : pt.abv x = ‖loc.bar (ι.bar x)‖

namespace Prolong

attribute [simp] place loc_base

variable {K} {ι : ClosureHom ℚ F} {v : Place F}
  (P : Prolong K ι v)

/-- The stabilizer in the field motion group. -/
abbrev D : ClosedSubgroup (ZF K ι) := P.pt.DF ι

theorem times (t : ℝ) : t ∈ v.times ↔ ∃ z ∈ P.D, z.1.toAdd = t := by
  simpa only [place] using P.pt.place_times ι t

end Prolong

end OAI.NumberTheory.Langlands
