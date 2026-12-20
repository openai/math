/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ideal
public import OAI.NumberTheory.RankCircuits.Por.Table

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Igneous Freeze VF ScaleSeq Assembly Por

/-- Standard reward and echo primes. -/
def airspace (z : Archive) := {p : Nat.Primes | p ∉ z.E.bad}

/-- Slow tangent or arc scale. -/
@[trop_unfold] def Light (x : ℝˢ) :=
  0 < x ∧ x ≺ 1 ∧ (QS 10000).Mod x⁻¹

variable [PlaceAPI]
variable {z : Archive}

structure Compass (F : Cab z) (ξ ε : ℝˢ) where
  arc : Light ξ
  tangent : Light ε
  sharp : ∀ p, p ∉ z.E.bad → Real.sin (z.E.θ p) ≠ 0
  table : Por.Table (F.ret y₀) (fun s w => F.move s w y₀) ξ ε (by trop)

lemma Compass.rad {F : Cab z} {ξ ε} (R : Compass F ξ ε) : Rad ε := by trop [R.tangent]

end OAI.NumberTheory.RankCircuits.Collision
