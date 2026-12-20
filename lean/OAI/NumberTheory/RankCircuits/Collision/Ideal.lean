/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Twist
public import OAI.NumberTheory.RankCircuits.Collision.Cast
public import OAI.NumberTheory.RankCircuits.Assembly.Realize
public import OAI.NumberTheory.RankCircuits.Assembly.Register

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)


namespace Collision

/-- Replay precision. -/
abbrev gR := QS 700000

@[trop_unfold] def Rad (ε : ℝˢ) : Prop :=
  0 < ε ∧ ε ≼ 1 ∧ gR.Mod ε⁻¹

end Collision

namespace Assembly.Cab
variable (d : Recipe) (q : Strip) (j : d.Run) (ε : ℝˢ)

/-- Packed vote, ε units, lane id. -/
def page (s : Slot) := (F.stage ε y₀ s).vote d q (j.val + 1) ε (iid lane)

/-- Qualification of ideal (unaided by any affordability). -/
structure Wavy (χ : Window.Color) (A : (z.main.X (q.slot ε)).Flag) : Prop where
  near : A.Nudged (F.lamp (q.slot ε) y₀) (ε * std (q.D d) / 4)
  steady (u) : z.main.Stable (q.slot ε) gR (A.cut u)
  replay (m : z.main.G.Mod ε⁻¹) : Dark gR (A.scale ε⁻¹ m)
    ((F.twist χ (q.slot ε)) • F.page d q j ε (q.slot ε))

/-- Ideal on unmarked slot, lane id. Typical raw flag in archive units. -/
def ideal (χ : Window.Color) : (z.main.X (q.slot ε)).Flag :=
  @Classical.epsilon _ ⟨0⟩ (F.Wavy d q j ε χ)

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
