/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Troupe
public import OAI.NumberTheory.RankCircuits.Assembly.Post
public import OAI.NumberTheory.RankCircuits.Assembly.Realize
public import OAI.NumberTheory.RankCircuits.NSA.Slow

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open Filter

section
omit [PlaceAPI]

/-- Comparator parameter. -/
abbrev Gear.ex {r} (G : Gear r) : HParam := std (Param.x r G.m 0)

end

namespace Cab

variable (F : Cab z)

/-- Strip ballet. -/
abbrev dance (G : Gear z.rankR) (d : Recipe) (q : Strip) (ε : ℝˢ) :=
  F.showPlay d q ε y₀ G.ex (q.slot ε)

/-- Target from Alignment. -/
def Choreography :=
  ∀ G : Gear z.rankR, ∀ᶠ ε in Slow, ∃ K : ℝ, 1 ≤ K ∧
    ∀ d q, (F.dance G d q ε).Quota (z.torque.body (q.slot ε) 0) K

end Cab
