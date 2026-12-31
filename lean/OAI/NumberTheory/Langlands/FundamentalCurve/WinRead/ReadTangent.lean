module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import Mathlib.Topology.Order.Basic

/-!
# Tangents
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

/-- Exact specialization on a subsystem. -/
structure Lights (p : WinRead S) (H : S.Sub) : Prop where
  sp_sup {X} {x y : S.pred X} : H.mem x → H.mem y → p.sp (x ⊔ y) = p.sp x ⊔ p.sp y
  sp_inf {X} {x y : S.pred X} : H.mem x → H.mem y → p.sp (x ⊓ y) = p.sp x ⊓ p.sp y
  sp_map {X Y} (f : Mor X Y) {x} : H.mem x → p.sp (S.map f x) = p.map f (p.sp x)
  sp_pre {X Y} (f : Mor X Y) {x} : H.mem x → p.sp (S.pre f x) = p.pre f (p.sp x)

/-- Agreement in the short-duration limit. -/
def Matches (p : ℝ → WinRead S) {X} (x y : S.pred X) : Prop :=
  Tendsto (fun d => dist ((p d).sp x) ((p d).sp y) / d) (𝓝[>] 0) (𝓝 0)

/-- The short-duration limit modeled by a retraction to the exact subsystem. -/
structure Tangent (p : ℝ → WinRead S) (H : S.Sub) (r : ∀ {X}, S.pred X → S.pred X) :
    Prop where
  good (d) : (p d).Good d
  lights (d) : (p d).Lights H
  mem {X} (x : S.pred X) : H.mem (r x)
  matches' {X} (x : S.pred X) : Matches p x (r x)

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
