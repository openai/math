module

public import OAI.NumberTheory.Langlands.Probe.CurryAPI

/-!
# Currying compatible with generators in both directions (seam)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open _root_.CategoryTheory DG CategoryTheory.Functor AxisSum

variable {ι κ G : Type}
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {d : ι → ℕ} {e : κ → ℕ} {T : DGCat}

structure AxisCurry.Broad (c : AxisCurry G d e T) : Prop where
  left (y : κ → G) :
    panel G d T ⋙ (whiskeringLeft ..).obj
      (c.cur.h ⋙ ((vert T (Probe.corner e y)).post (shape G d)).h) =
    lineL d e y ⋙ panel G (Sum.elim d e) T
  right (x : ι → G) :
    panel G e T ⋙ (whiskeringLeft ..).obj
      (c.cur.h ⋙ eval G d (cat G e T) x) =
    lineR d e x ⋙ panel G (Sum.elim d e) T

universe u

class BroadAPI : Prop where
  exists_broad {ι κ G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (d : ι → ℕ) (e : κ → ℕ) (T : DGCat.{u}) [Stable T] :
    ∃ c : AxisCurry G d e T, c.Broad

end OAI.NumberTheory.Langlands.Probe
