module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.BlendDeep
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.BlendFlash
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Additivity of depth activation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open Tiles

theorem deep_run (p : Pixel X) (q : Port i j) (x : p.pane → S.Flag i) :
    L.base.deep p (fun k => S.run q (x k)) = (L.base.slot X).push q (L.base.deep p x) := by
  rw [Surface.deep, Surface.deep, p.paint_run L.law,
    ← Rack.ge_run, Rack.run_add, L.law.run_age]

theorem depthAdd (l : L.base.Lenses) : (L.canvas l).DepthAdd := by
  intro X ha p _ i j k q r h s t hs ht hst x y hx hy _ _
  have hfire := L.blend_fire _ _ _ (L.blend_deep p hs ht hst x y hx hy)
  have u := congrArg ((field c b).run h.pair) hfire
  rw [Rack.run_add, ← Rack.run_trans, ← Rack.run_trans, h.left_pair, h.right_pair,
    ← L.fire_push _ _ ha.pos, ← L.deep_run] at u
  simp_rw [Rack.run_add, ← Rack.run_trans, h.left_pair, h.right_pair] at u
  exact u

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
