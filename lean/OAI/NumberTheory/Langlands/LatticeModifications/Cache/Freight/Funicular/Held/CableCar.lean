module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Funicular
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Palimpsest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Legs

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps

/-! Remounting a coupon between two revision years. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Funicular

variable {x : Wharf K I Z} {n : x.Next} {k : Funicular n l}
variable {d : Bool} {a w : x.Grain} {p} {e : n.valid p}



open _root_.CategoryTheory

variable (h : k.Held d a e w)
abbrev Held.exec (_ : k.Held d a e w) :
    Shoot n.y.M (load (M := x.M) (k.X.P a p) w) (load (M := n.y.M) (k.Y.P a (n.copy e)) w) :=
  remount n.rev (k.X.P a p) w

theorem Held.seam :
    Carry (k.code h.front.shifted).gross h.book.gross
      (k.X.ovr.feed d (k.X.P a p) w) (k.Y.ovr.legArrow d h.exec) :=
  Contract.carry _ _ (k.X.ovr.track_send _) (k.Y.ovr.track_leg d h.exec h.back.anchor.raise.stop)
    (Eventually.of_forall fun i _ _ =>
      (remount_cube k.cover h.front.holdL d (x.hold_grow h.front.seed)
        k.hold.stamp' (Wharf.hold_tick (z := k.X) i)).natural x.Lamp)


variable [GeneralizedBooleanAlgebra Z] (ok : k.Ready)
include ok

theorem Held.bears :
    k.gate.Bears (crown h.front.anchor.raise h.back.anchor.raise h.book.gross) := by
  have g := h.front.shifted
  refine bears_coupon _ _ _ (ok.tuned g) g rfl (ok.admits g) rfl (f := .id _ _) (u := .id _ _)
    (f' := h.exec) ?_ ?_ (remount_uses k.cover h.front.holdL _ _) ?_ ?_
  · rw [Shoot.tape_id]; exact Tape.uses_id
  · rw [Shoot.tape_id]; exact Tape.uses_id
  · rw [stroke_id]; infer_instance
  · rw [stroke_id, Draw.id_peg, legArrow, stroke_id, Category.id_comp]
    exact h.seam

def Held.flag :
    Flag k.gate (k.X.post d a p w) (k.Y.post d a (n.copy e) w)
      h.front.banner h.back.banner h.book.gross :=
  fly _ _ (h.bears ok) (h.front.minted ok.count) (h.back.minted ok.count') (h.earn ok)

abbrev Held.pulse :
    Pulse k.gate (k.X.post d a p w) (k.Y.post d a (n.copy e) w) :=
  (h.flag ok).val

