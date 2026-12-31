module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Crown
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Kick
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Contract

/-! Tick formula for yokes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

namespace Tube

variable {a : Tube l H M} {b : Tube l H N}

variable {s : Batch M.N} {s' : Batch N.N}
variable {k : Road a.stamp s} {k' : Road b.stamp s'}
variable {x : Grain M.N} {x' : Grain N.N}

theorem yoke_rep (w : a.Plug k x) (w' : b.Plug k' x')
    (u : a.Warm k (a.flick x)) (u' : b.Warm k' (b.flick x'))
    (c : Contract ((a.dial s).rate x) ((b.dial s').rate x')) :
    ∀ᶠ t in l, ∀ h, rep (yoke w w' c.gross).hom t =
      a.via.map (kick a.U a.lamps k x.box (a.tick t)) ≫ₐ
      (c.act t h).hom ≫ₐ
      b.via.map (kick b.U b.lamps k'.symm x'.box (b.tick t)) := by
  have z := (w.track_kick u).comp ((track_rep c.gross.hom).comp (w'.track_inv u'))
  filter_upwards [z.eventually, c.rep_hom] with t e d
  intro h
  rw [← d h]
  exact e

