module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Join
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Grid

import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.GridFull

/-! Extension theorem for tower portals. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing.Grid

variable [D.Strict] {X : TowerFam M} {x : Tower N} {R : X.Lats} {R' : x.Lat}
variable (G : S.Grid R R')
variable {a b c d : ℝ} {L K A B : X.Lats} {L' K' A' B' : x.Lat}

/-- Extend compatible links on one chain of windows to a full tower link. -/
theorem extend :
    ∃ (l : S.TLink X x) (h : l.Join R R'), l.root = R ∧
      ∀ a b, l.window (h.down a) (h.down b) = G.cell a b := by
  have root : G.Join R R' := by
    have e : R.down 0 = R := funext fun _ => Lat.down_zero _
    simpa only [e, Lat.down_zero] using G.mark 0
  exact ⟨G.link, root, rfl, fun a b => (G.full_half a (G.mark b)).trans (G.half_cell a b)⟩

end StagePortal.Swing.Grid
end OAI.NumberTheory.ShaFiniteness
