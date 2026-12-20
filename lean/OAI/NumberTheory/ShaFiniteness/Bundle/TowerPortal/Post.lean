module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Resonance

/-! Swing maps and relinking. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace StagePortal.Swing

variable [D.Strict] {X Y : ObFam C} {x y x' y' : D.Obj}

theorem post_relink
    (S : P.Swing M N) (l : P.Link X x) (m : P.Link Y y) (e : x ≅ₒ x') (d : y ≅ₒ y')
    (t : ℝ) (p hp) (a) :
    S.mapSemi (l.relink e) (m.relink d) t p hp (e a) = d (S.mapSemi l m t p hp a) := by
  have h := S.square l m (l.relink e) (m.relink d) t p p hp hp
    (f := fun _ => Obj.id _) (g := fun _ => Obj.id _) (.of_forall fun _ _ => rfl) a
  rw [l.map_relink, m.map_relink] at h
  exact h

end StagePortal.Swing
end OAI.NumberTheory.ShaFiniteness
