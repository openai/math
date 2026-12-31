module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Flow

/-! # Pairing inputs for repair -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab

class PairGear : Prop where
  interp_right {G : Geo finiteKit} {X Y : L} (x : State G X)
      (y : State G Y) (a b : ℝ) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp (x ⊗ₑ anchor G Y a) (x ⊗ₑ warm y b) t =
      x ⊗ₑ warm (interp 0 y t) ((1-t)*a+t*b)

  grade_fst {G : Geo finiteKit} [Control G] [Split G] {X Y : L}
      (z : State G (X.prod Y)) (a : State G X) :
    dist (grade z).1 a ^ 2 ≤ dist z (a ⊗ₑ 0) ^ 2

  ceiling {G : Geo finiteKit} [Control G] [Split G] {A : AL}
      {z : State G A.lab} {r : Em G A} {t} :
    LowAll z 0 → r ≤ Em.c G A t → pairing z r.state ≤ t * lon z

  robust {G : Geo finiteKit} [Control G] [Split G] {A : AL} {X : L}
      (r : Em G A) (x : State G X) (f : X → A) :
    Strengthens (promote r x f) x

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
