module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WideFeeDial

/-!
# Annual window-through-window economics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open PIT

variable {B : Bench}

def Locker.Pay.Faces {x : Locker B} (a b : x.Pay) (r : ℝ) : Prop :=
  ∃ t : Lamp.Prefix a.lamp b.lamp r 1, ∀ {X} (E : x.c.Cut X),
    t.dial.copy t.eq (a.showCut E) = b.showCut E

/-- The wider pay film shows every gear image also shown on the narrower film.
On the narrow clear pieces the ratio of prices is `d/w`. -/
def Window.SideOpen {A} (x : Window A) : Prop :=
  ∀ (d w e : ℝ), 0 < d → d ≤ w → (x.pay d e).Faces (x.pay w e) (d/w)

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
