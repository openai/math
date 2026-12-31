module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Side
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Slide

/-!
# Window delivering ratio optics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

variable {A : Armor}

abbrev Window.vEye (x : Window A) (d : ℝ) := (A.socket (x.view d)).eye

structure Window.SideLit (x : Window A) : Prop where
  sideOpen : x.SideOpen
  slide {d w} : 0 < d → d ≤ w →
    ∃ s : Bench.Eye.Slide (x.vEye d) (x.vEye w), s.Valid (d/w)

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
