module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Bow
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut.Arch
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Ascent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.HandLaw.BareLaw
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Silver

/-!
# Closure: horizontal tether
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT

theorem BowLaw.proved : BowLaw := by
  have := DG.roofLaw
  have := openWater
  have := bareHand
  have := harborCore
  have := bareHandLaw
  constructor
  intro I K _ T _ x U P r D D' F m n h k u _ _ sm tm sn tn σ _ d A o θ R w g j
  have a := hall ⟨x,U,F,m⟩ h
  have b := hall ⟨x,U,F,n⟩ k
  have v : Taut.Orbit x U F m n := ⟨(h.tester k u).covers,u.kit k.sound,u.rate⟩
  refine Taut.backward v (Bare.HandLaw.kept a.ready.dock a.ready.key)
    (Bare.HandLaw.kept b.ready.dock b.ready.key) b.press ?_ w g j
  intro q z f
  exact Bare.Dock.fired a.ready.dock q.ok.toParcel.free (by rw [z]; exact le_refl _) f

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
