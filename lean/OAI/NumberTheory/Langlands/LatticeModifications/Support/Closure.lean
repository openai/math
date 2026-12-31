module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.SupportTheorem.Statement
import OAI.NumberTheory.Langlands.LatticeModifications.Support.Beacon
import OAI.NumberTheory.Langlands.LatticeModifications.Support.Bridge
import OAI.NumberTheory.Langlands.AG.Concrete.HigherClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.PitchClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TwistPQClosure
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsClosure

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG
open scoped AG.Concrete LatticeModifications.Concrete

theorem theorem_closed (p : ℕ) [Fact p.Prime] : SupportTheorem p := by
  apply support_cond
  · intros; exact Orbits.orbit_theorem p _ _
  · intros; infer_instance
  · intro k _ _ _ n E _ u hu
    exact jet.exists_high p k n E hu
  · intro k _ _ _
    have := chowField k p
    have := chartedAPI k
    obtain ⟨_, _, F⟩ := AG.Concrete.expound p k
    exact ⟨F.some.book, F.some.ordinary, by intro G A X _ _; exact bridge p F.some⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Support
