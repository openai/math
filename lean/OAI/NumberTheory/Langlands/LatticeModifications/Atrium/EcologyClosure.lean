module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Bountiful
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.TorqueClosure

/-! # Activating Ecology on a bountiful census -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [VelocityKit.{0}]

theorem Atrium.ecology_of (W : Atrium S) [W.Opening] [W.Clean]
    {c : Census} (hc : ∃ ω, Atrium.WholeWinter S c ω) :
    W.Ecology c := by
  have h : Atrium.WholeWinter S c (W.frost c) := Atrium.code_spec S c hc
  have winter (p) (hp : S.Strong p) (l : S.Scope p) :=
    h (l := l) (W.fleet p) hp (W.rigorous p) (W.sweep p)
  refine ⟨winter, ?_, fun h => h.torque (W.sweep _)⟩
  rintro _ l ⟨hp, p, e⟩
  intro y I U f T t A z climate fits on hA
  obtain ⟨valid, eff, paid⟩ := (winter p hp l).lunch
    (D := fun _ => (W.singer p e).vox)
    climate fits.inSeason on (fun _ => (W.member p e).has) hA
  exact ⟨valid, eff, paid⟩

theorem Atrium.ecology (W : Atrium S) [W.Opening] [W.Clean]
    (hd : 0 < S.clock.totalDim) (c : Census) (hc : c.Bountiful) :
    W.Ecology c := by
  exact W.ecology_of (hc S hd)

end OAI.NumberTheory.Langlands.LatticeModifications
