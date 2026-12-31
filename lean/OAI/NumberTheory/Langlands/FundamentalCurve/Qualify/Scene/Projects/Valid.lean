module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Projects.Cell
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Small
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Gathering label laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open MeasureTheory.Langlands SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable {s : Scene t C v} {W : R.N}
variable {l : s.ι → (amp t W C).Label G} (p : s.Projects l)
include p

variable [GermAPI] [LengthComplete R.G] [T2Space G] [SecondCountableTopology G]

theorem Projects.valid (ht : (amp t W C).Valid) :
    ∀ᶠ i in s.F, (l i).Valid := by
  have z := gate_small L
  have b := SmallIndex.box L
  have u := SmallIndex.real
  have := polishSpace_of_lc G
  have m : SmallIndex {E : Set G // MeasurableSet E} := SmallIndex.measurableSets G
  filter_upwards [
    gather z fun Z => gather m fun e => p.size Z ht e.2,
    gather z fun Z => gather m fun e => gather m fun h => p.inter Z e.2 h.2,
    gather z fun Z => gather b fun J => guardP fun le : J ≤ Z.1 =>
      gather m fun e => p.forward (Z := Z) (Z' := (J,Z.2)) (.res Z.2 le) e,
    gather z fun Z => gather (SmallIndex.countable _) fun q => gather u fun w =>
      guardP fun hp : q ∈ t.uses => guardP fun le : w ≤ Z.2 =>
      gather m fun e => p.forward (Z := (Z.1,w)) (Z' := Z) (.rad Z.1 hp le) e
  ] with i si it re ra
  constructor
  · intro I w _ _ e h
    exact it (I,w) ⟨_,e⟩ ⟨_,h⟩
  · intro I w _ h
    exact si (I,w) ⟨_,h⟩
  · intro I J w _ le h
    rw [Tape.resG_amplify]
    exact re (I,w) J le ⟨_,h⟩
  · intro q I a w _ hp le h
    rw [Tape.radSG_amplify]
    exact ra (I,w) q a hp le ⟨_,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
