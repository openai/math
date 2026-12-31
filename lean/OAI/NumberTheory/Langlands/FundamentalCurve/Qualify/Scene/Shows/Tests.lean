module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Shows.Thin
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Cross
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Small
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrTurn

/-!
# Tests under display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open SetTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {E : B.R.wires.SubRightAct (TimeGroup H)} {q : G →ₜ* H}
variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable {C W : B.R.N} {L : ℝ} {t : Tape B.P L} {v : Sight B.P D}
variable {s : Scene t C v} {l : s.ι → (amp t W C).Label G}
variable (showing : s.Shows l) (o : Over B D E q)
include showing o

variable [GermAPI] [TangentAPI] [Jet.RecoveryAPI]
variable [T2Space H] [SecondCountableTopology H]

theorem Shows.tests (sync : Sync D v.γ v.θ)
    (sep : ∀ᶠ i in s.F, ((l i).post q).Separation)
    (A Y) (h : Member E A Y) (ry : (B.R.ofN A).Rational Y) :
    ∀ᶠ i in s.F,
      Jet.Tested ((l i).post q) (B.R.ofN A) (fun z => turn E A z Y) := by
  have r := SmallIndex.real
  filter_upwards [showing.valid, sep, showing.thin o sync h,
    gather (gate_small L) fun Z => s.exhibit_price showing.rank Z (o.mem h) ry,
    gather (gate_small L) fun Z => gather (SmallIndex.box L) fun J =>
      gather r fun x => gather r fun y => gather (SmallIndex.countable _) fun p =>
      guardP fun hp : p ∈ t.uses => gather (SmallIndex.countable _) fun j =>
      guardP fun cr : Cross p j Z.1 J x y =>
        s.exhibit_cross W (o.mem h) hp cr Z.2] with i v sep thin pr cr
  refine Jet.PreTest.tested (J := fun I w => s.exhibit W (I,w) i Y) ?_ showing.tape
    (v.post q o.onto) sep
  refine ⟨⟨continuous_turn o.cover.continuous, fun z =>
    (h.rk_turn z).trans (h.rk_turn _).symm, thin,
    fun w _ _ hp c => cr (_,w) _ _ _ _ hp _ c⟩, h.rat o.cover ry, ?_, ?_⟩

  · intro z
    rw [h.one]
    exact h.rd o.cover ry z
  · intro I w
    rw [h.one]
    exact pr (I,w)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
