module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Local

/-!
# Visible phase cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

/-- Local target for a phase cell. -/
def screen (D : R.wires.SubRightAct (TimeGroup G)) (A : R.N)
    (Z : Gate L) {E : Set G} (h : MeasurableSet E) :=
  tick D A (Z.1.bar h.compl)

structure Frame (W : R.N) : Prop where
  rank : (R.ofN W).rank = 1
  frame (Z Z' : Gate L) {E : Set G} (h : MeasurableSet E) :
    ∀ ε : ℝ, 0 < ε → ∃ a : SeedExpr D W,
      s.δ Z (screen D W Z h) (ext a) < ε ∧ s.δ Z' (screen D W Z' h) (ext a) < ε

abbrev glass {R : Arith} [R.NeutralTensor] (W C : R.N) := R.ofN (W ⊗ₒ C)

abbrev amp (t : Tape P L) (W C : R.N) := t.amplify (glass W C)

/-- A returned label realizing phase in all slots. -/
structure Shows {W : R.N} (l : s.ι → (amp t W C).Label G) : Prop where
  rank : (R.ofN W).rank = 1
  tape : (amp t W C).Valid
  valid : ∀ᶠ i in s.F, (l i).Valid
  tick (Z : Gate L) {g : Profile G} : g ≤ Z.1.profile →
    s.Seen Z (tick D W g) (fun i => (l i).slotK Z.1 Z.2 g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
