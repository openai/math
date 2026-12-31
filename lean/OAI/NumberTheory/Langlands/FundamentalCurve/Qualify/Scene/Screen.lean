module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.OpenFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Exists

/-!
# Realizing cells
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

variable {s : Scene t C v} {W : R.N}

structure Projects (s : Scene t C v) {W : R.N}
    (l : s.ι → (amp t W C).Label G) : Prop extends s.Frame W where
  showCell (Z : Gate L) {E : Set G} (h : MeasurableSet E) :
    s.Seen Z (screen D W Z h) (fun i => (l i).cell Z.1 Z.2 E)
  dark (i) (Z : Gate L) {E : Set G} :
    ¬ MeasurableSet E → (l i).cell Z.1 Z.2 E = ⊥

theorem Frame.projects [R.Coherent] (fr : s.Frame W) :
    ∃ l : s.ι → (amp t W C).Label G, s.Projects l := by
  classical
  have ex (Z) (E) (h : MeasurableSet E) :
      ∃ x, s.Seen Z (screen D W Z h) x :=
    s.seen_exists Z _ fun ε he => (fr.frame Z Z h ε he).imp fun _ => And.left
  choose x hx using ex
  let y (Z E) (i) := if h : MeasurableSet E then x Z E h i else ⊥
  refine ⟨fun i => ⟨fun I w E => y (I,w) E i⟩, fr, ?_, ?_⟩
  · intro Z E h
    change s.Seen Z _ (y Z E)
    simpa [y, h] using hx Z E h
  · intro i Z E h
    exact dite_eq_right h

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
