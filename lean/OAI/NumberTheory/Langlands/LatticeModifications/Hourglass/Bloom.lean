module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Passed.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.FullTestCubes

/-!
# Testing a motion on its own
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


variable {n : ℕ} {S : Stock M} {c : Convoy M Idle n}

/-- Select a motion from a prescribed family. We can always isolate it
for a positivity test (sprout a board on the empty base). `sprout_tag` and
`sprout_use` compute exactly the data relevant for positivity and freshness. -/
theorem isolates (ca : S.Cast c) (h : ∀ v, BroadL M S.s (mixed I) (c.board.obj v))
    {m : Motion M n} (sel : c.Selects S.U m) :
    ∃ t Y, let z := {c.fee with year := t}
      Radii S.s m z Y ∧ S.Cast (sprout m z) ∧
      ∀ v, BroadL M S.s (mixed I) ((sprout m z).board.obj v) := by
  obtain ⟨t,Y,rad,-⟩ := ca.motion _ sel
  refine ⟨t,Y,rad,⟨fun q sq => ?_,?_⟩,fun v => ?_⟩
  · apply ca.motion q
    filter_upwards [sel,sq] with i ⟨k,e⟩ ⟨_,e'⟩
    exact ⟨k,e.trans e'⟩
  · filter_upwards [ca.sound,sel] with i snd ⟨k,e⟩ _
    change (m i).Sound
    simpa [e] using snd k
  · exact (Broad.ofParcel (sprout_parcel c rad ca.sound sel (fun v => (h v).clean)
      (fun v => (h v).usage) v)).relax

open DG cpx Cube

/-- Test any cast as a raw diagram. Applies in particular to the isolated
cast produced by `isolates`. For the important 1-cube case, see also
`Passed.switch` (same inputs, specializes acyclicity to an isomorphism). -/
theorem Passed.cast_stage [Serre.Available.{0}] [FoilLaw] {u D} (a : Passed S u D)
    (torch : S.Torch) (ca : S.Cast c)
    (h : ∀ v, BroadL M S.s (mixed I) (c.board.obj v)) (d : ∀ v, D (c.board.obj v)) :
    Acyclic (tot (a.diagram ca.comm h d)) :=
  a.stage (ca.warm torch) ca.comm h d

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
