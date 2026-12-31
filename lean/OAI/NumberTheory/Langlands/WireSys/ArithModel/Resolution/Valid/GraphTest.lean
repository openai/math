module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.AmbientSq
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.WireIntervals
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Valid.CodeGraph
import OAI.NumberTheory.Langlands.WireSys.ArithModel.GraphPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Arrows in horizontal categories (Paper 2)

Use the presentations from `Presents`. Since any arithmetic map is
faithful (on coherent and generic categories), these arrows are specified
by their realizations. Here are the graph criteria determining which
arrows between ambient generic objects arise; and integrality reflection.
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution

public noncomputable section

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} {close : Bool} {W : C}

variable (h : H.Valid close)
include h

theorem Valid.generic_arrow {X Y : H.R.G} {V : C}
    (p : Sq (H.bundle V).gen X) (q : Sq (H.bundle W).gen Y)
    (f : Mor (H.realize.g X) (H.realize.g Y)) :
    (∃ a, H.realize.g.map a = f) ↔
      (M.bipSq (ambient p) (ambient q)).pull f.graph ∈ Set.range M.cut := by
  rw [← graph_pair]
  exact h.arrow_iff _ f

variable {A B : H.R.Bundle}

theorem Valid.code_arrow {V : C}
    {p : Sq (H.bundle V).gen A.gen} {q : Sq (H.bundle W).gen B.gen}
    (hp : (H.bundle V).form.Segment A.form p)
    (hq : (H.bundle W).form.Segment B.form q)
    (f : Mor (H.realize.g A.gen) (H.realize.g B.gen)) :
    (∃ a, A.Rat B a ∧ H.realize.g.map a = f) ↔
      let g := (M.bipSq (ambient p) (ambient q)).pull f.graph
      g ∈ Set.range M.cut ∧ (M.bundle (bip V W)).d g ≠ ⊥ := by
  rw [← graph_pair]
  exact h.rat_arrow_iff (H.segment_bipSq hp hq) f

theorem Valid.integral_iff (a : Mor A.gen B.gen) :
    (H.realize.bundle A).Integral (H.realize.bundle B) (H.realize.g.map a) ↔ A.Integral B a :=
  h.cutExact.integral_iff A B H.realize.faithfulC a

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution
