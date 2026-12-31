module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Graph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-!
# Code graph criterion

Arrows in the code category: among all ambient generic arrows, those
whose graphs pull back to codes on the presenting wire. Degree on cuts
in an interval detected there, too.
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution

public noncomputable section

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} {close : Bool} {W : C}

variable (h : H.Valid close) {A B : H.R.Bundle}
include h

theorem Valid.pull_sub_degree {q : Sq (H.bundle W).gen A.gen}
    (seg : (H.bundle W).form.Segment A.form q) (p : A.Cut) :
    (M.bundle W).d (pull q (H.realize.g.sub p)) =
      (H.bundle W).d q.lo + A.d p := by
  rw [pull_sub, H.realize.d_cut h.cutExact]
  simpa only [Bundle.d_form] using seg.d_pull p

theorem Valid.graph_rat {q : Sq (H.bundle W).gen (bip A.gen B.gen)}
    (seg : (H.bundle W).form.Segment (A.bip B).form q)
    (a : Mor A.gen B.gen) :
    (M.bundle W).d (graph q (H.realize.g.map a)) ≠ ⊥ ↔ A.Rat B a := by
  rw [graph_map, H.realize.d_cut h.cutExact, Bundle.d_ne_bot]
  unfold Bundle.Rat
  simpa only [Bundle.rational_form] using seg.rational_pull a.graph

theorem Valid.rat_arrow_iff {q : Sq (H.bundle W).gen (bip A.gen B.gen)}
    (seg : (H.bundle W).form.Segment (A.bip B).form q)
    (f : Mor (H.realize.g A.gen) (H.realize.g B.gen)) :
    (∃ a, A.Rat B a ∧ H.realize.g.map a = f) ↔
      graph q f ∈ Set.range M.cut ∧ (M.bundle W).d (graph q f) ≠ ⊥ := by
  rw [← h.arrow_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, (h.graph_rat seg a).mpr ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, (h.graph_rat seg a).mp ha, rfl⟩

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution
