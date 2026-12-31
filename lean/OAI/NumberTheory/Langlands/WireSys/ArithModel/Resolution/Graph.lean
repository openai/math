module

public import OAI.NumberTheory.Langlands.ResolutionResolution
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.AF.AFProdSb
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Graph criterion

In a horizontal category, a generic arrow is retained iff the graph pulls
back to a retained cut under an interval presentation. We use an arbitrary
presentation of the biproduct; for two separate presentations use their sum.
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution

public noncomputable section

open ArithmeticIntersections Arith

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} {close : Bool} {W : C}
variable {X Y : H.R.G}

/-- A cut on an interval (of wire `W`), pulled back in realization. -/
@[expose]
def pull (q : Sq (H.bundle W).gen X) (p : Sb (H.realize.g X)) : (M.bundle W).Cut :=
  (H.realize.giso W).hom.push ((H.realize.exactG.sq q).pull p)

theorem pull_sub (q : Sq (H.bundle W).gen X) (p : Sb X) :
    pull q (H.realize.g.sub p) = H.realize.cut (q.pull p) := by
  rw [pull, ← H.realize.exactG.sub_sq_pull]
  rfl

variable (h : H.Valid close)

include h in
theorem Valid.mem_cut_iff (q : Sq (H.bundle W).gen X) (p : Sb (H.realize.g X)) :
    pull q p ∈ Set.range M.cut ↔ p ∈ Set.range H.realize.g.sub := by
  constructor
  · rintro ⟨a, ha⟩
    rw [← h.realize_cut] at ha
    refine ⟨q.push (H.cut a), ?_⟩
    have e : H.realize.g.sub (H.cut a) = (H.realize.exactG.sq q).pull p := by
      have := congrArg (H.realize.giso W).inv.push ha
      simpa [BasedAddMap.cut, pull, ← Mor.seq_push] using this
    rw [H.realize.exactG.sub_sq_push, e]
    simp
  · rintro ⟨b, rfl⟩
    refine ⟨H.ofCut (q.pull b), ?_⟩
    rw [pull_sub, ← h.realize_cut, h.full.cut_ofCut]

/-- The graph lift on a presenting wire. -/
@[expose]
def graph (q : Sq (H.bundle W).gen (bip X Y))
    (f : Mor (H.realize.g X) (H.realize.g Y)) : (M.bundle W).Cut :=
  pull q (H.realize.g.graphSb f)

theorem graph_map (q : Sq (H.bundle W).gen (bip X Y)) (f : Mor X Y) :
    graph q (H.realize.g.map f) = H.realize.cut (q.pull f.graph) := by
  rw [graph, AF.graphSb_eq, ← AF.sub_graph]
  simp [← Mor.seq_push, pull_sub]

include h in
theorem Valid.arrow_iff (q : Sq (H.bundle W).gen (bip X Y))
    (f : Mor (H.realize.g X) (H.realize.g Y)) :
    (∃ a, H.realize.g.map a = f) ↔ graph q f ∈ Set.range M.cut := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨H.ofCut (q.pull a.graph), ?_⟩
    rw [graph_map, ← h.realize_cut, h.full.cut_ofCut]
  · rw [graph, h.mem_cut_iff]
    rintro ⟨p, hp⟩
    exact H.realize.faithfulG.exists_of_sub_graph _ _ hp

end

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution
