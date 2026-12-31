module

public import OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Graph
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.AmbientSq
public import OAI.NumberTheory.Langlands.WireSys.ArithModel.WireIntervals
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
import OAI.NumberTheory.Langlands.BipSeq

/-!
# The graph test for a pair of presentations
-/

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open scoped Ac

private theorem pull_iso {D : Ac} [Abel D] {X Y V W : D} {p : Sq X Y} {q : Sq V W}
    {i : IsoA X V} {j : IsoA Y W}
    (h : p.Square q i.hom j.hom)
    (k : q.Square p i.inv j.inv) (u : Sb W) :
    p.pull (j.inv.push u) = i.hom.pull (q.pull u) := by
  rw [IsoA.pull_eq_push]
  exact (Sq.Square.push_pull_iso (e := i.symm) (e' := j.symm) k h u).symm

private theorem prod_seq {D : Ac} [Abel D] {X Y V W A B : D} (p : Sq V X) (q : Sq W Y)
    (i : IsoA V A) (j : IsoA W B) :
    ((Sq.epi i.symm.hom i.symm.hom_epic).seq p).prod ((Sq.epi j.symm.hom j.symm.hom_epic).seq q) =
      (Sq.epi (bip.iso i j).symm.hom (bip.iso i j).symm.hom_epic).seq (p.prod q) := by
  ext x y
  simp [Sq.prod_has, Sq.seq_has, Sq.epi_has, bip.iso]

open ArithmeticIntersections Arith

section

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {H : S.ArithModel}
  {M : T.ArithModel} (m : BasedTMap H.F M.F)

private theorem comm (V W : C) :
    (m.giso (bip V W)).inv ≫ₐ
      m.g.map ((H.R.gen.iso (H.F.bipIso V W)).hom) ≫ₐ
      (m.g.bipIso _ _).hom =
    (M.R.gen.iso (M.F.bipIso V W)).hom ≫ₐ
      (bip.iso (m.giso V) (m.giso W)).symm.hom := by
  have e := m.gAI.symm.app_bip V W
  rw [AF.seq_bipIso, AF.seq_bipIso, AF.seq_bipIso, gen_bipIso, gen_bipIso,
    IsoA.trans_refl, IsoA.trans_refl] at e
  exact congrArg IsoA.hom e

variable {X Y : H.R.G} {V W : C}

private theorem pair (p : Sq (H.bundle V).gen X) (q : Sq (H.bundle W).gen Y)
    (f : Mor (m.g X) (m.g Y)) :
    (m.giso _).hom.push ((m.exactG.sq (H.bipSq p q)).pull (m.g.graphSb f)) =
      (M.bipSq (transport m p) (transport m q)).pull f.graph := by
  simp only [transport, bipSq, AF.graphSb_eq,
    AF.Exact.sq_seq, AF.Exact.sq_epi, prod_seq, Sq.seq_pull, Sq.epi_pull]
  rw [pull_iso (m.exactG.square_sq_prod_hom p q)
    (m.exactG.square_sq_prod_inv p q), IsoA.push_eq_pull]
  rw [← Mor.seq_pull, ← Mor.seq_pull, ← Mor.seq_pull]
  rw [Mor.seq_assoc, comm]

/-- Transport takes graph lift to graph lift. -/
public theorem transport_graph (p : Sq (H.bundle V).gen X) (q : Sq (H.bundle W).gen Y)
    (f : Mor X Y) :
    m.cut ((H.bipSq p q).pull f.graph) =
      (M.bipSq (transport m p) (transport m q)).pull (m.g.map f).graph := by
  rw [← pair, AF.graphSb_eq, ← AF.sub_graph, BasedAddMap.cut, m.exactG.sub_sq_pull]
  simp [← Mor.seq_push]

end

namespace Resolution

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {M : S.ArithModel}
  {H : M.Resolution} {X Y : H.R.G} {V W : C}

/-- For a pair of presentations, our graph lift is just the ambient
graph pulled back along the pair of realized presentations. -/
public theorem graph_pair (p : Sq (H.bundle V).gen X) (q : Sq (H.bundle W).gen Y)
    (f : Mor (H.realize.g X) (H.realize.g Y)) :
    graph (H.bipSq p q) f = (M.bipSq (ambient p) (ambient q)).pull f.graph :=
  pair H.realize.toBasedTMap p q f

public theorem ambient_pull (p : Sq (H.bundle W).gen X) (u : Sb (H.realize.g X)) :
    (ambient p).pull u = pull p u := by
  rw [pull, IsoA.push_eq_pull]
  simp only [ambient, transport, Sq.seq_pull, Sq.epi_pull]
  rfl

end Resolution
end OAI.NumberTheory.Langlands.WireSys.ArithModel
