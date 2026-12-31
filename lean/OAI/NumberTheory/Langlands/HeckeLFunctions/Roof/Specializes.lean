module

public import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch.WatchArrow
import OAI.NumberTheory.Langlands.AFBasic

/-! Dictionary for strictness. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve
open scoped Ac

variable {R : Arith} (P : PointFunctor R) {A B : R.Bundle} {f : Mor A.gen B.gen}

abbrev fiberGraph (A B : R.Bundle) (f : Mor A.gen B.gen) :=
  (P.F.bipIso ..).hom.push (P.sp (A.bip B) f.graph)

theorem specializes (hf : A.StrictAt B P.point f) :
    (P.F.map (A.src B f)).IsIso ∧
    fiberGraph P A B f = (P.specArrow A B f).graph :=
  ⟨P.watch.src_iso hf, (P.watch.graph_sp hf).symm⟩

theorem strict_iff (hf : A.Rat B f) :
    A.StrictAt B P.point f ↔
      ∃ g : Mor (P.F A.obj) (P.F B.obj), fiberGraph P A B f = g.graph := by
  refine ⟨fun h => ⟨_,(specializes P h).2⟩, ?_⟩
  rintro ⟨g,hg⟩
  apply (P.watch.strictAt_iff_epic hf).mpr
  have h : bip.fst.push (fiberGraph P A B f) = ⊤ := by
    rw [hg, ← bip.range_graph, ← Mor.range_seq, bip.lift_fst, Mor.range_aid]
  rw [fiberGraph, ← Mor.seq_push, P.F.bipIso_hom_fst] at h
  change (P.F.map (A.src B f)).Epic
  rw [Mor.epic_iff_range, Bundle.src, AF.map_seq, Mor.range_seq]
  exact h

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
