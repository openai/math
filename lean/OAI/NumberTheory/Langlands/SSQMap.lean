module

public import OAI.NumberTheory.Langlands.ArithSSQ
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Mapping strict subquotients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

lemma AddMap.satMono (m : AddMap R S) {A B : R.C} {f : Mor A B} (h : f.SatMono) :
    (m.c.map f).SatMono := by
  have := h.bundle
  exact (m.exactC ⟨h.monic,f.exact_range,f.range.proj_epic⟩).satMono

namespace SSQ

variable {X Y X' Y' : R.Bundle} (q : SSQ X Y) (m : AddMap R S)

def map : SSQ (m.bundle X) (m.bundle Y) :=
  ⟨m.bundle q.M, m.c.map q.i, m.c.map q.p, m.satMono q.sat, m.exactC.map_epic q.epic⟩

lemma map_obj : (q.map m).obj = m.exactC.sq q.obj :=
  (m.exactC.sq_span ..).symm

lemma map_gen : (q.map m).gen = m.exactG.sq q.gen := by
  rw [gen, gen, m.exactG.sq_span]
  exact Sq.span_congr (m.bundle_map ..) (m.bundle_map ..)

lemma map_pull (U : Y.Cut) :
    (q.map m).gen.pull (m.g.sub U) = m.g.sub (q.gen.pull U) := by
  rw [map_gen, m.exactG.sub_sq_pull]

lemma map_hi : (q.map m).gen.hi = m.g.sub q.gen.hi := by
  rw [map_gen, m.exactG.sq_hi]

lemma map_lo : (q.map m).gen.lo = m.g.sub q.gen.lo := by
  rw [map_gen, m.exactG.sq_lo]

lemma square_app (n : AddMap R S) (a : AT m.c n.c) :
    (q.map m).obj.Square (q.map n).obj (a.app X.obj) (a.app Y.obj) := by
  rw [map_obj, map_obj]
  exact m.exactC.square_app n.exactC a q.obj

variable {q}

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.map {r : SSQ X' Y'} {f g} (h : q.obj.Square r.obj f g) :
    (q.map m).obj.Square (r.map m).obj (m.c.map f) (m.c.map g) := by
  rw [map_obj, map_obj]
  exact m.exactC.square h

end SSQ
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
