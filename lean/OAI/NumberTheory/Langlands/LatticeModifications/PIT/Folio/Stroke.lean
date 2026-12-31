module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Oar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Folio
variable {ι : Type} (F : Folio M D ι)

variable {F}
open Bench.Thread

abbrev Bound.stroke (b : F.Bound) {x y} (f : F.seeds.edge x y) (p : F.Token)
    (hx : F.roll.live x p) (hy : F.roll.live y p) (j : ∀ i, M.Mask i) :
    Arr (Folio.wire b x p hx) (Folio.wire b y p hy) :=
  fun i => (F.stroke f p).fire i (j i)

variable [Rollout.Tools]

lemma Bound.stroke_load (b : F.Bound) (o : F.hedge.Open)
    (x : F.seeds.Obj) (a d : F.thread) (f : Arr a d)
    (hf : Supported F.hedge.region f) (p) (hx : F.roll.live x p) (j : ∀ i, M.Mask i) :
    thenDo (left (Folio.wire b x p hx) f) (Thread.wire (b.rollout x d p hx).hom) =
      thenDo (Thread.wire (b.rollout x a p hx).hom)
        (b.stroke (o.load x a d f hf) p hx hx j) := by
  funext i
  exact Rollout.step_add M i (F.stamp.batch i) (x.1.1.atom i) (p.val.box i) (f i)

namespace Liner

variable [Serre.Available.{0}] {s : F.Setting} (l : F.Liner s)

abbrev shear (x a p) (h : F.roll.live x p) :
    IsoA (s.see (l.wire x p h ⊗ₒ a)) (s.see (l.wire (F.plus x a) p h)) :=
  s.see.iso (l.bound.rollout x a p h)

lemma read_load (o : F.hedge.Open)
    (x : F.seeds.Obj) (a d : F.thread) (f : Arr a d)
    (hf : Supported F.hedge.region f) (p) (hx : F.roll.live x p) :
    s.arr (left (l.wire x p hx) f) ≫ₐ (l.shear x d p hx).hom =
      (l.shear x a p hx).hom ≫ₐ l.read (x := F.plus x a) (y := F.plus x d) hx hx (F.stroke (o.load x a d f hf) p) := by
  dsimp only [shear, AF.iso, read]
  rw [← s.passive, ← s.passive, ← s.seq, ← s.seq]
  exact congrArg s.arr (l.bound.stroke_load o x a d f hf p hx l.mask)

end Liner
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
