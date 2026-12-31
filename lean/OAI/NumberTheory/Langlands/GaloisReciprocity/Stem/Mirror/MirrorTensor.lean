module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Mirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem
open ArithmeticIntersections Arith OrderDual
open scoped Ac

variable {E R : Arith} {r : Reversal E R}
  {A B : E.Bundle} {X Y Z : R.Bundle}

namespace Mirror

variable (m : Mirror r A X) (n : Mirror r B Y)

def tensor : Mirror r (A.tensor B) (X.tensor Y) :=
  ⟨(m.iso.tensor n.iso).trans (r.mulBundle A B)⟩

theorem tensor_iso :
    (m.tensor n).iso.hom = m.iso.hom ⊗ₐ n.iso.hom ≫ₐ (r.mulBundle A B).hom := rfl

theorem tensor_gen :
    (m.tensor n).gen.hom = m.gen.hom ⊗ₐ n.gen.hom ≫ₐ (r.mul A.gen B.gen).hom := by
  change (X.tensor Y).map _ ((m.tensor n).iso.hom) = _
  rw [tensor_iso, Bundle.map_seq _ ((r.bundle A).tensor (r.bundle B)),
    Bundle.map_tensor, r.map_mulBundle_hom]
  rfl

/-- Cross the pair on the primal side. -/
def cross : Mirror r (A.tensor B) (Y.tensor X) :=
  (m.tensor n).move (tBraid _ _)

section
variable {m n} {A' B' : E.Bundle} {X' Y' : R.Bundle}
  {m' : Mirror r A' X'} {n' : Mirror r B' Y'}
  {f : Mor A.obj A'.obj} {g : Mor B.obj B'.obj}
  {p : Mor X'.obj X.obj} {q : Mor Y'.obj Y.obj}

theorem Agrees.tensor (h : m.Agrees m' f p) (k : n.Agrees n' g q) :
    (m.tensor n).Agrees (m'.tensor n') (f ⊗ₐ g) (p ⊗ₐ q) := by
  rw [Agrees, tensor_iso, tensor_iso, ← Mor.seq_assoc, tMap_seq_tMap, h, k,
    ← tMap_seq_tMap, Mor.seq_assoc, r.mulBundle_nat, Mor.seq_assoc]

theorem Agrees.cross (h : m.Agrees m' f p) (k : n.Agrees n' g q) :
    (m.cross n).Agrees (m'.cross n') (f ⊗ₐ g) (q ⊗ₐ p) :=
  (h.tensor k).move _ _ (tBraid_nat ..)

end

private theorem pull_tensor {X X' Y Y' : R.G}
    (f : IsoA X X') (g : IsoA Y Y') (x : Sb X') (y : Sb Y') :
    (f.hom ⊗ₐ g.hom).pull (x.tensor y) = (f.hom.pull x).tensor (g.hom.pull y) := by
  rw [← IsoA.tensor_hom, (f.tensor g).pull_eq_push, IsoA.tensor_inv,
    Sb.push_tensor, f.pull_eq_push, g.pull_eq_push]

private theorem braid_tensor {X Y : R.G} (x : Sb X) (y : Sb Y) :
    (tBraid Y X).hom.pull (x.tensor y) = y.tensor x := by
  rw [← Sb.braid_push_tensor, (tBraid ..).hom_monic.pull_push]

theorem tensor_left (b : B.Cut) :
    ((m.tensor n).cut ((tLeft A.gen).sub b)).ofDual =
      (tLeft X.gen).sub (n.cut b).ofDual := by
  rw [forward, tensor_gen, Mor.seq_pull, ← Sb.pair_right,
    r.cut_right, (r.mul ..).hom_monic.pull_push, Sb.pair_right,
    ← Sb.top_tensor, pull_tensor, Mor.pull_top, Sb.top_tensor, forward]

theorem tensor_right (a : A.Cut) :
    ((m.tensor n).cut ((tRight B.gen).sub a)).ofDual =
      (tRight Y.gen).sub (m.cut a).ofDual := by
  rw [forward, tensor_gen, Mor.seq_pull, ← Sb.pair_left,
    r.cut_left, (r.mul ..).hom_monic.pull_push, Sb.pair_left,
    ← Sb.tensor_top, pull_tensor, Mor.pull_top, Sb.tensor_top, forward]

theorem cross_left (b : B.Cut) :
    ((m.cross n).cut ((tLeft A.gen).sub b)).ofDual =
      (tRight X.gen).sub (n.cut b).ofDual := by
  rw [cross, move_cut, Bundle.map_tBraid_hom, tensor_left,
    ← Sb.top_tensor, braid_tensor, Sb.tensor_top]

end Mirror
end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
