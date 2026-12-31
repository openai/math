module

public import OAI.NumberTheory.Langlands.SGBin
import OAI.NumberTheory.Langlands.SGFun.SGSquares

/-! # Applying a functor to a binary identification -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped SG

variable {G H I : SG} {F E D : SGFun G H}
    (p : SGBin F E D) (L : SGFun H I)

private theorem SGFun.align_mulRoot {X Y Z} (f : GA (X ⋄₉ Y) Z) :
    L.Align (L.graft (L.root X) (L.root Y)) (L.root Z) f (L.mul X Y ≫₉ L.map f) :=
  by rw [L.graft_root]; exact L.align_root _ _

private theorem SGFun.Align.eq_of_eq {L : SGFun H I} {X Y} {A B}
    {x : GA A (L X)} {y : GA B (L Y)} {f f' : GA X Y} {g g' : GA A B}
    (h : L.Align x y f g) (h' : L.Align x y f' g') (he : f = f') : g = g' :=
  by subst f'; exact (GA.cancel_right y).mp (Eq.trans h (Eq.symm h'))

def SGBin.post : SGBin (F.seq L) (E.seq L) (D.seq L) where
  app X := L.mul _ _ ≫₉ L.map (p.app X)
  natural g := by
    simp only [SGFun.seq_map]
    rw [ra₉% L.mul_nat, ← L.map_seq, p.natural, L.map_seq, GA.seq_assoc]
  mul X Y := by
    exact (((L.align_mulRoot (F.mul X Y)).tensor (L.align_mulRoot (E.mul X Y))).seq
      (L.align_mulRoot (p.app _))).eq_of_eq
      ((L.align_mix4 ..).seq
        (((L.align_mulRoot (p.app X)).tensor (L.align_mulRoot (p.app Y))).seq
          (L.align_mulRoot (D.mul X Y)))) (p.mul X Y)
  unit := by
    exact (((L.align_root _ F.unit).tensor (L.align_root _ E.unit)).seq
      (L.align_mulRoot (p.app _))).eq_of_eq
      ((L.align_lUnit L.unit).seq (L.align_root _ D.unit)) p.unit

end OAI.NumberTheory.Langlands
