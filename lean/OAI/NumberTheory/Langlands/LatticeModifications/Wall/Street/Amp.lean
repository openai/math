module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

variable {A : R.Alg} {O : Layer S} {i : R.I} {k : ℕ∞}
    {D : Setting R} {r : Reading D O} {aim : D.Stone → R.JAll}

section
variable (M : Special O)
private lemma fits (a : M.gd.arr A) : a.actor.Fits 0 := by
  rw [show (0 : S.inputs A) = M.input.app a.src from M.equivariant.inputs _]
  exact a.fits

private lemma act (a : M.gd.arr A) {x y : M.space A}
    (hx : M.gd.src.app a = x) (hy : M.gd.tgt.app a = y) :
    O.spAct.act a.actor (M.map.app x) (fits M a) = M.map.app y := by
  subst x y
  exact (M.equivariant.act a.actor _ a.fits).symm

lemma Echo.amp [ChartedAPI R.k]
    (hm : Charted M.space) (ha : Charted M.gd.arr)
    {X : Space R.k} (hx : Charted X) {f : X ⟶ M.space} {g : X ⟶ Door R k}
    (hg : Echo i r aim (f ≫ M.map) g) (lit : Lit r (f ≫ M.map))
    (pos : 0 < (O.level : ℕ∞)) (h : k ≤ O.level)
    (a : M.gd.arr A) (x y : X A)
    (sx : M.gd.src.app a = f.app x) (ty : M.gd.tgt.app a = f.app y) :
    g.app y * post i h a.actor = g.app x := by
  let t := pb.fst M.gd.src f ≫ M.gd.tgt
  have hp := (ha.pb hx hm M.gd.src f).pb hx hm t f
  let s := pb.fst t f ≫ pb.snd _ _
  let w : pb t f A := ⟨(⟨(a,x),sx⟩,y),ty⟩
  exact (hg.pull s).act (hg.pull (pb.snd _ _)) hp (lit.pull s) pos h
    (fun w => w.val.1.val.1.actor) (fun _ => fits M _)
    (fun _ _ => rfl) (fun w => Street.act M _ w.val.1.prop w.prop) w

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
