module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Relay

/-!
# Relay proof
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z P : Space k} [ChowBM k] [Biv (Space k)]

private def brick (x : Op X.toPt) (y : Op P.toPt) : Op (X ×ₛ P).toPt :=
  x.thenAs (y.base (prod.isPullback ..).flip) rfl

private lemma brick_post {f : X ⟶ Y} (fP : BProper f) (r : BRep Y.toPt)
    (pR : BRep P.toPt) (x : Op X.toPt) (y : Op P.toPt) :
    brick (x.post f rfl) y = (brick x y).post (prod.map f (𝟙 _)) rfl := by
  unfold brick
  rw [x.post_thenAs _ fP r (pR.base (prod.isPullback ..).flip)
    (prod.map_fst_pb ..).flip rfl (show _ = toPt _ from rfl) (show _ = toPt _ from rfl) rfl, base_base]
  rfl

private lemma brick_then {f : Y ⟶ X} (r : BRep X.toPt) (pR : BRep P.toPt)
    (hf : BRep f) (x : Op X.toPt) (y : Op P.toPt) (α : Op f) :
    brick (x.thenAs α rfl) y = (brick x y).thenAs (α.base (prod.map_fst_pb ..)) rfl := by
  unfold brick
  let s := prod.map_fst_pb f P
  let hg := pR.base (prod.isPullback X P).flip
  have key := α.interchange (y.base (prod.isPullback X P).flip) hf hg s rfl s.w.symm
  rw [base_base] at key
  erw [x.assoc _ _ r hg (hf.base s) (show _ = toPt _ from rfl)
    (show _ = toPt _ from rfl) s.w.symm (show _ = toPt _ from rfl), key]
  exact x.assoc _ _ r hf (pR.base (prod.isPullback Y P).flip) rfl rfl rfl rfl

end OAI.NumberTheory.Langlands.AG.Op

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

lemma relays [MarkProper R.p R.k R.n R.E] [ProperCancel (Space R.k)]
    (c : BProper S.auxiliary.toPt)
    (hp : ∀ d e : ℕ, d < e → hyperplane (QC.free (pt R.k) (Fin (d+1))) ^ e = 0)
    (pair : ∀ u v, BProper (pair.fst R.p R.k u v : _root_.OAI.NumberTheory.Langlands.LatticeModifications.pair R.p R.k
      (n := R.n) (E := R.E) u v ⟶ _)) : Relays S := by
  have field (u) (a) : BProper (fieldOf R u a).toPt := bounded.proper
  have first (u v) (a) : BProper (firstOf R u v a) := (pair ..).base (pb.isPullback ..)
  have after (u v) (a) : BProper (afterOf R u v a) :=
    BProper.of_comp (proper_toPt (first u v a) (field u a)) (field v a).rep
  refine ⟨field,c,first,after, ?_, ?_, ?_, ?_⟩
  · exact fun f => (BProper.of_comp (f := f) (field ..) (field ..).rep).base
      (prod.map_fst_pb ..)
  · intro i e u he
    apply Finset.prod_eq_zero (Finset.mem_univ u)
    rw [Shape.auxHp, ← map_pow, hp _ _ he, map_zero]
  · exact fun f _ _ x => Op.brick_post (f := f)
      (BProper.of_comp (field ..) (field ..).rep) (field ..).rep c.rep x _
  intro u v a α i e x
  have h := Op.brick_then (field u a).rep c.rep (first u v a).rep x
    (Op.capOut (S.trimPower i e) _ S.auxOrient) (α.base (pb.isPullback ..))
  refine (Op.brick_post (after u v a) (field v a).rep c.rep
    (x.thenAs (α.base (pb.isPullback ..)) rfl) _).trans ?_
  rw [h]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
