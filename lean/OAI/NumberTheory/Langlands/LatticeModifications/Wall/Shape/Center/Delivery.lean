module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.InkFlow

/-!
# Creator input delivered from actual marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  {c : S.Center}

open Slice

namespace Shoot
omit [Good (pt R.k)]

variable {Y : Space R.k} {g : Y ⟶ c.carpet} (s : c.Shoot g)

lemma proper (hy : BProper Y.toPt) : BProper s.X.toPt :=
  proper_toPt s.cover.proper hy

lemma through [ProperCancel (Space R.k)]
    (hy : BProper Y.toPt) (hm : BProper c.nap.toPt) :
    BProper s.toMoss :=
  proper_via (s.proper hy) hm rfl

lemma passed [ProperCancel (Space R.k)]
    (hy : BProper Y.toPt) (hm : BProper c.nap.toPt) (hf : BProper c.carpet.toPt)
    {h : A Y} (ink : A c.carpet)
    (eq : flood g (soak (flatOp _) h) = soak (flatOp _) ink) :
    flood s.toMoss (soak s.orient (A.pull s.toCenter h)) =
      soak (c.a.mossOrient R.p R.k) (A.pull s.map ink) := by
  have hm' := s.silk.equiv.proper
  have center : flood s.toCenter s.orient = flatOp _ :=
    Op.thenEquiv_post hy.rep s.cover ..
  have pass : flood s.map (c.a.mossOrient R.p R.k) = flatOp _ := s.silk.post
  apply flood_injective hf.rep s.silk.equiv
  rw [flood_comp hf.rep (s.through hy hm) hm', s.square,
    ← flood_comp hf.rep s.cover.proper (proper_via hy hf rfl),
    ← soak_flood hy.rep s.cover.proper, center, eq,
    ← soak_flood hf.rep hm', pass]

end Shoot

variable
  [ChainOrientation R.p R.k R.n R.E]
  [MarkActionLaws R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E]

/-- Delivery of the WT creator, on the actual model X (any choice), via
its path and auxiliary powers complementary to the desired coefficient. -/
structure Delivery (c : S.Center) : Prop where
  marker {z : c.Quill} {q : c.Ink} {v : c.Pavilion}
      (j : c.Jamboree z v q) (spec : c.Spec z q) (s : c.Shoot (c.pleat z)) :
    ∃ (pr : BProper s.X.toPt)
      (path : s.X ⟶ marked R.p R.k R.σ c.profile.word),
      path ≫ marked.forget .. = s.tile ≫ c.a.tileChain .. ∧
      ∀ (D : Setting R) (u) {e}, e ≤ c.profile.dim →
        MarkCH.act D.wtRep (j.flare.made e) (MarkCH.std D.wtRep u) =
        MarkCH.of D.wtRep pr path
          ((soak s.orient
            (A.pull s.toCenter (c.curl z (c.profile.dim - e)))).eval (ptClass R.k)) u
  bare [S.NoAux] (k : c.Chronicle) (s : c.Shoot (𝟙 _)) :
    ∃ (pr : BProper s.X.toPt)
      (path : s.X ⟶ marked R.p R.k R.σ c.profile.word),
      path ≫ marked.forget .. = s.tile ≫ c.a.tileChain .. ∧
      ∀ (D : Setting R) (u) (e),
        MarkCH.act D.wtRep (k.flare.made e) (MarkCH.std D.wtRep u) =
        MarkCH.of D.wtRep pr path (s.orient.eval (ptClass R.k)) u

lemma Glossary.delivery [ProperCancel (Space R.k)]
    (gl : c.Glossary) (d : c.Printed) : c.Delivery where
  marker j spec s := by
    obtain ⟨w,hw⟩ := gl.writer spec s.silk
    refine ⟨s.proper (d.marker _), s.toMoss ≫ w.path, ?_, ?_⟩
    · rw [Category.assoc, w.track, Shoot.tile, Category.assoc]
    intro D u e he
    have t := s.through (d.marker _) w.proper
    have h := s.passed (d.marker _) w.proper d.flag _ (w.inkFlow d he)
    rw [← hw] at h
    erw [w.text, ← MarkCH.push _ t w.path _ w.proper]
    congr 2
    exact (congrArg (fun θ => Op.eval θ (ptClass _)) h.symm).trans
      (Op.post_eval _ t w.proper.rep _)
  bare k s := by
    obtain ⟨path,h,pr,out⟩ := gl.plain
    refine ⟨s.proper gl.flag, s.toMoss ≫ path, ?_, ?_⟩
    · rw [Category.assoc,h,Shoot.tile,Category.assoc]
    have eq : flood s.toMoss s.orient = c.a.mossOrient R.p R.k := by
      apply flood_injective gl.flag.rep s.silk.equiv
      rw [flood_comp gl.flag.rep (s.through gl.flag pr) s.silk.equiv.proper,
          s.square, Category.comp_id]
      exact (Op.thenEquiv_post gl.flag.rep s.cover ..).trans s.silk.post.symm
    intro D u e
    rw [out,← eq, ← MarkCH.push _ (s.through gl.flag pr) _ _ pr]
    congr 2
    exact Op.post_eval _ (s.through gl.flag pr) pr.rep _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
