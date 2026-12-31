module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Reader
import OAI.NumberTheory.Langlands.LatticeModifications.Lobe.Zip

/-!
# Reading the creator

Suppose q represents the special-fiber marker class. We can read off
coefficients on the ordinary flag carpet. These assemble to the literal
marker cycle there after adjoining the auxiliary factors (`graph`). The
input states used for the center by `Makes` are exactly those coefficients
lifted to moss and pushed along the marked path, with the given weight
(`text`).

Concretely: c.carpet the ordinary flags; c.loft also includes auxiliary
factors; `(c.trim z).ι` the special-fiber marker. moss = fiber over the
standard lattice in the bare tile, with Silk exhibiting orientation-preserving
cycle equivalence to carpet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]

variable (c : S.Center)

abbrev nap := c.a.moss R.p R.k

def quilt (ink : (c.profile.Aux → ℕ) → A c.carpet) : A c.loft :=
  ∑ e ∈ Finset.Iic c.profile.dim,
    (A.pull (c.profile.castVelvet c.a R.k)) (ink e) *
      ∏ i, c.panels ⟨c.i, .inr i⟩ ^ e i

structure Writer (z : c.Quill) (q : c.Ink) where
  carpetMap : c.nap ⟶ c.carpet
  silk : c.a.Silk R.p R.k carpetMap
  path : c.nap ⟶ marked R.p R.k R.σ c.profile.word
  track : path ≫ marked.forget .. =
    c.a.mossTile R.p R.k ≫ c.a.tileChain R.p R.k
  proper : BProper c.nap.toPt
  ink : (c.profile.Aux → ℕ) → A c.carpet
  graph :
    (flatOp (toPt c.loft)).thenAs (c.quilt ink) (Category.id_comp _) =
    (flatOp (toPt (c.trim z).C)).post (c.trim z).ι rfl
  text {s} (g : c.Jamboree z s q) (D : Setting R) (u) (e) :
    MarkCH.act D.wtRep (g.flare.made e) (MarkCH.std D.wtRep u) =
      MarkCH.of D.wtRep proper path (((c.a.mossOrient R.p R.k).thenAs
        (A.pull carpetMap (ink e)) (Category.id_comp _)).eval (ptClass R.k)) u

variable [ChernAPI R.k]

omit [Good (pt R.k)] [TileOrientation R.p R.k R.n R.E] [MarkActionLaws R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] in
lemma quilt_blended (q : c.Ink) :
    c.quilt (fun e => aeval c.leg (q e)) = aeval c.panels (c.blended q) := by
  rw [quilt, blended, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [tensor_eval, comp_aeval_apply, ← c.pull_leg]
  rfl

variable [TileOrientationLaws R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E]
  [PairProper R.p R.k R.n R.E] [ProperCancel (Space R.k)]
  {c} {z : c.Quill} {q : c.Ink}

lemma Spec.writer (spec : c.Spec z q)
    {t} (silk : c.a.Silk R.p R.k t) :
    ∃ w : c.Writer z q, w.carpetMap = t := by
  have h := c.a.lobe_proper R.p R.k
  have pb := c.a.moss_pb R.p R.k
  obtain ⟨path,track,text⟩ :=
    (c.a.lobe R.p R.k).zip (marked.std R.p R.k R.n R.σ) h pb (.id _)
  have pr := proper_toPt (h.base.base pb) (.id _)
  refine ⟨⟨t, silk, path, track, pr, fun e => aeval c.leg (q e), ?_, ?_⟩,rfl⟩
  · rw [quilt_blended, spec.graph]
  intro s g D u e
  let dye := c.a.dye R.p R.k (𝟙 _) (q e)
  let op := (c.a.tileOrient R.p R.k).thenAs dye (Category.id_comp _)
  refine (text D.wtRep op (ptClass _) u).trans ?_
  have wet : A.pull t (aeval c.leg (q e)) = A.pull (c.a.mossTile R.p R.k) dye := by
    unfold dye
    rw [comp_aeval_apply, Mosaic.pull_dye, Category.comp_id,
        show (fun i => A.pull t (c.leg i)) = _ from funext silk.tint]
    rfl
  have wetbase : op.base pb =
      (c.a.mossOrient R.p R.k).thenAs (A.pull t (aeval c.leg (q e))) (Category.id_comp _) := by
    rw [wet]
    exact Op.thenAs_base _ _ h.base.rep (.id _) pb (.id_vert _) (Category.id_comp _) pb
  rw [← wetbase, Op.base_eval]
  rfl

def Unmarked (c : S.Center) : Prop :=
  ∃ path : c.nap ⟶ marked R.p R.k R.σ c.profile.word,
    path ≫ marked.forget .. = c.a.mossTile R.p R.k ≫ c.a.tileChain R.p R.k ∧
    ∃ pr : BProper c.nap.toPt,
    ∀ [S.NoAux] (k : c.Chronicle) (D : Setting R) (u) (e),
      MarkCH.act D.wtRep (k.flare.made e) (MarkCH.std D.wtRep u) =
        MarkCH.of D.wtRep pr path ((c.a.mossOrient R.p R.k).eval (ptClass R.k)) u

omit [ChernAPI R.k] in
lemma unmarked (c : S.Center) : c.Unmarked := by
  have h := c.a.lobe_proper R.p R.k
  have pb := c.a.moss_pb R.p R.k
  obtain ⟨path,track,text⟩ :=
    (c.a.lobe R.p R.k).zip (marked.std R.p R.k R.n R.σ) h pb (.id _)
  refine ⟨path,track, proper_toPt (h.base.base pb) (.id _), ?_⟩
  intro _ k D u e
  have mk : k.flare.made e = c.a.create R.p R.k := c.a.imprint_one R.p R.k
  rw [mk, Mosaic.mossOrient, Op.base_eval]
  exact text ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
