module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Berth
public import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.StrongIso

/-! Manifest: coefficient against decorations. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch Railway

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : E ≃ E}
  {a t l : ℕ} {w : List (Step n E)}
  (c : Mosaic w)
  (z : Postmark p k n σ a)

variable [ChowBM k] [Biv (Space k)] [TileOrientation p k n E]

abbrev flagPost : Op (toPt (c.loomPatch z)) :=
  (c.tileOrient p k).base (pb.isPullback _ z.anchor)

variable [ChainOrientation p k n E] [Orientation k]
  (x : Op (bounded p k σ w a).toPt)

def manifest : A (c.loomPatch z) :=
  (c.flagPost z).divide rfl ((c.cargo x).notch (c.berth z) rfl)

variable [TileOrientationLaws p k n E]
lemma unload :
    (c.flagPost z).thenAs (c.manifest z x) rfl =
      (c.cargo x).notch (c.berth z) rfl :=
  ((c.tileOrient_strong ..).base _).then_divide (.id _) _ _

variable [Finite E] [ChainOrientationLaws p k n E]
  [PostmarkAPI p k n E] [FlatBasic k]

lemma manifest_degree {q : ℤ} (h : x.HasDegree (q - wordDim w)) :
    (c.manifest z x).HasDegree q := by
  have hb := FlatBasic.flatOp_degree
    ((PostmarkAPI.open_peg z).bsmooth.flat.base (c.berth_pb z).flip)
  have hy := h.thenAs ((c.weft_degree ..).base (c.pier_pb p k σ a)) rfl
  have hi := ((c.tileOrient_strong ..).base (pb.isPullback _ z.anchor)).divide_degree
    (.id _) rfl (hy.thenAs hb rfl)
  convert hi using 1
  · rfl
  rw [c.wordDim_eq]
  omega

variable [MarkProper p k n E] [ChowModelAPI k]
  (r : MarkRange w a t l)

omit [ChainOrientationLaws p k n E] in
lemma tag_match (u : A (c.tile p k)) (h : A.pull (pb.fst ..) u = c.manifest z x) :
    (c.cargo x).notch (c.berth z) rfl =
    (z.atom.thenAs ((c.dinghy p k σ r).mark (c.sail p k u)) rfl).notch (c.berth z) rfl := by
  let R := c.dinghy p k σ r
  have hs := c.berth_pb z
  have ho := (PostmarkAPI.open_peg z).bsmooth.flat
  have : Mono z.peg := (PostmarkAPI.open_peg z).mono
  have hr := (c.mast_strong (p := p) (k := k)).rep.base R.cartY
  rw [← c.unload,← h]
  erw [Op.move_notch _ _ bounded.proper.rep hr ho hs _ _ rfl rfl,
       Postmark.atom, Op.post_notch_self _ bounded.proper.rep
         (PostmarkAPI.closed_peg z).bproper ho rfl,
       Op.unit_thenAs _ (hr.base hs)]
  unfold Rail.mark sail
  erw [Op.base_base, Op.thenAs_base _ _ (c.mast_strong.rep) (.id _)
        (hs.paste_horiz R.cartY) (.id_vert _) (Category.id_comp _)]


  unfold mast
  erw [Op.base_base]
  have f : c.berth z ≫ c.dock .. = pb.fst .. := c.berth_dock z
  have g : (z.peg ≫ bounded.path ..) ≫ chain.src .. = z.anchor := by
    rw [← chain.tgt_nil]
    rfl
  erw [(c.tileOrient ..).base_congr ((Category.comp_id _).trans f) g
      (t := pb.isPullback _ z.anchor),
       (Op.base_congr u f f (t := .id_vert _))]
  rfl

variable [PairProper p k n E] [ProperCancel (Space k)] (u : A (c.tile p k))

omit [Orientation k] [FlatBasic k] [PostmarkAPI p k n E] [ChowModelAPI k] in
lemma reply :
    bounded.act (Corr.transpose (c.decorate p k u)) x =
      ((c.cargo x).thenAs (A.pull (c.dock ..) u) rfl).post (c.checkin ..) rfl := by
  have r := (MarkRange.start_iff (w := w) (a := a)).mpr le_rfl
  let R := c.yacht p k σ r
  have L := (c.yoke p k σ r).symm
  let d := (c.weft p k).thenAs u (Category.id_comp _)
  have hc : Corr.transpose (c.decorate p k u) = L.mail d := c.transpose_decorate ..
  have hr : BProper R.leg := c.tileChain_proper ..
  erw [hc,L.act_mail hr]
  unfold Rail.mark
  dsimp only [d]
  erw [Op.thenAs_base _ _ hr.rep (.id _) R.cartY (.id_vert _) (Category.id_comp _),
       ← Op.assoc _ _ _ bounded.proper.rep (hr.rep.base R.cartY) (.id _) rfl rfl]
  rfl


omit [ChowModelAPI k] in
lemma notch_reply :
    (bounded.act (Corr.transpose (c.decorate p k u)) x).notch z.peg rfl =
      (c.flagPost z).integral (c.manifest z x * A.pull (pb.fst ..) u) := by
  have ho := (PostmarkAPI.open_peg z).bsmooth.flat
  have hs := c.berth_pb z
  have hp := (c.tileBase_proper p k).base (c.checkin_pb p k σ a)
  erw [c.reply,
       Op.post_notch _ bounded.proper.rep hp ho hs _ _ rfl rfl,
       Op.move_notch _ _ c.harbor_proper.rep (.id _) (ho.base hs.flip)
         (.id_vert _) _ _ rfl rfl,
       ← c.unload,
       Op.assoc _ _ _ ((c.tileOrient_strong ..).base (pb.isPullback _ z.anchor)).rep
         (.id _) (.id _) _ _ rfl rfl]
  conv_rhs => rw [mul_comm,A.mul_def]
  erw [← A.pull_apply,← A.pull_comp,c.berth_dock]
  rfl

variable [Good (pt k)] [ChowPointAPI k] [CycleAPI k]

omit [ChowModelAPI k] [ProperCancel (Space k)] in
lemma integral_reply :
    (c.flagPost z).integral (c.manifest z x * A.pull (pb.fst ..) u) =
      z.weight (bounded.act (Corr.transpose (c.decorate p k u)) x) • 1 := by
  rw [← c.notch_reply]
  apply (pt_duality k).ext
  change _ = Op.onClass (ptClass k) (𝟙 (pt k)) (_ • Op.unit _)
  have e : Op.onClass (ptClass k) (𝟙 _) (Op.unit _) = _ := Op.unit_eval _
  erw [map_smul,e]
  exact (ptDeg_spec (k := k) _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
