module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail.Linked.Express
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.EyeGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Decorate
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.AffineEtale
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.FineryPD

/-! The sweep formula for stitching. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch Railway

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w : List (Step n E)}
  (c : Mosaic w)
  (r : MarkRange w a t l)
  (z : Postmark p k n σ a)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
    [AffineEtaleAPI k] [MarkerAPI p k n E] [Pristine p k n E]

include r in
lemma flat_see : BFlat (c.see p k σ a t l) 0 :=
  ((c.finite_see _ _ _ r).affine.bsmooth_etale (c.etale_see _ _ _ r)).flat

variable [PostmarkAPI p k n E] [ChowModelAPI k]
  [MarkProper p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
  [PristinePD p k n E]

lemma atom_base :
    ((bounded.pd t l z.atom).base (c.sight_pb _ _ _ r)) =
      (flatOp (c.look r z)).post (c.select r z) rfl := by
  have b := (pb_map t l z.peg (show z.peg ≫ bounded.ι .. = z.mark from rfl)).flip
  have hm := ((PostmarkAPI.closed_peg z).base b).bproper
  have h := c.sight_pb p k σ r
  have hp := PostmarkAPI.open_peg z
  have ho := hp.bsmooth.flat.base b
  have e : BFlat (pieceProject p k σ ([] : List (Step n E)) a t l) 0 :=
    ((MarkerAPI.piece_branch r.empty).finiteMap.affine.bsmooth_etale
      (Pristine.etale r.empty)).flat
  let j := b.lift (toPt _) (c.select r z ≫ c.sight _ _ _ r) (c.sector_pb ..).w
  have bj : IsPullback j (c.select r z) _ (c.sight _ _ _ r) :=
    .of_right (by rw [show j ≫ pb.snd .. = _ from b.lift_fst ..]; exact c.sector_pb ..)
      (b.lift_snd ..) b
  unfold bounded.pd Postmark.atom
  erw [pd_post r.empty bounded.ι_mapsBounded bounded.proper.rep
        (PostmarkAPI.closed_peg z).bproper rfl,
      PristinePD.prescribed r.empty z,
      Op.post_base _ hm e.rep h bj rfl (bj.paste_vert h),
      flatOp_base (ho.comp e)]
  rfl

variable [TileOrientation p k n E] [TileOrientationLaws p k n E]
  [ProperCancel (Space k)] [PairProper p k n E]
  [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]

lemma sewn (u : A (c.tile p k)) :
    bounded.pd t l (bounded.act (c.decorate p k u) z.atom) =
      (((c.blink p k σ l).thenAs (A.pull (c.iris p k σ l) u)
          (Category.id_comp _)).thenAs (flatOp (c.look r z)) rfl).post _
        (c.glance_pieceProject r z) := by
  let R := c.yacht p k σ r
  have L := (c.yoke p k σ r).symm
  let d := (c.weft p k).thenAs u (Category.id_comp _)
  have hc : Corr.transpose (c.decorate p k u) = L.mail d := c.transpose_decorate ..
  have hr : BProper R.leg := c.tileChain_proper ..
  have e : R.run d = (c.blink ..).thenAs (A.pull (c.iris ..) u) (Category.id_comp _) :=
    Op.thenAs_base _ _ hr.rep (.id _) (c.eye_pb ..) (.id_vert _) _ _
  have ha := hr.base R.cartA
  erw [← Corr.transpose_transpose (c.decorate p k u),hc,
      L.express hr]
  erw [e,c.atom_base r z,
       Op.thenAs_post _ _ ha.rep (c.closed_select r z).bproper
          (c.flat_see r).rep _ _ rfl rfl,
       Op.post_post _ (c.closed_select r z).bproper (ha.base R.cartW)
         (project_rep r bounded.ι_mapsBounded bounded.proper.rep)
         _ _ (c.glance_pieceProject r z)]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
