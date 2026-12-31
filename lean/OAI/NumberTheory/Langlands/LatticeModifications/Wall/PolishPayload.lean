module

public import OAI.NumberTheory.Langlands.BasinReturn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PeakPayload
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.WP.Chow
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Cy.Fund
import OAI.NumberTheory.Langlands.AG.Gleam
import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Upper
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-!
# Payloads polished from a flat model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


open AG AG.Space _root_.CategoryTheory

namespace Payload

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

abbrev polished (W : Space k) (d : ℕ) : Payload k where
  space := W.perfection p
  dim := d
  op := polishOp p W.toPt

variable {W : Space k} {d : ℕ}
  [Good (pt k)] [FlatCyclesAPI k] [ChowModelAPI k]

lemma polished_mold (flat : BFlat W.toPt d) :
    (polished p W d).Mold p (perfection.proj p W) := by
  have := flat.rep.source
  have := ChowModelAPI.zariski W
  exact ⟨.proj _ _, flat, ChowModelAPI.proj_equiv p W, polishOp_eq ..⟩

private lemma polished_eval (flat : BFlat W.toPt d) :
    (polished p W d).op.eval (ptClass k) =
      Cy.classMap (W.perfection p) (Cy.fundPerf p W) := by
  have := flat.rep.source
  have := ChowModelAPI.good_perfection (p := p) W
  have hm := polished_mold p flat
  rw [hm.op_eq, Op.thenAs_eval _ _ _ hm.be.proper.rep]


  apply (hm.be.bijective .of_id_fst).injective
  rw [Op.eval, hm.be.push_op, ← Cy.classMap_push hm.be.proper,
    Cy.push_fundPerf, Cy.classMap_fund]
  rfl

omit [ChowModelAPI k] in
lemma polished_dim (flat : BFlat W.toPt d) :
    DimLE (W.perfection p) d := by
  apply (PerfectEquiv.proj p W).dimLE
  have hd : DimLE (pt k) ((0 : ℕ) : ℤ) := by
    rw [DimLE, dimBound_natCast, dim_le_nat (CycleAPI.dim_finite (pt k))]
    exact fun x _ => (iDim_pt x).le
  simpa using flat.add_dim hd

variable [ChartChow k] [ChartedAPI k] [ChartChowAPI k] [ChartNormalization k]

/-- The perfected fibre gives an effective payload, with top coefficients
given by the fundamental cycle transported from the flat model. -/
lemma polished_valid [IsScheme W] (flat : BFlat W.toPt d) (prop : BProper W.toPt) :
    (polished p W d).Valid := by
  have := ZeroCast.charP k p
  have := flat.rep.source
  have := ChowModelAPI.good_perfection (p := p) W
  have hm := polished_mold p flat
  have hd := polished_dim p flat
  have cq : PerfectQP (W.perfection p) := PerfectQP.of_good p
  refine ⟨cq, (hm.be.proper.comp prop).to_pqp cq (PerfectQP.pt p), hd, ?_, ?_⟩
  · rw [hm.op_eq]
    simpa only [add_zero] using hm.flat.degree.thenAs hm.be.op_degree (show _ = toPt _ from rfl)
  · intro x hx
    rw [polished_eval p flat, topCoeff_class cq hd x hx (Cy.fundPerf_graded p flat)]
    exact Cy.fundPerf_nonneg p flat x

end Payload

variable {R : Roster} {S : Shape R}

lemma Shape.landForms_rank (S : Shape R) (i : S.Panel) :
    (S.landForms i).HasRank (S.panelDim i) := by
  have hk : Nat.card (S.Seat i) = S.panelDim i := by
    rw [Nat.card_eq_fintype_card]
    apply Step.card_upperIdx
  rw [← hk]
  apply QC.free_hasRank

lemma Shape.landForms_bundle (S : Shape R) (i : S.Panel) :
    (S.landForms i).IsBundle :=
  (S.landForms_rank i).isBundle

lemma Fan.wp_geo [WP.API] (f : Fan S) : WP.Geometry f.w S.landForms :=
  WP.geometry _ S.landForms_bundle

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [WP.WPFlatAPI R.k]

lemma Fan.wp_flat (f : Fan S) : BFlat f.wp.toPt S.dim := by
  rw [← S.sum_panelDim]
  exact WP.bflat f.w S.landForms_rank

lemma Fan.wp_proper (f : Fan S) : BProper f.wp.toPt :=
  WP.bproper f.w S.landForms_bundle

variable [Good (pt R.k)] [FlatCyclesAPI R.k] [ChowModelAPI R.k]

lemma Fan.payload_mold (f : Fan S) : f.payload.Mold R.p f.γ :=
  Payload.polished_mold R.p f.wp_flat

variable [WP.API] [ChartChow R.k] [ChartedAPI R.k] [ChartChowAPI R.k] [ChartNormalization R.k]

lemma Shape.peakPayloadAPI : S.PeakPayloadAPI where
  valid f := by
    have : IsScheme f.wp := f.wp_geo.scheme
    exact Payload.polished_valid R.p f.wp_flat f.wp_proper

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
