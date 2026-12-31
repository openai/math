module

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Columns
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
import OAI.NumberTheory.Langlands.AG.Op.Sidecar
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-!
# Interpretation law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

open Classical
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
  [Subsingleton R.I] [Good (pt R.k)] [ChowPointAPI R.k]
  [MarkProper R.p R.k R.n R.E]
  [JetOrientationLaws R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [MarkerOrientationLaws R.p R.k R.n R.E]
  [ChowModelAPI R.k] [ProjChowAPI R.k] [FlatAPI R.k]

theorem speaks (pk : Packs R) (L : SlotLevel (S.profile i).word) : Speaks L := by
  have r := returnLeg.strong_orient (S.profile i).word L.l (latSpace.F R.p R.k R.n 1 R.σ) (𝟙 _)
  have c := MarkerOrientationLaws.calibrated L.range
    (bounded.ι_mapsBounded (p := R.p) (k := R.k) (σ := R.σ))
  have t : (roomOrient L).Strong (-(S.dim : ℤ) - jetDim R.n R.E L.l) := by
    rw [show -(S.dim : ℤ) - jetDim R.n R.E L.l =
      (-wordDim (S.profile i).word : ℤ) + (-jetDim R.n R.E L.l) +
      (wordDim (S.profile i).word - (S.dim : ℤ)) by ring]
    exact r.thenAs ((auxStrong S i).base (prod.isPullback _ _).flip)
      (show _ = far L from rfl)
  have q : (spanOrient L).Calibrated (-(jetDim R.n R.E L.l : ℤ)) :=
    c.base prod.fst (Op.sidecar_pb ..)
  have k : BRep (mark L) := Op.poincare_rep t q (pk.proper ..).rep
  have ep (e : Ray S i) (x : S.Scroll i L.a) :
      principal L e x = Op.poincare (roomOrient L) (spanOrient L) (term e x) := by
    apply t.cancel k rfl
    rw [Op.poincare_rule t q (pk.proper ..).rep]
    exact Op.sidecar_rule _ _ x _ _ _ r.rep
      (Op.poincare_rep r c bounded.proper.rep) bounded.proper.rep c.rep (auxStrong S i).rep
      (Op.poincare_rule r c bounded.proper.rep x)
  have interp (x : Bundle S i L.a) :
      interpret L x = Op.poincare (roomOrient L) (spanOrient L) (assemble x) := by
    simp only [interpret, assemble, LinearMap.sum_apply, map_sum,
      LinearMap.comp_apply, ep]
  have pc := Op.gradedIso_poincare t q (pk.proper ..).rep
  have := (pk.proper S i L.a).rep.source
  refine ⟨t,q,fun x => by rw [interp, Op.poincare_rule t q (pk.proper ..).rep], ?_, ?_⟩
  · rw [show _ = _ from funext interp]
    refine pc.bijective.comp ?_
    exact (((pt_duality R.k).bijective _).of_comp_iff' _).mp (pk.bijective S i L.a)
  · intro x j
    rw [interp]
    have h := pc.degree (assemble x) (0 - (S.dim - j))
    ring_nf at h
    rw [h, pk.order]
    constructor
    · intro hx
      have := (pt_duality R.k).reflect_degree (α := assemble x) hx
      ring_nf at this
      exact this
    · intro hx
      have := hx.eval (pt_duality R.k).degree
      convert this using 2
      · ring
      · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
