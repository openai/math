module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Pattern
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Match
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Arc/diagonal rank identity for patterns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open _root_.MeasureTheory TimeGroup Filter

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  {w : NNReal} {p : Profile T.K}

theorem relate (hp : p.mass ≤ w)
    (W : r.arc.Walk (kappa T.K) w 0 p (fun z => r.diag z (p z)))
    {s : Motif T X} (hs : s.extent ≤ p) :
    W.rel ((duo T).map (tBraid ..).inv (r.pattern w s))
      (fun z => r.sight z (p z) s) := by
  induction s with
  | red q x =>
    rw [Stencil.extent] at hs
    have h := W.cut x
    rw [(r.ready hp).gCut_zero] at h
    have g := W.sup (W.mark X q.nonneg_apply (earlier_of hs)) h
    rw [sup_comm, (r.ready hp).restrict (earlier_of hs) (earlier_of le_rfl)] at g
    rw [pattern_red, image, (duo T).map_inv_hom]
    simpa using g
  | join _ _ i j =>
    rw [pattern_join, (duo T).map_sup]
    exact W.sup (i (le_sup_left.trans hs)) (j (le_sup_right.trans hs))
  | meet _ _ i j =>
    rw [pattern_meet, (duo T).map_inv_inf]
    exact W.inf (i (le_sup_left.trans hs)) (j (le_sup_right.trans hs))

variable [A.Unit]

theorem rank_pattern_sight (hp : p.mass ≤ w)
    {s : Motif T X} (hs : s.extent ≤ p) :
    Integrable (fun z => rk (r.sight z (p z) s)) (kappa T.K) ∧
    rk (r.pattern w s) = (∫ z, rk (r.sight z (p z) s) ∂(kappa T.K)) +
      (w - p.mass) * (duo T).mass X := by
  obtain ⟨W⟩ := (r.laws.shows hp).walk_zero
  have k := r.relate hp W hs
  refine ⟨W.integrable k, ?_⟩
  have e := W.rank k
  have hmap := (duo T).rk_map_hom (tBraid X (A.tapeWire w)).symm (r.pattern w s)
  rw [IsoA.symm_hom] at hmap
  rw [← hmap, e, (r.ready hp).rk_den, r.laws.mult, A.mult, one_mul, one_mul]
  rfl

theorem dl_of_match [r.Match] : r.DL where
  integrable hs := (r.rank_pattern_sight (Real.le_coe_toNNReal _) hs).1
  rank {X} {p} {s} hs := by
    obtain ⟨w,k,e⟩ := ((eventually_ge_atTop p.mass.toNNReal).and
        (Match.eventual_rank (r := r) s)).exists
    rw [(r.rank_pattern_sight (Real.toNNReal_le_iff_le_coe.mp k) hs).2] at e
    linear_combination e

theorem match_of_boxes (boxes : ∀ {X} (s : Motif T X), ∃ p : Profile T.K,
    s.extent ≤ p ∧
    (r.pan s).colen = p.mass * (duo T).mass X -
      ∫ z, rk (r.sight z (p z) s) ∂(kappa T.K)) : r.Match where
  eventual_rank s := by
    obtain ⟨p, hs, hp⟩ := boxes s
    filter_upwards [eventually_ge_atTop p.mass.toNNReal] with w h
    rw [(r.rank_pattern_sight (Real.toNNReal_le_iff_le_coe.mp h) hs).2, hp]
    ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
