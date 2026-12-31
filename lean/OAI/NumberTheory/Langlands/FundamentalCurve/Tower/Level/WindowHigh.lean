module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Covariance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ContactEvalGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.High

/-!
# Translates at high time tend to tangent on finite windows
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter _root_.Topology TimeGroup Contact

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
  [L.CompactLaws] [L.WireTrialLaws] [RankQuotients.{0}] [TangentAPI]
  {v : Option Nat.Primes} (e : (B.compact v).Eval) [(B.compact v).canSpec.Good]
  {X : B.R.N} {p q : B.R.wires.pred X}
  (hp : L.D.sub.mem p) (hq : L.D.sub.mem q)
  (fix : ∀ z, L.D.eval z q = q)
  (close : e.tanDist (B.compact v).canSpec (B.R.ofN X) p q = 0)

include hp hq fix close

set_option backward.isDefEq.respectTransparency.types false in
theorem tendsto_specCut_high (a b : ℝ) :
    Tendsto (fun z : stab L.K (L.compactPt v e) =>
        e.specCut (B.compact v).canSpec a b (B.R.ofN X) (L.D.eval z p)) (highTime _)
      (𝓝 (e.specCut (B.compact v).canSpec a b (B.R.ofN X) q)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [e.dist_specCut_eq]
  rcases (show 0 ≤ width a b from le_max_right ..).eq_or_lt with hw|hw
  · simp_rw [← hw, zero_mul]
    exact tendsto_const_nhds
  let D := stab L.K (L.compactPt v e)
  have ht : Tendsto (fun z : D => width a b / scale z.val) (highTime D) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.comp tau_high))
      (.of_forall fun z => div_pos hw (scale_pos _))
  have ht' := (e.tendsto_tanDist (B.compact v).canSpec (B.R.ofN X) p q).comp ht
  rw [close] at ht'
  rw [← mul_zero (width a b)]
  refine (tendsto_const_nhds.mul ht').congr ?_
  intro z
  have h := L.winDist_translate (show z.val • _ = _ from smul_stab _ (L.compactPt v e) z)
    (width a b / scale z.val) hp hq
  rw [fix, mul_div_cancel₀ _ (scale_pos _).ne'] at h
  exact congrArg (width a b * ·) h.symm

theorem tendsto_overlap_high (d : ℝ) (r : B.R.wires.pred X) :
    Tendsto (fun z : stab L.K (L.compactPt v e) =>
        e.overlap (B.compact v).canSpec d (B.R.ofN X) r (L.D.eval z p)) (highTime _)
      (𝓝 (e.overlap (B.compact v).canSpec d (B.R.ofN X) r q)) := by
  simp_rw [e.overlap_eq]
  exact (continuous_gap.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
    ((lipschitz_rk_sup.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (L.tendsto_specCut_high e hp hq fix close (-d) 0))))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
