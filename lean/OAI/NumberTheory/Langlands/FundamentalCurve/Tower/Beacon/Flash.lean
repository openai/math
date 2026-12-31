module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Needle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reach
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.Shard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.Seep
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.SeepOverlap
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.OverlapLaw.ErodeSet
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# At remote primes, erosion covers beacon ink
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon

open ArithmeticIntersections Arith _root_.MeasureTheory _root_.Filter TimeGroup
open scoped Ac

open Tint

variable [HaveContact] [Base.BallotAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    (b : T.Beacon)

omit [HaveContact] [Base.BallotAPI] [B.Valid] [T.Valid] in
private theorem address_proj (q : LieQuotient T.K) :
    ∀ᶠ p in cofinite, ∀ (e : B.P.Eval p) (z : T.Z), z.2 = 1 →
      TimeGroup.map q.proj (b.address (-z.1.toAdd) p e) =
        ((T.motion q).alpha p e)⁻¹ * TimeGroup.map q.proj z⁻¹ := by
  filter_upwards [b.agrees q] with p hp e z hz
  rw [address,map_inv]
  apply Prod.ext
  · change (-(logPrime p - -z.1.toAdd)) = -logPrime p + -z.1.toAdd
    ring
  · change (q.proj (b.motion.h p e))⁻¹ = ((T.motion q).h p e)⁻¹ * q.proj (z.2)⁻¹
    rw [hp,hz,inv_one,map_one,mul_one]

variable {r : ℝ} {t : Tape B.P r} {l : t.Label T.K} {q : LieQuotient T.K}
    {D E f : Profile T.K} {w : ℝ}

/-- For a fixed thickness request satisfying the margin test and
a fixed focus, *all* sufficiently remote primes work, uniformly
in the (negative) time offset. -/
theorem flash (hn : Needle T) (h : Reaches q D E f)
    (hl : (Level.full : T.Level).IsTape l)
    (hf : f.mass ≤ w) (he : E.mass ≤ w)
    (hx : (t.T w).Rational (l.kernel w f)) :
    ∀ᶠ p in cofinite, ∀ z : T.Z, z.2 = 1 →
      (t.T w).Rational (l.kernel w (E.right z)) →
      Seeps (b.ink (-z.1.toAdd) p D (-1))
        ((t.T w).sat (l.kernel w f)) ((t.T w).sat (l.kernel w (E.right z))) := by
  filter_upwards [hn.pull q, b.address_proj q] with p hp ha z hz hy
  refine seeps_of_overlap (a := b.shard (-z.1.toAdd) p D (-1))
    (b.ink_nonpos _ _ _ (by norm_num)) (fun e x y => (Base.BallotAPI.ballot _).sup x y e)
    (HaveLevelContact.ratContact B (B.prime p)) hx hy ?_
  filter_upwards [b.value_shard (-z.1.toAdd) p D (-1)] with e hv
  rw [hv,neg_one_mul,neg_mul,neg_neg, hl.rankedPackets.codim w (f.mass_nonneg.trans hf),
    min_eq_right hf]
  refine (hl.overlapLaw_prime p e).erode_set hf (E := E.right z)
    ((Profile.mass_right ..).le.trans he)
    ((TimePreserving.map q.proj).isProperMap.isCompact_preimage isCompact_singleton)
    (deltaPrime_pos p).le (hp e).ge (D.nonneg _) ?_
  intro hc a y hf' hy'
  rw [Profile.right_apply,mul_assoc]
  refine h a _ _ ?_ hf' hc
  rw [ha e z hz,map_mul,show TimeGroup.map q.proj y = _ from hy']

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
