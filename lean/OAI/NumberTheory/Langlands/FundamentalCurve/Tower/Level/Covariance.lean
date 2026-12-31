module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! Covariance of overlaps and gaps on horizontal wire cuts. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections TimeGroup

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)
  [L.CompactLaws] [L.WireTrialLaws]
  {v v' : Option Nat.Primes} {e : (B.compact v).Eval} {e' : (B.compact v').Eval}
  {z : L.Z} (hz : z • L.compactPt v e = L.compactPt v' e')
  (d : ℝ) {X : B.R.N}

include hz

theorem trialLen_translate {I : Type} {V : B.R.N → Type} (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → B.R.wires.pred Y) (hx : ∀ {Y} (i : V Y), L.D.sub.mem (x i))
    (age : I → ℝ) :
    e.trialLen (B.compact v).canSpec (z.scale * d) B.R.nIncl
        t (fun i => L.D.eval z (x i)) (fun i => z.scale * age i) =
      z.scale * e'.trialLen (B.compact v').canSpec d B.R.nIncl t x age := by
  have h := (L.compactPt v e).wireTrialLen_translate z d t
      (fun i => ⟨x i, hx i⟩) age
  erw [hz, wireTrialLen_compactPt, wireTrialLen_compactPt] at h
  simp_rw [fun i => L.D.eval_of_mem z (hx i)]
  exact h

variable {p q : B.R.wires.pred X}
    (hp : L.D.sub.mem p) (hq : L.D.sub.mem q)

include hp hq

theorem winGap_translate :
    e.winGap (B.compact v).canSpec (B.R.ofN X) (z.scale * d)
      (L.D.eval z p) (L.D.eval z q) =
      e'.winGap (B.compact v').canSpec (B.R.ofN X) d p q := by
  let t : PPTrial L.D.sub.sys.pred Empty X := .cut ⟨p,hp⟩
  let s := t.inf (.cut ⟨q,hq⟩)
  unfold Arith.Place.Eval.winGap
  conv_rhs => rw [← mul_div_mul_left _ _ (scale_pos z).ne']
  congr 1
  unfold Arith.Place.Eval.gap
  rw [mul_sub]
  exact congrArg₂ (· - ·)
    (L.trialLen_translate hz d t (fun i => i.val) (fun i => i.property) Empty.elim)
    (L.trialLen_translate hz d s (fun i => i.val) (fun i => i.property) Empty.elim)

theorem winDist_translate :
    e.winDist (B.compact v).canSpec (B.R.ofN X) (z.scale * d)
      (L.D.eval z p) (L.D.eval z q) =
      e'.winDist (B.compact v').canSpec (B.R.ofN X) d p q :=
  congrArg₂ (· + ·) (L.winGap_translate hz d hp hq) (L.winGap_translate hz d hq hp)

theorem overlap_translate :
    e.overlap (B.compact v).canSpec (z.scale * d) (B.R.ofN X)
      (L.D.eval z p) (L.D.eval z q) =
      z.scale * e'.overlap (B.compact v').canSpec d (B.R.ofN X) p q := by
  let t : PPTrial L.D.sub.sys.pred Empty X := .sup (.cut ⟨p,hp⟩) (.cut ⟨q,hq⟩)
  unfold Arith.Place.Eval.overlap
  rw [mul_sub]
  refine congrArg₂ (· - ·) ?_ (L.trialLen_translate hz d t
    (fun i => i.val) (fun i => i.property) Empty.elim)
  rw [e.len_reduce, e'.len_reduce]
  simp only [Arith.width, zero_sub, neg_neg]
  rw [← mul_assoc, mul_max_of_nonneg _ _ (scale_pos z).le, mul_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
