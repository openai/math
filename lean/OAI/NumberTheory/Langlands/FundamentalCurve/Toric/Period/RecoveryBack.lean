module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Close
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cross
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# Recovered HN cut gives a return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

variable {B : Base} [Compatible B.R] {G : Type} [Finite G] {S : SectorRay B G}
  {q : Nat.Primes} [(B.prime q).canSpec.Good] {w : ℝ} {H : HB B.R w}

theorem Period.back {T c a d e : ℝ} (p : Period (B.prime q) T)
    (law : H.Translation S c) (away : q ≠ S.r) (h : a ≤ e)
    (pos : 0 < rk ((lowered (B.prime q) T (H.twist S c) (H.pkt idSite d)).hn.ge (-a * T))) :
    ∃ U, Back H S q c U (e * T) T d e := by
  let v := B.prime q
  let A := H.twist S c
  let x : A.Cut := H.pkt idSite d
  let L := lowered v T A x
  let u : A.Cut := L.hn.ge (-a * T)
  let g := gap (sp v T A u) (sp v T A x)
  let r := L.degree.profit (-a * T)
  have gn : 0 ≤ g := gap_nonneg ..
  have rn : 0 ≤ r := L.degree.profit_nonneg _
  change 0 < rk u at pos
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h p.pos.le) pos.le
  have net : A.d u = ↑(r + -a*T*rk u + g) := p.lowered_net x _
  refine ⟨u, Bundle.d_ne_bot.mp (net.trans_ne (EReal.coe_ne_bot _)), pos, ?_, ?_⟩
  · change ((-(e * T) * rk u : ℝ) : EReal) ≤ A.d u
    rw [net, EReal.coe_le_coe_iff]
    linarith only [rn,gn,k]

  · have h0 := net.ge.trans (law.neutral.nonpos u)
    rw [EReal.coe_nonpos] at h0
    have c0 : CloseTo (B.prime q) T A u x e := by
      rw [close_gap, p.rk_sp]
      change g ≤ e * (T * rk u)
      linarith only [h0,rn,k]
    have m := (mirror_close (law.mirror away) u x).mp c0
    change CloseTo _ _ _ ((aid _).push _) ((aid _).push _) _ at m
    simpa using m
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
