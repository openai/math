module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Paper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ.SSQSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Sq.SqLength

/-! # Capacity estimates for viewed cuts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

section
variable {D : Arith} [D.Coherent] {A B : D.Bundle} (z : SSQ A B)

private lemma hi_capacity (w : ℝ) :
    A.degree.capacity z.gen.hi w = D.capacity w z.M.obj := by
  rw [← z.rat_hi.capacity_sat]
  exact D.capacity_iso _ z.hiIso

private lemma lo_capacity (w : ℝ) :
    A.degree.capacity z.gen.lo w = D.capacity w z.den.obj := by
  rw [← z.rat_lo.capacity_sat]
  exact D.capacity_iso _ z.loIso

private lemma between_capacity {x : B.Cut} (hx : B.Rational x) (w : ℝ) :
    B.degree.capacity x w -
      (A.degree.capacity (z.gen.pull x) w - A.degree.capacity z.gen.lo w) ∈
        Set.Icc 0 (z.den.dNeg (-w)) := by
  obtain ⟨f,g,h⟩ := z.short_pull hx
  rw [lo_capacity, ← hx.capacity_sat, ← (z.rat_pull.mpr hx).capacity_sat,
    ← z.den.capacity_sub_chi]
  constructor
  · exact sub_nonneg.mpr (sub_le_iff_le_add'.mpr (D.capacity_short w h))
  · change D.capacity w hx.subbundle.obj - (D.capacity w (z.rat_pull.mpr hx).subbundle.obj - _) ≤ _
    linarith [D.chi_add_capacity w h]

end

namespace Cert

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)
variable {w u v : ℝ} {f g : Profile G} {p : Nat.Primes}

/-- Error allowance, useful even with a very large certificate. -/
def err (w) := q.here.den.dNeg (-w)

lemma err_nonneg (w) : 0 ≤ q.err w := q.here.den.dNeg_nonneg _

lemma err_anti : Antitone q.err :=
  fun _ _ h => q.here.den.dNeg_monotone (neg_le_neg h)

lemma rk_sec (hw : 0 ≤ w) (x) :
    rk (q.sec w x) = q.C.degree.capacity (q.pre x) w :=
  (k.sections.rk_sections hw (q.core x)).trans (by change t.mult * _ = _; rw [k.mult,one_mul])

lemma rk_view (hw : 0 ≤ w) (x) :
    rk (q.view w x) =
      q.C.degree.capacity (q.pre x) w - q.C.degree.capacity (q.pre ⊥) w := by
  rw [← q.rk_sec hw, ← q.rk_sec hw,
    ← q.roll_lo hw, ← q.pull_view hw, Sq.rk_pull, add_sub_cancel_right]

lemma view_estimate (hw : 0 ≤ w) {x} (hx : X.Rational x) :
    ((down m).bundle X).degree.capacity ((down m).g.sub x) w - rk (q.view w x) ∈
      Set.Icc 0 (q.err w) := by
  rw [q.rk_view hw, ← q.here_lo, ← q.here_pull]
  exact between_capacity q.here (rat_down k hx) w

lemma pre_top (v) : q.C.degree.capacity (q.pre ⊤) v = R.capacity v q.here.M.obj := by
  rw [← q.here_hi, hi_capacity]

lemma rk_top (hw : 0 ≤ w) :
    rk (q.sec w ⊤) = R.capacity w q.here.M.obj := by
  rw [q.rk_sec hw, q.pre_top]

lemma paper_estimate (hw : 0 ≤ w) :
    ((down m).bundle X).dPlus (-w) - (q.paper w).rank ∈ Set.Icc 0 (q.err w) := by
  have h := q.view_estimate hw X.rational_top
  rwa [q.view_top hw, (down m).g.sub_top, Degree.capacity_top,
    ← Bundle.dPlus_eq_profit, Sb.rk_top] at h

lemma top_negative (w : ℝ) :
    q.here.M.dNeg (-w) ≤ q.err w + ((down m).bundle X).dNeg (-w) :=
  Bundle.dNeg_short _ _ _ q.here.short _

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
