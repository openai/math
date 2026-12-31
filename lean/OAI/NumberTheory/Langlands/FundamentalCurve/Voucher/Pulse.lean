module

import OAI.NumberTheory.Langlands.Sq.SqLength

public import OAI.NumberTheory.Langlands.Shortage
public import OAI.NumberTheory.Langlands.VoucherChime
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.BoundedCore
import OAI.NumberTheory.Langlands.SSQWin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap

/-! # Period estimate -/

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

namespace Cert

variable {k : Kit l m} {X : m.H.Bundle} (q : Cert k X)
variable {A B : Box L} {u w : ℝ} {f g : Profile G} {p : Nat.Primes}

lemma leading (u v : ℝ) :
    ∃ Y ≤ q.pre ⊤, m.sample.Code q.C Y ∧ SlopeLower q.C Y (-u) ∧
      (u-v) * (rk (q.pre ⊤) - rk Y) ≤ q.here.M.dNeg (-v) := by
  let Y := q.C.degree.topOpt ⊥ (q.pre ⊤) u
  obtain ⟨hy,win⟩ := q.C.degree.topOpt_mem (bot_le (a := q.pre ⊤)) u
  have bound (z) (hz : z ≤ q.pre ⊤) :
      q.C.d z + ↑(u * rk z) ≤ q.C.d Y + ↑(u * rk Y) :=
    (q.C.degree.reward_le_optVal ⟨bot_le,hz⟩ u).trans win.ge
  have low : SlopeLower q.C Y (-u) := by
    intro z hz
    exact Jet.shift0 (bound z (hz.trans hy.2)) (le_of_eq (by ring))
  refine ⟨Y,hy.2,⟨?_,low.rational⟩,low,?_⟩
  · have prob : m.sample.Problem q.C ⊥ (q.pre ⊤) [] :=
      ⟨k.optimizer.core_bot (q.core ⊤).neutral,q.core _,bot_le,
       by rw [Degree.bot]; simp,by simp⟩
    simpa using k.optimizer.core_topOpt prob u
  · have d := EReal.coe_toReal (q.C.d_ne_top Y) (Bundle.d_ne_bot.mpr low.rational)
    have e : q.C.d (q.pre ⊤) = q.here.M.deg := by
      rw [← q.here_hi,q.here.gen_hi]
      exact q.here.M.d_range _ q.here.sat
    have a := bound _ le_rfl
    rw [e,← d,← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff] at a
    have b := q.C.degree.le_capacity v hy.2 d.le
    rw [q.pre_top] at b
    rw [← Bundle.capacity_sub_chi,Arith.chi, ← q.size_pre]
    change R.deg q.here.M.obj + _ ≤ (q.C.d Y).toReal + u * rk Y at a
    linarith

variable (c : Chime L p)

abbrev pulse (w a b) (I) :
    Mor (P.reduce p a b (q.paper w).obj)
      (P.reduce p a b (showpiece l X (c.box I) w).obj) :=
  (P.reduce p a b).map (q.ev w (c.box I).profile)

variable (hp : p ∈ t.uses)
include hp

private lemma lo_size (A : Box L) (w a b) :
    rk ((q.booth A w).win (P.place p) a b).lo =
      width a b * A.mass * (rk (q.pre ⊤) - X.rank) := by
  have := k.tape.places.spec hp
  rw [← SSQ.sp_lo _ (P.spec p), k.tape.places.rk_sp hp]
  have e := (q.booth A w).gen.rk_hi
  rw [q.size_booth, ← q.size_pre, show len R.G (showpiece l X A w).gen =
    _ from rank A w k] at e
  rw [mul_assoc]
  congr 1
  linarith

private lemma pulse_lower {v} (vw : v + c.span < w) (hw : c.span ≤ w) (a b) :
    width a b * c.span *
        (X.rank - q.here.M.dNeg (-v) / (w - v - c.span)) ≤
      signal c.s (q.pulse c w a b) := by
  obtain ⟨Y,hy,code,low,near⟩ := q.leading (w - c.span) v
  have h0 := c.span_pos.le.trans hw
  have s := signal_via c.s (c.pulse t q.C w a b) (q.pulse c w a b)
    ((q.roll w).win (P.place p) a b)
    (fun i => (q.booth (c.box i) w).win (P.place p) a b)
    (fun i _ => (q.booth_ev _ h0).win _ a b)
  have := k.tape.places.spec hp
  rw [← SSQ.sp_hi _ (P.spec p),q.roll_hi h0] at s
  simp only [q.lo_size hp, ← Finset.sum_mul, ← Finset.mul_sum,c.sum_mass] at s
  refine (fun s' => ?_) (le_trans ?_ s (a := width a b * c.span * rk Y))
  · have r : rk (q.pre ⊤) - rk Y ≤ q.here.M.dNeg (-v) / (w - v - c.span) := by
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    have pos : 0 ≤ width a b * c.span := mul_nonneg (le_max_right ..) c.span_pos.le
    linarith only [s', mul_le_mul_of_nonneg_left r pos]
  · rw [← c.audible_part k hp q.C hw Y code low (by linarith)]
    apply gap_mono_left
    exact k.tape.places.sp_mono hp _ _ _
      (k.sections.sections_mono h0 code.core (q.core _) hy)

/-- To interpolate a period at external width equal to its span, we first
reach every smaller height with vanishing deficit. -/
lemma audible {v} (hv : 0 ≤ v) (hu : 0 < u) (h : u < c.span) (a b) :
    width a b * u * (X.rank - q.here.M.dNeg (-v) / (c.span - u)) ≤
      signal c.s (q.pulse c (v + c.span) a b) := by
  have z := q.pulse_lower (c.resize hu) hp (v := v) (w := v + c.span)
    (by rw [c.resize_span]; linarith)
    (by rw [c.resize_span]; linarith) a b
  rw [c.resize_span,add_sub_cancel_left] at z
  refine z.trans (signal_seq_le _ _ _ ?_)
  intro i _
  refine ⟨(P.reduce p a b).map (q.res _ (c.box i).profile ((c.resize hu).box i).profile), ?_⟩
  unfold pulse
  erw [← AF.map_seq,q.ev_res (k.box ..) (k.box ..)
    (Box.profile_mono (c.resize_box hu h.le i)) (add_nonneg hv c.span_pos.le)]

end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
