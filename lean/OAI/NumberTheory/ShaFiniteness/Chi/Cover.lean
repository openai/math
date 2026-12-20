module

public import OAI.NumberTheory.ShaFiniteness.Chi.Walk
public import OAI.NumberTheory.ShaFiniteness.Chi.Rebate
public import OAI.NumberTheory.ShaFiniteness.Activation.Negative

/-!
# Fixed shield and leakage bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Plate
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp} (P : Plate D W s)

lemma paid_pair {A B} (h : IsCompl A B) (ha : P.Cal A) (hb : P.Cal B) (u) {x : ℝ} (hx : 0 ≤ x) :
    let L := P.base u
    let R := P.shift u x L
    len ((P.red u A).cut L R) + len ((P.red u B).cut L R) = len (⊤ : (L.window R).Cut) := by
  have e := len_val A B
  rw [h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add] at e
  have k {C} (hc : P.Cal C) := P.idx_shift u hc.stable x (P.base u)
  have r : ∀ C (hc : P.Cal C), len ((P.red u C).cut (P.base u) (P.shift u x (P.base u))) =
      s.rate * len C * x := by
    intro C hc
    simpa only [hc.eq, Tower.Sub.idx_of_le _ (P.shift_pos u hx), W.unit, div_one] using k hc
  dsimp only
  rw [r A ha, r B hb, ← add_mul, ← mul_add, ← e, ← r ⊤ P.calibrated, P.red_top]
  simp

end Plate

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

/-- Depth on the old bar, large enough to see every weight. -/
def dive : ℝ := max 0 (- (actSlot c.q).lo d.arena.p (- (3*c.cash)))

lemma dive_nn : 0 ≤ c.dive := le_max_left ..


variable (w : FinEmb d.K d.arena.p)

def wind (a) := warpIso ((c.day w).see (d.script.gates (c.ripple w a)))

lemma wind_safe (a σ) : c.ripple w a σ ∈ (c.day w).safe :=
  fun z => c.l.mark_shift _ z

lemma wind_iris (a x) :
    (c.day w).iris (c.P.route (c.ripple w a) x) =
      push (c.wind w a) ((c.day w).iris x) :=
  (c.day w).iris_route (c.wind_safe w a) x

abbrev cover (x : ℝ) := (c.day w).film (c.R w x)

lemma cover_fixed (a x) : c.wind w a (c.cover w x) = c.cover w x := by
  have h := (c.day w).sees_gates (c.wind_safe w a)
  have k := (c.day w).valid_gates (c.wind_safe w a)
  rw [wind, warpIso, dite_eq_left h, Stage.Obj.Hom.rIso_apply]
  refine Stage.Obj.Hom.Stable.map_eq ?_ h.1
  refine (c.day w).map_film_le k ?_
  have sends := c.full.sends_base_unram k.rat d.arena.unram k.integral
  intro y hy
  rw [R, c.P.mem_shift, ← Tower.Hom.mul_apply,
    ← (c.P.hot_commute_power _ k.rat _).eq, Tower.Hom.mul_apply]
  exact sends hy

namespace Duo
variable {c} {w} {m : c.Duo} {t x : ℝ}


lemma Sampler.gap_le (h : m.Sampler w t x) :
    gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t := by
  have bot : (c.L w).down c.dive ≤ c.R w x := by
    refine ((c.L w).down_anti ?_).trans (c.P.shift_hi _ x)
    exact (neg_le_neg ((actSlot _).lo_mono _ (neg_le_neg h.bound))).trans (le_max_right _ _)
  rw [← m.col_dest]
  exact Chi.leak_long h.weighted (m.shrink w) bot _ (B := m.B w t)
    (c.P.paid_pair ((m.destination w).compl t) (m.calA w t) (m.calB w t) _ h.nonneg)

lemma Sampler.miss (h : m.Sampler w t x) {y}
    (k : m.Sampler w (t + 10/u.L) y) :
    (c.day w).trace (cut (m.fst w) (t + 10/u.L)) ⊓ c.cover w x = ⊥ := by
  suffices c.R w x ≤ (c.R w y).down u.P from k.weighted.shield u.P this
  have z : 8 * scale c.q * u.P ≤ x-y := by
    have e : 10/u.L * Chi.mult u c.q = 10 * scale c.q * u.P := by
      have := u.L_pos.ne'
      unfold Chi.mult; field_simp
    linarith only [h.lo,k.hi,e,show scale c.q ≤ 2 * scale c.q * u.P by money]
  unfold R
  rw [← c.P.shift_down, show x = y+(x-y) by ring, c.P.shift_add]
  exact c.P.shift_mono _ _ ((c.P.shift_lo ..).trans ((c.L w).down_anti (lo_large c.q z)))

end Duo


lemma rate_flag : rate c.Flag = scale c.q * 0.1 := by
  rw [c.embed.toGrade.rate_eq (X := c.S.State) (Y := c.Flag), c.S.rate_state, mul_one,
    actSlot_width]

lemma bar_rate_le : rate (F (c.day w).bar.Cut) ≤ scale c.q * u.P := by
  rw [(c.day w).grade.rate_eq (X := c.Flag), c.rate_flag,
    show (c.day w).depth = u.P from rfl]
  money

namespace Duo
variable {c} (m : c.Duo)

lemma shield (t : ℝ) (ht : t ∈ band u) :
    ∃ x, gap ((c.day w).trace (cut (m.snd w) (-t))) (c.cover w x) ≤ m.col c.dive_nn w t ∧
      len ((c.day w).trace (cut (m.fst w) t) ⊓ c.cover w x)
        ≤ scale c.q * u.P / u.L ^ (0.9:ℝ) := by
  obtain ⟨x,h⟩ := m.sample w (t := t) ⟨by money only [ht.1], by money only [ht.2]⟩
  obtain ⟨y,k⟩ := m.sample w (t := t + 10/u.L) ⟨by money only [ht.1], by money only [ht.2]⟩
  refine ⟨x,h.gap_le,?_⟩
  have le : t ≤ t + 10/u.L := le_add_of_nonneg_right (by money)

  let a (r) := (c.day w).trace (cut (m.fst w) r)
  have e := gap_inf_right_le (a t) (a (t+10/u.L)) (c.cover w x)
  have e' := (sub_le_gap _ _).trans e
  rw [h.miss k, len_bot, sub_zero, gap, inf_eq_right.mpr
    ((c.day w).trace_mono (antitone_cut (m.fst w) le))] at e'
  refine e'.trans ?_
  dsimp only [a]
  rw [(c.day w).len_trace, (c.day w).len_trace, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left ((m.destination w).forward.bounds le)
    (c.day w).depth_nn).trans ?_
  rw [c.rate_flag, show (c.day w).depth = u.P from rfl, add_sub_cancel_left]
  money

lemma leakage (a) :
    Leakage u (scale c.q * u.P) ((c.day w).iris (m.fst w)) ((c.day w).iris (m.snd w))
      (c.wind w a) (m.col c.dive_nn w) where
  nonneg := by money
  auto := (c.wind w a).embed
  tail_f := ((m.destination w).forward.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by money))
  tail_n := ((m.destination w).back.through (c.day w).grade).tail.trans
    (div_le_div_of_nonneg_right (c.bar_rate_le w) (by money))
  center := (m.destination w).center (c.day w).grade
  integrable := m.col_int ..
  shield t ht := by
    rw [(c.day w).cut_iris, (c.day w).cut_iris]
    obtain ⟨x,k⟩ := m.shield w t ht
    exact ⟨Chi.len_sum_through (Y := F (c.day w).bar.Cut) (c.day w).grade
      ((m.destination w).compl t), _, c.cover_fixed w a x, k⟩

end Duo
end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
