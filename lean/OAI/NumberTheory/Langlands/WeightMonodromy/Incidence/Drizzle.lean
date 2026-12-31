module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stage
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Open
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Rain on stars

Applying the window estimates to the stars in both directions.
For low stars, it is enough that the low side is Soft.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real

variable {L V : Type} [Fintype V] {P : Route V L} {Reg : Finset L → Prop}

namespace Weather

/-! ### Raw estimates -/

lemma raw_low (h : Weather P Reg)
    (U : Side L) (hr : Reg U.S) (hp : U.I.Pos)
    {x : ℝ} (hu : U.I.hi ≤ x) (hl : x - U.I.lo ≤ 2 * P.R) (g : L) :
    |(∑ v ∈ P.lowStar U x g, P.n v * (P.logP v * exp (-P.logP v))) - U.horiz| ≤
      P.R ^ 20 * exp ((U.I.hi-x)/2) := by
  let J := {p : ℝ | x - p ∈ U.I}
  have lo : Set.Ioo (x-U.I.hi) (x-U.I.lo) ⊆ J := by
    intro p h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hi : J ⊆ Set.Icc (x-U.I.hi) (x-U.I.lo) := by
    intro p h
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

  have hh := (h false hr (sub_nonneg.mpr hu)
    (sub_le_sub_left hp.lt.le x) hl lo hi g).1
  rw [neg_sub, show (x-U.I.lo)-(x-U.I.hi) = U.I.span by rw [Seg.span]; ring] at hh
  exact hh

lemma raw_high (h : Weather P Reg)
    (Q : Side L) (hr : Reg Q.S) (hp : Q.I.Pos)
    {x : ℝ} (hu : x ≤ Q.I.lo) (hl : Q.I.hi - x ≤ 2 * P.R) (g : L) :
    |exp x * (∑ v ∈ P.highStar Q x g, P.n v * P.logP v) - Q.vert| ≤
      P.R ^ 20 * exp ((x+Q.I.hi)/2) := by
  let J := {p : ℝ | x + p ∈ Q.I}
  have lo : Set.Ioo (Q.I.lo-x) (Q.I.hi-x) ⊆ J := by
    intro p h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hi : J ⊆ Set.Icc (Q.I.lo-x) (Q.I.hi-x) := by
    intro p h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hh := mul_le_mul_of_nonneg_left (h true hr (sub_nonneg.mpr hu)
    (sub_le_sub_right hp.lt.le x) hl lo hi g).2 (exp_pos x).le
  have he : exp x * (exp (Q.I.hi-x) - exp (Q.I.lo-x)) = Q.I.cost := by
    rw [mul_sub, ← exp_add, ← exp_add, add_sub_cancel, add_sub_cancel]
    rfl

  have ha (x y : ℝ) : |exp x * y| = exp x * |y| := by rw [abs_mul, abs_of_pos (exp_pos _)]
  rw [← ha, mul_sub, ← mul_assoc (exp x), he,
    mul_left_comm (exp x) (P.R ^ 20), ← exp_add,
    show x + (Q.I.hi-x)/2 = (x+Q.I.hi)/2 by ring] at hh
  exact hh

end Weather

/-! ### Separation, with soft low side -/

variable [Finite L] {s : Scale} {Q U : Side L}

namespace Scale

lemma Low.soft (hq : s.Low Q) (h : s.Valid) : s.Soft Q :=
  ⟨hq.toGood, hq.lo, hq.hi, hq.span, hq.ord h⟩

lemma Soft.sep (hq : s.Soft Q) (h : s.Valid) (hu : s.High U) :
    exp ((U.I.hi-Q.I.lo)/2) ≤ s.R * s.τ * U.horiz := by
  growth unfold [Scale.vol, Seg.span]
    [h.one, h.d_pos, h.H_pos, h.τ_pos,
      hu.horiz_pos, hq.vert_pos, hu.highOrd_mul_horiz s.H, hq.lowOrd_mul_vert s.d,
      hu.fit, hq.ord, hq.vert_lt_exp_hi, hq.span]

lemma Soft.gap (hq : s.Soft Q) (h : s.Valid) (hu : s.High U) :
    Q.I.span ≤ Q.I.lo-U.I.hi := by
  growth [hq.sep h hu, hq.span, hu.horiz, h.τ_pos, h.small, h.large_1000]


lemma Soft.gap_pos (hq : s.Soft Q) (h : s.Valid) (hu : s.High U) :
    U.I.hi < Q.I.lo :=
  sub_pos.mp (hq.pos.span_pos.trans_le (hq.gap h hu))

end Scale

namespace Weather

omit [Fintype V] in
/-- Normalizing and paying for the trim factor. -/
private lemma normalize (hp : P.Good) (hq : P.Soft Q) (hu : P.High U)
    {d z : ℝ} (hd : 0 < d) (hz : |z - d| ≤ (P.R ^ 22 * P.τ) * d) :
    |P.factor Q U / d * z - 1| ≤ P.R ^ 24 * P.τ := by
  set f := P.factor Q U
  have hp' : 0 < f := Route.factor_pos_of_ord hp hq.toGood hq.ord hu
  have hi : f ≤ 1 := Route.factor_upper hp hq.toGood hu.toGood
  have hl := Route.factor_lower hp hq.toGood hq.ord hu
  have hs : 0 ≤ P.R ^ 22 * P.τ := mul_nonneg (pow_nonneg hp.R_pos.le _) hp.τ_pos.le
  calc
    _ ≤ |f / d * z - f| + |f - 1| := abs_sub_le _ _ _
    _ ≤ P.R ^ 22 * P.τ + 3 * (P.R * P.τ) := by
      apply add_le_add
      · have hr : f / d * z - f = f * ((z-d) / d) := by field_simp
        rw [hr, abs_mul, abs_of_pos hp', abs_div, abs_of_pos hd]
        exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr hz) hp'.le).trans
          (mul_le_of_le_one_left hs hi)

      · rw [abs_of_nonpos (sub_nonpos.mpr hi)]
        change _ ≤ f at hl
        linarith only [hl]
    _ ≤ _ := by growth [hp.large_1000, hp.τ_pos]

lemma low (h : Weather P Reg) (hp : P.Good)
    (hq : P.Soft Q) (hu : P.High U) (hr : Reg U.S) :
    P.LowRain Q U (P.R ^ 24 * P.τ) := by
  intro x hx g
  have hw := h.raw_low U hr hu.pos ((hq.gap_pos hp.toValid hu).le.trans hx.1)
    (by linarith only [hx.2, hq.hi, hu.lo]) g
  have he (v : V) : P.lowShare Q U v =
      P.factor Q U / U.horiz * (P.n v * (P.logP v * exp (-P.logP v))) := by
    rw [Route.lowShare]; ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  apply normalize hp hq hu hu.horiz_pos
  apply hw.trans
  growth [hq.sep hp.toValid hu, hx.1, hp.τ_pos, hp.one]

lemma high (h : Weather P Reg) (hp : P.Good)
    (hq : P.Low Q) (hu : P.High U) (hr : Reg Q.S) :
    P.HighRain Q U (P.R ^ 24 * P.τ) := by
  intro x hx g
  have f : P.Fit Q U := ⟨hp.toValid, hq, hu⟩
  have hw := h.raw_high Q hr hq.pos
    (hx.2.le.trans (sub_nonneg.mp f.gap_pos.le))
    (by linarith only [hx.1, hu.lo, hq.hi]) g

  have he (v : V) : P.highShare Q U x v =
      P.factor Q U / Q.vert * (exp x * (P.n v * P.logP v)) := by
    rw [Route.highShare]; ring
  simp_rw [he]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  apply normalize hp (hq.soft hp.toValid) hu hq.vert_pos
  apply hw.trans
  growth [f.cross, hx.2, hq.vert_pos, hu.horiz, hp.τ_pos, hp.large_1000]

lemma regular (h : Weather P Reg) (hp : P.Ranged) : P.Regular Reg where
  toRanged := hp
  low hq hu hr x hx g :=
    (h.low hp.toGood (hq.soft hp.toValid) hu hr x hx g).trans
      (hp.ε_large 24 (by decide))
  high hq hu hr x hx g :=
    (h.high hp.toGood hq hu hr x hx g).trans (hp.ε_large 24 (by decide))

end Weather

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
