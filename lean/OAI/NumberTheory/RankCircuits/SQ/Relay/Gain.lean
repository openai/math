/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Margin
public import OAI.NumberTheory.RankCircuits.Weave.Metric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable [Soundness]

variable (u : q.Run)


variable (d : I → q.game.D)

/-- Uncovered portion of a proposed prize plus trace bill. -/
def shortage (i j) (P : z.G.R) :=
  max (q.joint i j * (u.pair d i j + P) - q.α i * u.down i j - q.α j * u.up i j) 0

variable {i j : I}

theorem web_whole (h : q.Whole j) (e) :
    u.horizontal j e = (q.web j (u.answer j e)).ntr - (q.web j (u.target j)).ntr := by
  unfold horizontal Span.swing web Station.weave
  rw [(q.circle j).clamp_of ((Span.nudged_of_box (u.answer_box j e) (u.target_box j) h).map _)]

theorem reply_d₁ (i e) : (u.reply i e).nd₁ (u.target i) ≤ q.r i := by
  rw [Flag.nd₁_eq, div_le_iff₀ (volumeUnit_pos _), (k.weftOK (q.good_f i)).unit_X]
  have b := (u.reply_nudged i e).d₁ (q.circle i).hi
  rw [max_eq_left (q.circle i).res_nonneg] at b
  exact b

theorem whole_difference (h : q.Whole j) (e) :
    |u.horizontal j e - u.vertical j e| ≤
      (z.G.res ((q.s j).b / (q.s j).a) - 1) * q.r j := by
  rw [u.web_whole h,← u.reply_eq h e]
  have w := k.weftOK (q.good_f j)
  exact (w.abs_ntr _ _).trans (mul_le_mul_of_nonneg_left (u.reply_d₁ ..)
    (by xrtrop +cash only))

variable (l : q.Link i j)
include l

private theorem diff (h : q.Whole j) :
    u.pair d i j - u.profile d i j ≼ q.tolerance i j * q.A₀ ^ 2 := by
  rw [pair,profile,add_sub_add_left_eq_sub,← mul_sub]
  have r (a) : q.r a ≼ q.A₀ := by xrtrop only [q.r_ok a,q.r_le a]
  xtrop only [r i,r j,l.distortion,u.whole_difference h (d j)]

private theorem net {P} (sz : P ≼ q.A₀ ^ 2) (w : q.Whole j)
    (s₁ s₂ : z.G.R)
    (h : ∃ e, e ≼ q.tolerance i j * q.A₀ ^ 2 ∧
          u.profile d i j + P ≤ (s₁ + s₂) / (q.pool i j).volumeUnit + e) :
    max (q.μ i * q.ν j * (u.pair d i j + P) - (s₁ + s₂)) 0 ≼
      q.μ i * q.ν j * q.tolerance i j * q.A₀ ^ 2 := by
  obtain ⟨e,es,b⟩ := h
  have pos := (q.pool i j).volumeUnit_pos
  rw [← sub_le_iff_le_add,le_div_iff₀ pos] at b
  have x : q.μ i * q.ν j * (u.pair d i j + P) - (s₁ + s₂) ≤
      (q.pool i j).volumeUnit * (u.pair d i j - u.profile d i j + e) -
      ((q.pool i j).volumeUnit - q.μ i * q.ν j) * (u.pair d i j + P) := by
    linear_combination b
  have r (a) : q.r a ≼ q.A₀ := by xrtrop only [q.r_ok a,q.r_le a]
  have sm : q.tolerance i j ≺ 1 := by xrtrop only [l.tolerance_ok]
  xtrop only [x,sz,es,r i,r j,u.pair_bounds d i j,l.volume,sm,u.diff d l w]

private theorem compound {P s₁ s₂}
    (h : max (q.μ i * q.ν j * (u.pair d i j + P) - (s₁ + s₂)) 0 ≼
          q.μ i * q.ν j * q.tolerance i j * q.A₀ ^ 2)
    (a : (q.α j * s₁).val ≤ₐ[k.g.v] u.down i j)
    (b : (q.α i * s₂).val ≤ₐ[k.g.v] u.up i j) :
    u.shortage d i j P ≼ q.joint i j * q.tolerance i j * q.A₀ ^ 2 := by
  rw [shortage,joint,
    show q.α i * q.α j * q.μ i * q.ν j * (u.pair d i j + P) -
          q.α i * u.down i j - q.α j * u.up i j =
      q.α i * q.α j * (q.μ i * q.ν j * (u.pair d i j + P) - (s₁+s₂)) +
      q.α i * (q.α j * s₁ - u.down i j) + q.α j * (q.α i * s₂ - u.up i j) by ring]
  xrtrop only [q.α_ok i,q.α_ok j,h,a,b,q.μ_ok i,q.ν_ok j,l.tol_live,q.A₀_ok]

/-- Prize at high card with low partner tall. -/
def highPrize (i j) := u.prize d (q.poolH i j) (q.poolL i j)

/-- Prize at low card with high partner tall. -/
def lowPrize (i j) := u.prize d (q.poolL i j) (q.poolH i j)

variable [Tight] (pd : u.Paid)
include pd

theorem high_gain (t : q.Tall i j) :
    u.shortage d i j (u.highPrize d i j) ≼ q.joint i j * q.tolerance i j * q.A₀ ^ 2 :=
  u.compound d l
    (u.net d l (u.prize_bound ..) t.1 _ _
      (u.roundtrip d _ _ pd t l.unit l.tol_live l.marginal_high l.marginal_low))
    (u.signal_down d pd l) (u.signal_up d pd l)

theorem low_gain (w : q.Whole j) (t : q.Tall j i) :
    u.shortage d i j (u.lowPrize d i j) ≼ q.joint i j * q.tolerance i j * q.A₀ ^ 2 := by
  refine u.compound d l (u.net d l (u.prize_bound ..) w _ _ ?_)
    (u.signal_down d pd l) (u.signal_up d pd l)
  rw [u.profile_symm,add_comm (u.signal ..)]
  exact u.roundtrip d _ _ pd t l.unit l.tol_live l.marginal_low l.marginal_high

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
