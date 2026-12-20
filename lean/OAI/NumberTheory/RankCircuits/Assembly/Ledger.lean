module

public import OAI.NumberTheory.RankCircuits.Assembly.Capped
public import OAI.NumberTheory.RankCircuits.Assembly.Register

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


open Window

def Recipe.edge (d : Recipe) {r} (G : Gear r) := if d.rank then G.g else 0

namespace Layout

variable {I E : Type} [Fintype I] [Fintype E] (L : Layout I E)

def blemish := ∑ i, (L.slot i).blemish

def error (θ) := L.ret.error L.d θ * L.cover

omit [Fintype E] in
lemma error_nonneg (θ) : 0 ≤ L.error θ := mul_nonneg (L.ret.error_nn ..) L.cover_nn

variable {g : Scale} {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℝ}
    (G : Gear r) (R : Tracks S θ) (χ : Color) (K : ℝ)

/-- Scores normalized by ε², before multiplying by slot weights. -/
structure Ledger (scores : I × Bool → L.d.Reg → g.R) : Prop where
  /-- Sticky lower price. -/
  net (i) : Capped (- ∑ j, scores i j) (K * (L.slot i).loss L.d)
  /-- Storage Single and recourse. -/
  bank (i) :
    let q := L.slot i
    Capped (g.ofReal q.buy * scores i none)
      (G.charge * L.d.rush none + K * (q.blemish + q.buy * q.loss L.d)
        - L.d.edge G * q.mass)
  /-- Main sweep. -/
  pay (j : L.d.Run) :
    Capped (g.ofReal (L.d.tag j) *
        (∑ i, g.ofReal (L.slot i).buy * scores i (some j)))
      (G.charge * L.d.rush j + L.d.pulse j * (K * L.blemish) +
        L.d.load j ^ 2 * (L.cover + K * L.error θ - L.reward R χ))

namespace Ledger

variable {L G R χ K} {scores : I × Bool → L.d.Reg → g.R}
    (h : L.Ledger G R χ K scores)
include h

private lemma lower (hc : G.charge ≤ K) (hk : 0 ≤ K) :
    Capped (-(∑ j : L.d.Run, ∑ i, g.ofReal (L.slot i).buy * scores i (some j)))
      (256*K * L.cost - L.d.edge G * L.mass) := by
  rw [Finset.sum_comm,← Finset.sum_neg_distrib,cost,mass,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Capped.sum
  intro i _
  have t := (h.net i).scale (L.slot i).buy_pos.le
  rw [Fintype.sum_option] at t
  change Capped (g.ofReal _ * _) _ at t
  have s := (h.bank i).add t
  rw [← mul_add,show ∀ a b : g.R, a + -(a+b) = -b by intros; abel,
      mul_neg, Finset.mul_sum] at s
  apply s.mono
  generalize L.slot i = q
  rw [Recipe.rush]
  have hl := q.loss_pos L.d
  have hb := q.buy_pos
  have hf := L.d.fee_pos
  have z : 16*L.d.fee + q.blemish + 2*(q.buy*q.loss L.d) ≤ 256 * q.cost L.d := by
    linarith [q.blemish_budget L.d,q.loss_budget L.d,mul_pos hb hl]
  linear_combination K*z + 16*L.d.fee*hc

private lemma upper (hr : 0 < r) (hk : 0 ≤ K) :
    Capped (∑ j : L.d.Run, ∑ i, g.ofReal (L.slot i).buy * scores i (some j))
      (G.charge * (L.d.wind * (1+30/L.d.N)) + 16*K*L.cost +
        L.d.wind * (L.cover + K*L.error θ - L.reward R χ)) := by
  let Remainder := L.cover + K*L.error θ - L.reward R χ
  have s (j : L.d.Run) :
      Capped (∑ i, g.ofReal (L.slot i).buy * scores i (some j))
        (G.charge * (L.d.peak j ^ 2 / L.d.tag j) +
          L.d.load j / L.d.tag j * (K * L.blemish/4) +
          L.d.load j ^ 2 / L.d.tag j * Remainder) := by
    have pos : 0 < L.d.tag j := by linarith [(L.d.tag_range j).1]
    have p : g.ofReal (L.d.tag j) ≠ 0 :=
      ne_of_gt ((St.cast_lt ..).mpr pos)
    have k := (h.pay j).div pos.le
    change Capped ((_ * _) / g.ofReal _) _ at k
    rw [mul_div_cancel_left₀ _ p] at k
    apply k.mono
    rw [Recipe.rush,Recipe.pulse]
    unfold Remainder
    exact le_of_eq (by ring)
  refine (Capped.sum _ (fun j _ => s j)).mono ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,
    ←Finset.sum_mul,L.d.wind_eq,L.d.load_sum,one_mul]

  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left L.d.peak_sum (G.charge_nonneg hr)) ?_) le_rfl
  have t : L.blemish ≤ 64 * L.cost := by
    rw [cost,Finset.mul_sum]
    exact Finset.sum_le_sum (fun _ _ => Strip.blemish_budget ..)
  linear_combination (K/4)*t

theorem bound (hr : 0 < r) (hc : G.charge ≤ K) : L.Bound G R χ (1024*K) := by
  have hk := (G.charge_nonneg hr).trans hc
  have n := (h.lower hc hk).add (h.upper hr hk)
  rw [neg_add_cancel] at n
  obtain ⟨wb,_,wd⟩ := L.d.wind_bounds
  have e : L.d.wind * L.debit G ≤ L.d.edge G * L.mass := by
    rw [debit,Recipe.edge]
    split
    · have := G.hg; have := L.mass_nn
      linear_combination (G.g * L.mass)*wd
    · simp
  apply le_of_mul_le_mul_left _ (show 0 < L.d.wind by linarith)
  change _ ≤ _ * (_ + 1024*K * (L.cost + L.error θ))
  have := L.cost_nn; have := L.error_nonneg θ
  have t : 272 * K * L.cost ≤ L.d.wind * (1024*K * L.cost) := by
    have : (272:ℝ) ≤ L.d.wind * 1024 := by linarith
    linear_combination K*L.cost*this
  have u : 0 ≤ 1023 * K * L.d.wind * L.error θ := by
    have : 0 ≤ L.d.wind := by linarith
    positivity
  linear_combination n.nonneg + t + e + u
