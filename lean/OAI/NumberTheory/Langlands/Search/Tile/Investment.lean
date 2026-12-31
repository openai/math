module

public import OAI.NumberTheory.Langlands.Search.Tile.Price

/-!
# Paying for bids

Sum block gains inside the parent. Averaging over tints, a fresh
dock label has the same law as the star at this point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n k : ℕ}

namespace Paints
variable (c : Paints g n k) (a : Ax g) (d : Dock g n k)

def swap : Tint g n := Function.update 1 a fun θ =>
  Equiv.swap ((c a).copy θ none) ((c a).copy θ d)

variable (π : Tint g n)

lemma swap_agree : Agree a.val (π * swap c a d) π := by
  intro i hi
  have he : i ≠ a := ne_of_lt (Fin.lt_def.mpr hi)
  simp [swap,Function.update_of_ne he]

lemma star_swap (θ) :
    (c.tint (π * swap c a d) a).star θ = (c.tint π a).mark d θ := by
  simp [swap,tint,Paint.star,Paint.mark,Paint.label]

lemma OK.mark_swap {c : Paints g n k} (hc : c.OK) {d'} (hne : d' ≠ d) :
    (c.tint (π * swap c a d) a).mark d' = (c.tint π a).mark d' := by
  funext θ
  have h₁ : (c a).copy θ d' ≠ (c a).copy θ none :=
    (hc a θ).ne (by simp)
  have h₂ : (c a).copy θ d' ≠ (c a).copy θ d :=
    (hc a θ).ne (by simpa)
  simp [swap,Paints.tint,Paint.mark,Paint.label,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

end Paints

namespace Kits
variable {L : Type} [CompleteLattice L] [Ranked L]

variable (K : Kits g n k) (w : World g n L) (J : Meter L)
  (c : Paints g n k) (a : Ax g) (R : Orders g n k)
  (b : Bin n) (x : Cell g n)

local notation "A" => address a b x
local notation "p" => K.trunk w c a b x

def holding (j : ℕ) (π : Tint g n) (u : Picks g n k) :=
  (p π u).value J ((R.list A).front (p π u) w (c.tint π a) j)

variable {c}

lemma price_marker (hc : c.OK) (d : Dock g n k) (s) :
    K.price w J c a R b x d.1 s =
      𝔼 π, 𝔼 u, 𝔼 θ, K.offer w J c a R b x d.1 s π u ((c.tint π a).mark d θ) := by
  rw [price, ← avg_comp (Equiv.mulRight (c.swap a d))]
  refine avg_congr fun π => avg_congr fun u => avg_congr fun θ => ?_
  simp only [Equiv.coe_mulRight, Paints.star_swap, offer]
  rw [trunk_congr w c .refl .refl (c.swap_agree a d π) .refl]
  rw [Roster.front_congr _ _ _ (fun _ _ => rfl)
    (fun d' he => hc.mark_swap a d π (by rintro rfl; exact lt_irrefl _ he))]

lemma marker_sum (hc : c.OK) (d : Dock g n k) (s) :
    (𝔼 π, 𝔼 u, ∑ θ, K.offer w J c a R b x d.1 s π u ((c.tint π a).mark d θ)) =
      strata n * K.price w J c a R b x d.1 s := by
  rw [K.price_marker w J a R b x hc d s, ← strata_card]
  rw [Finset.mul_expect]
  refine avg_congr fun _ => ?_
  rw [Finset.mul_expect]
  refine avg_congr fun _ => ?_
  rw [Fintype.card_mul_expect]

namespace OK
variable {K w a R} [CutOK L]
variable (hk : K.OK w) (hc : c.OK)
include hk hc

local notation "H" => K.holding w J c a R b x

lemma change_le (m n) (π u) :
    H n π u - H m π u ≤ J.density (p π u) := by
  rw [← Tube.value_diff]
  exact sub_le_sub
    ((p π u).value_mono J (Roster.le_top _ (hk.trunk hc ..) n))
    ((p π u).value_mono J (Roster.bot_le ..))

variable (hf : (K a).Flush) (hr : R.Runs (K a))
include hf hr

lemma block_gain (i : Fin (k+1)) :
    lo k * K.price w J c a R b x i (R i A) ≤
      𝔼 π, 𝔼 u, (H (i.val+1) π u - H i π u) := by
  refine le_trans (mul_le_mul_of_nonneg_right (hf A i).1 (K.price_nonneg ..)) ?_
  have step (π u) :
      ∑ o, ((R.list A).seat a (i,o)).area *
        ∑ θ, K.offer w J c a R b x i (R i A) π u ((c.tint π a).mark (i,o) θ) ≤
        H (i.val+1) π u - H i π u :=
    (hr A).invest (hk.trunk hc ..) (hk.kit a).zoom
      ((hk.kit a).panel A) (hc.tint π a) J i
  refine le_trans (le_of_eq ?_) (avg_mono fun π => avg_mono (step π))
  simp_rw [Panel.spend, hr A _, Finset.expect_sum_comm, ← Finset.mul_expect,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [K.marker_sum w J a R b x hc (i,o)]
  ring

lemma gain :
    ∑ i, lo k * K.price w J c a R b x i.val (R i A) ≤ K.rate w J c a b x := by
  refine le_trans (Finset.sum_le_sum fun i _ => hk.block_gain J b x hc hf hr i) ?_
  simp_rw [← Finset.expect_sum_comm]
  refine avg_mono fun π => avg_mono fun u => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => H (i+1) π u - H i π u),
    Finset.sum_range_sub (fun i => H i π u)]
  exact hk.change_le J b x hc ..

lemma paid :
    lo k * (∑ i, K.score w J c a R i.val (R i)) ≤ K.balance w J c a := by
  simp_rw [score, fuel, ← Finset.expect_sum_comm, ← Finset.mul_sum]
  rw [Finset.mul_expect]
  refine avg_mono fun b => ?_
  rw [Finset.mul_expect]
  refine avg_mono fun x => ?_
  rw [mul_left_comm (lo k), Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hk.gain J b x hc hf hr) (reward_nonneg ..)

variable [NeZero k] [Nonempty (Bin n)]

lemma paid_avg :
    (𝔼 i : Fin k, K.score w J c a R i.succ (R i.succ)) ≤
      K.balance w J c a + 3/k := by
  have : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h := hk.paid J hc hf hr
  rw [lo, one_div, inv_mul_le_iff₀ (by positivity), Fin.sum_univ_succ] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  linear_combination h + K.score_nonneg w J c a R (0 : Fin (k+1)) (R 0) +
    3 * K.balance_le w J c a

end OK
end Kits
end OAI.NumberTheory.Langlands.Search.Tile
