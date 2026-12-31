module

public import OAI.NumberTheory.Langlands.Search.Tile.Price

/-!
 # Next-stage potential

Combine fiber inequalities over the virtual paths to estimate child
balance by menu bids.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

namespace Kits
open Function
variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L]

variable (K : Kits g n k) (w : World g n L) (J : Meter L)
  (c : Paints g n k) (a : Ax g) (R : Orders g n k)
  (b : Bin n) (x : Cell g n)

local notation "A" => address a b x
local notation "p" => K.trunk w c a b x

def childValue (π : Tint g n) (u : Picks g n k) (i : Fin k) (θ : Θ n) : ℝ :=
  J.density (K.trunk w c (a.val+1) b x π (update u a (i,θ)))

def winning (i : Fin k) (b : Bin n) (x : Cell g n) : ℝ :=
  𝔼 π, 𝔼 u, 𝔼 θ, K.childValue w J c a b x π u i θ

lemma child_update (π u i θ) (v : Square g n a) :
    K.childValue w J c a b (update x a v) π u i θ =
      J.density ((K a).branch (.ideal (c.tint π a) (i,θ)) b x w (p π u) v) := by
  rw [childValue, trunk, main_succ, ← trunk,
    trunk_congr w c (a := a) .refl ⟨fun _ => rfl,Agree.update _ _⟩ .refl
      (Agree.update _ _)]
  simp [Paints.ideal,Kit.branch]

variable [NeZero k]

lemma rate_succ :
    K.rate w J c (a.val+1) b x = 𝔼 i, K.winning w J c a i b x := by
  unfold winning
  rw [Finset.expect_comm]
  refine avg_congr fun π => ?_
  rw [Finset.expect_comm, ← avg_update _ a]
  exact avg_congr fun _ => avg_prod _

lemma balance_succ :
    K.balance w J c (a.val+1) = 𝔼 i, fuel (K.winning w J c a i) := by
  unfold balance fuel
  symm
  rw [Finset.expect_comm]
  refine avg_congr fun b => ?_
  rw [Finset.expect_comm]
  simp_rw [rate_succ, ← Finset.mul_expect]

namespace OK
variable [CutOK L] {K w c a R}
variable (hk : K.OK w) (hc : c.OK) (hr : R.Runs (K a)) (i : Fin k)
include hk hc hr

local notation "item" d => Zoom.shape (Kit.zoom (K a)) (Menu.stamp d a)
local notation "cost" => K.price w J c a R b x i.succ

lemma winning_le (s) (d : Menu n) (hd : d.1 = b) (cv : d.Cover a s)
    (hl : ∀ v ∈ s, Center b (update x a v)) :
    ∑ v ∈ s, K.winning w J c a i b (update x a v) ≤
      s.card * cost (item d) + 3 * Fintype.card (Square g n a) / B n := by
  subst b
  simp_rw [winning, ← Finset.expect_sum_comm]
  have step (π u θ) :
      ∑ v ∈ s, K.childValue w J c a d.1 (update x a v) π u i θ ≤
        s.card * K.offer w J c a R d.1 x i.succ (item d) π u ((c.tint π a).star θ) +
          3 * Fintype.card (Square g n a) / B n := by
    simp_rw [child_update]
    exact (hk.kit a).fiber (hk.trunk hc ..)
      (Rig.ideal_ok (hc.tint π a) (i,θ)) J d x s cv (fun v hv => (hl v hv).live)
      (R.list _) (hr _)
  refine le_trans (avg_mono fun π => avg_mono fun u => avg_mono (step π u)) (le_of_eq ?_)
  simp only [Finset.expect_add_distrib, Fintype.expect_const, price, ← Finset.mul_expect]

lemma weighted (p₀ : ℝ) (h : ∀ d, cost (item d) ≤ p₀) :
    (𝔼 v, reward b (update x a v) *
      (K.winning w J c a i b (update x a v) - p₀)) ≤ 3 / B n := by
  rw [← one_mul (3 / (B n : ℝ))]
  refine layer (by positivity) zero_le_one (fun _ => reward_nonneg ..)
    (fun _ => reward_le ..) ?_
  intro t ht
  let s := Finset.univ.filter fun v => t ≤ reward b (update x a v)
  have hs (v) : v ∈ s ↔ t ≤ reward b (update x a v) := by simp [s]
  simp_rw [← hs]
  rw [Fintype.expect_eq_sum_div_card, sum_mask, div_le_iff₀ (by positivity)]
  rcases s.eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty]
    positivity
  obtain ⟨⟨d,hd,cv⟩,hl⟩ := Menu.cover_reward b x ht s hs he
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h₁ := hk.winning_le J b x hc hr i s d hd cv hl
  have h₂ := mul_le_mul_of_nonneg_left (h d) (Nat.cast_nonneg s.card)
  linear_combination h₁ + h₂

variable [Nonempty (Bin n)]

lemma win_bid :
    ∃ v : Bid g n, v.Listed (K a).zoom ∧
      fuel (K.winning w J c a i) ≤ K.score w J c a R i.succ v + 3 / B n := by
  obtain ⟨v,hv,h⟩ := K.best_bid w J c a R i.succ (K a).zoom
  refine ⟨v,hv,?_⟩
  rw [← sub_le_iff_le_add']
  simp_rw [score,fuel,← Finset.expect_sub_distrib,← mul_sub]
  refine avg_le fun b => ?_
  rw [← avg_update _ a]
  refine avg_le fun x => ?_
  refine le_trans (le_of_eq ?_) (hk.weighted J b x hc hr i _ (h b x))
  refine avg_congr fun u => ?_
  have hh : Here a b b (update x a u) x := ⟨fun _ => rfl, Agree.update _ _⟩
  rw [price_congr w J c .refl hh (fun _ _ => rfl), hh.address_eq]

end OK
end Kits
end OAI.NumberTheory.Langlands.Search.Tile
