module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Exchange
public import OAI.NumberTheory.RankCircuits.Sharp.LP.Reach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Finset
namespace Integral

/-- Partitions. Gaps `z*s` occurring in exchange will move by a natural
number of cells. Two ranges: the low range includes extra end cells. -/
structure Grid (z : ℝ) where
  hz : 0 < z
  small : z ≤ 1/2
  N : ℕ
  q : ℕ
  qpos : 0 < q
  ratio : z*q = 2^N

variable {z : ℝ}
namespace Grid
def scale (g : Grid z) (i : ℕ) := z^2 / 2^g.N * 2^i
def point (g : Grid z) (j : ℕ) := z * g.scale 0 * j
def total (g : Grid z) : ℕ := g.q + 2^g.N

lemma total_eq (g : Grid z) : (g.total : ℝ) = (1+z)*g.q := by
  unfold total
  push_cast
  linear_combination -g.ratio

lemma last (g : Grid z) : g.scale g.N = z^2 := div_mul_cancel₀ _ (by positivity)
lemma scale_pos (g : Grid z) (i : ℕ) : 0 < g.scale i := by
  have := g.hz
  unfold scale
  positivity
lemma lt (g : Grid z) : z < 1 := by linarith [g.small]
lemma scale_le (g : Grid z) {i : ℕ} (hi : i ≤ g.N) : g.scale i ≤ 1 := by
  calc
    _ ≤ g.scale g.N := by unfold scale; gcongr; norm_num
    _ = z^2 := g.last
    _ ≤ 1 := pow_le_one₀ g.hz.le g.lt.le

lemma mem (g : Grid z) {j : ℕ} (hj : j < g.total) : g.point j ∈ Set.Icc 0 1 := by
  have := g.hz
  have := g.scale_pos 0
  unfold point
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ z * g.scale 0 * g.total := by gcongr
    _ = (1+z)*(g.scale 0 * (z*g.q)) := by rw [total_eq]; ring
    _ = (1+z)*z^2 := by rw [g.ratio, scale, pow_zero, mul_one, div_mul_cancel₀]; positivity
    _ ≤ (1+(1:ℝ)/2)*(1/2)^2 := by gcongr <;> exact g.small
    _ ≤ 1 := by norm_num

lemma high (g : Grid z) {j : ℕ} (hj : j < g.q) : g.point j ∈ Set.Icc 0 1 :=
  g.mem (hj.trans_le (Nat.le_add_right ..))

lemma low (g : Grid z) {j : ℕ} (hj : j < g.total) : g.point j ∈ Set.Icc 0 2 :=
  ⟨(g.mem hj).1, (g.mem hj).2.trans (by norm_num)⟩

lemma shift (g : Grid z) (i j : ℕ) : g.point (j + 2^i) - g.point j = z * g.scale i := by
  unfold point scale
  push_cast
  ring

lemma sum_shift {m q r : ℕ} (hr : q + r ≤ m) {f t : ℕ → ℝ}
    (h : ∀ j < q, f j ≤ t (j+r)) (ht : ∀ j < m, 0 ≤ t j) :
    ∑ j ∈ range q, f j ≤ ∑ j ∈ range m, t j := by
  calc
    _ ≤ ∑ j ∈ range q, t (j+r) := sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ = ∑ j ∈ (range q).image (·+r), t j := by rw [sum_image]; intro i _ j _; exact add_right_cancel
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      rw [mem_range] at hi ⊢; omega) (fun j hj _ => ht j (mem_range.mp hj))

def gap (g : Grid z) (K : ℝ) (H L : ℝ → Set Pair) (s : ℝ) :=
  (∑ j ∈ range g.q, margin K z (H (g.point j)) s) -
  (∑ j ∈ range g.total, B (L (g.point j)) ((1-z)*s))

variable {K X : ℝ} {H L : ℝ → Set Pair}

lemma step (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K)
    {i : ℕ} (hi : i ≤ g.N) :
    g.gap K H L (g.scale (i+1)) ≤ g.gap K H L (g.scale i) := by
  obtain ⟨_, hiH⟩ := a.high
  have hr : g.q + 2^i ≤ g.total := by unfold total; gcongr
  have hs := g.scale_pos i
  have hz := g.hz
  have hz' := g.lt
  rw [show g.scale (i+1) = 2*g.scale i by unfold scale; ring]
  unfold gap
  have aux : ∀ a b c d : ℝ, a-c ≤ b-d → a-b ≤ c-d := by intros; linarith
  apply aux
  rw [ ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_shift hr
  · intro j hj
    have hl := g.low (j := j+2^i) (by omega)
    have hstep := a.exchange _ (g.high hj) _ ⟨?_,hl.2⟩
    · rw [g.shift] at hstep
      exact exchange (okay_of (hiH _ (g.high hj))) (okay_of (a.low _ hl))
        hz hz' hs (g.scale_le hi) hk hstep
    · rw [← sub_pos, g.shift]
      positivity
  · intro j hj
    exact sub_nonneg.mpr ((okay_of (a.low _ (g.low hj))).mono (by positivity)
      (by gcongr; linarith))

lemma telescope (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K) :
    g.gap K H L (z^2) ≤ g.gap K H L (g.scale 0) := by
  rw [← g.last]
  suffices ∀ i ≤ g.N, g.gap K H L (g.scale i) ≤ g.gap K H L (g.scale 0) from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hi' : i ≤ g.N := Nat.le_of_succ_le hi
    exact (g.step a hk hi').trans (ih hi')

lemma initial (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K)
    (hint : ∀ u ∈ Set.Icc 0 1, B (H u) (g.scale 0) ≤ z) :
    g.gap K H L (g.scale 0) ≤ g.q * z := by
  have hz := g.hz
  have hz' := g.lt
  have hs := g.scale_pos 0
  unfold gap
  refine (sub_le_self _ (sum_nonneg fun j hj =>
    (okay_of (a.low _ (g.low (mem_range.mp hj)))).nonneg (by positivity))).trans ?_
  conv_rhs => rw [← nsmul_eq_mul, ← card_range g.q, ← sum_const]
  apply sum_le_sum
  intro j hj
  have ll := hint _ (g.high (mem_range.mp hj))
  have hw := w_nonneg hz hz'.le hs (g.scale_le (Nat.zero_le _)) hk
  unfold margin
  linear_combination (1-z)*ll + (1-z)*hw + sq_nonneg z

lemma terminal (g : Grid z) (a : AtWidth H L X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (highB : ∀ u ∈ Set.Icc 0 1, X + 100*z*(X+K) ≤ B (H u) (z^2)) :
    g.q * z < g.gap K H L (z^2) := by
  have hz := g.hz
  have hz' := g.lt
  let Y := X + 2*z*K
  have lowB : ∀ j < g.total, B (L (g.point j)) ((1-z)*z^2) ≤ Y := by
    intro j hj
    have h := a.low _ (g.low hj)
    calc
      _ ≤ X + (1-z)*z^2*(K+1) := (okay_of h).le (by positivity) h.2
      _ ≤ X + 1*z*(2*K) := by gcongr <;> nlinarith
      _ = _ := by unfold Y; ring
  unfold gap
  rw [lt_sub_iff_add_lt]
  calc
    _ ≤ g.q * z + ∑ _j ∈ range g.total, Y :=
        add_le_add le_rfl (sum_le_sum fun j hj => lowB j (mem_range.mp hj))
    _ = ∑ _j ∈ range g.q, (z + (1+z)*Y) := by
        simp only [sum_const, card_range, nsmul_eq_mul, total_eq]; ring
    _ < _ := ?_
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr g.qpos.ne')
  intro j hj
  unfold margin
  calc
    _ ≤ z*K + (1+z)*X + 2*(2*z*K) := by
        unfold Y
        linear_combination z*hk + 2*z*K*hz'.le
    _ < (1-z)*(X + 100*z*X + 70*z*K) := by
        -- surplus = (98-100z)zX+(65-70z)zK
        have hp : 0 < 48*z*X + 30*z*K := by positivity
        linear_combination hp + (100*z*X+70*z*K)*g.small
    _ ≤ _ := by
        gcongr 1
        linarith only [w_small hz hz'.le hk, highB _ (g.high (mem_range.mp hj))]

end Grid

lemma width {K X : ℝ} {H L : ℝ → Set Pair} (a : AtWidth H L X K)
    (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) (hz : z = 1/n) :
    ∃ u ∈ Set.Icc 0 1, ∃ h ∈ H u,
      h.x ≤ X + 100*z*(X+K) ∧ h.d ≤ (X + 100*z*(X+K)) / z^2 := by
  have np : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have zp : 0 < z := by rw [hz]; positivity
  obtain ⟨D, hi⟩ := a.high
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (z*(D+1)) (by norm_num : (1:ℝ) < 2)
  let g : Grid z := {
    hz := zp
    small := by rw [hz]; gcongr
    N := N
    q := n * 2^N
    qpos := by positivity
    ratio := by rw [hz]; push_cast; field_simp
  }
  have hint : ∀ u ∈ Set.Icc 0 1, B (H u) (g.scale 0) ≤ z := by
    intro u hu
    have high := hi u hu
    refine ((okay_of high).le (g.scale_pos 0).le high.2).trans ?_
    rw [zero_add, Grid.scale, pow_zero, mul_one, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    change z^2 * (D+1) ≤ z*2^N
    linear_combination z*hN.le
  by_contra no
  apply ((g.telescope a hk).trans (g.initial a hk hint)).not_gt
  apply g.terminal a hk hx
  intro u hu
  have ok := okay_of (hi u hu)
  apply ok.inf
  intro h hh
  obtain ⟨hx',hd⟩ := ok.pos h hh
  by_contra! bad
  unfold value at bad
  refine no ⟨u,hu,h,hh,?_,(le_div_iff₀ (by positivity)).mpr ?_⟩
  · linear_combination bad.le + z^2*hd
  · linarith only [hx',bad,sq_nonneg z]

end Integral

open Filter
variable {K X p : ℝ} {R : Region}

lemma Seed.integrate (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) :
    let z : ℝ := 1/n
    Reach R (X + 100*z*(X+K)) ((X + 100*z*(X+K)) / z^2) := by
  apply Eventually.frequently
  filter_upwards [seed] with w hw
  obtain ⟨_,a⟩ := hw
  exact Integral.width a hk hx n hn rfl

lemma Seed.precise (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (hp : 0 < p) : ∃ d, Reach R (X+p) d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (100*(X+K)/p))
  obtain ⟨hn,bd⟩ := max_le_iff.mp hn.le
  refine ⟨_, (seed.integrate hk hx n hn).mono (add_le_add le_rfl ?_) le_rfl⟩
  rw [show 100*(1/(n:ℝ))*(X+K) = 100*(X+K)/n by ring]
  exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hp).mp bd)
