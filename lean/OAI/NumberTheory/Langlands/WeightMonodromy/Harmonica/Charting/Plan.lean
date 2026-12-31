module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Wide
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Chart
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Charting parameters

Low intervals of span `δ = exp (-4*q)`, based at the k test shifts
(indexed from 0). Use two widths:

* Far graph between Low and two partners (main, spare) at -T+O(1).
  Ratio width/degree exactly `exp (T/2)/δ` like the MS.
  Normalize so this box has volume one.
* Near square between Low and a label fiber at `-100*q`. Same degree,
  ratio width/degree about `exp (40*q)` adjusted so width divides the far one.

Allow the far mesh the larger log complexity scale `R * Λ`.
This asks for stronger geometric fit by a factor of Λ, but the far
error target is also proportional to Λ.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Charting

open Real Incidence Incidence.Packets

/-- The choices of both scales. The label subfield is used for the near highs. -/
structure Plan (K K₀ : GField) where
  le : K₀ ≤ K
  bad : Set (FinPlace ℚ)
  k : ℕ
  μ : ℝ
  T : ℝ
  q : ℝ
  l : ℝ
  n : ℕ
  kpos : 0 < k
  μone : 1 ≤ μ
  qlarge : 2 ^ 100 ≤ q
  size : μ + k + 10 ≤ q / 10
  l_nonneg : 0 ≤ l
  l_le : l ≤ T / 2 - 100 * q
  deg : (K₀.d : ℝ) ≤ T ^ 2
  polynomial : T ^ 2 ≤ exp (q / 1000)
  copies : exp (T / 2 - 36 * q) ≤ n
  copies' : (n : ℝ) ≤ exp (T / 2 - 36 * q + 1)

namespace Plan

variable {K K₀ : GField} (p : Plan K K₀)

def R : ℝ := p.T ^ 2
def Λ : ℝ := exp p.l
def δ : ℝ := exp (-4 * p.q)
def W : ℝ := spanHalf p.k p.μ
def target : ℝ := farError p.T p.q p.l
def slack : ℝ := exp (-p.q) / 112

lemma q_big : 10000 ≤ p.q := by linarith only [p.qlarge]
lemma q_le : 200 * p.q ≤ p.T := by linarith only [p.l_nonneg, p.l_le]
lemma T_le : 2 * p.T ≤ p.R := by growth unfold [R] [p.q_le, p.q_big]
lemma large : 2 ^ 100 ≤ p.R := by linarith only [p.qlarge, p.q_le, p.T_le]
lemma one : 1 ≤ p.R := by linarith only [p.large]
lemma tiny : p.R ≤ exp (p.q / 1000) := p.polynomial

lemma one_Λ : 1 ≤ p.Λ := one_le_exp p.l_nonneg
lemma Λ_le : p.Λ ≤ exp p.R :=
  exp_le_exp.mpr (by linarith only [p.T_le, p.l_le, p.q_big, p.one])

lemma δ_pos : 0 < p.δ := exp_pos _
lemma δ_le : p.δ ≤ 1 / 16 := by growth unfold [δ] [p.q_big]

lemma W_one : 1 ≤ p.W := by
  unfold W spanHalf
  linarith only [p.μone, Nat.cast_nonneg (α := ℝ) p.k]
lemma W_le : p.W + 1 ≤ p.q / 10 := by
  unfold W spanHalf
  linarith only [p.size]
lemma μsmall : 2 * p.μ ≤ p.T := by
  linarith only [p.size, p.q_le, p.q_big, Nat.cast_nonneg (α := ℝ) p.k]

lemma index (i : Fin p.k) : (i.val : ℝ) < p.k := by exact_mod_cast i.isLt

instance : NeZero p.k := ⟨p.kpos.ne'⟩

lemma target_le : p.target ≤ 1 := by growth unfold [target, farError] [p.l_le, p.q_big]

def short : Scale :=
  ⟨p.R, exp (-8 * p.q), exp (p.T / 4 + 2 * p.q) / p.n, exp (-(p.T / 4 + 2 * p.q))⟩
def long : Scale :=
  { p.short with τ := exp (-p.T / 2 + p.l + 6 * p.q), H := p.n * p.short.H }

lemma npos : 0 < (p.n : ℝ) := (exp_pos _).trans_le p.copies

lemma sH : exp (-p.T / 4 + 38 * p.q - 1) ≤ p.short.H := by
  simp only [short]
  growth [p.copies', p.npos]

lemma sH' : p.short.H ≤ exp (-p.T / 4 + 38 * p.q) := by
  simp only [short]
  growth [p.copies]

lemma lH : p.long.H = exp (p.T / 4 + 2 * p.q) := mul_div_cancel₀ _ p.npos.ne'

lemma sd : p.short.d = exp (-(p.T / 4 + 2 * p.q)) := rfl
lemma ld : p.long.d = exp (-(p.T / 4 + 2 * p.q)) := rfl

lemma sτ : p.short.τ = exp (-8 * p.q) := rfl
lemma lτ : p.long.τ = exp (-p.T / 2 + p.l + 6 * p.q) := rfl

lemma normalized : p.long.vol = 1 := by
  rw [Scale.vol, p.lH, p.ld, ← exp_add, add_neg_cancel, exp_zero]

lemma replicated : p.n * p.short.vol = 1 := (mul_assoc ..).symm.trans p.normalized

lemma short_valid : p.short.Valid where
  large := p.large
  τ_min := exp_le_exp.mpr (show -p.R ≤ _ by linarith only [p.q_le, p.q_big, p.T_le])
  small := show p.short.τ * p.R ^ 5 ≤ 1 by growth [p.sτ, p.one, p.tiny, p.q_big]
  H_min := show exp (-p.R) ≤ _ by growth [p.sH, p.q_big, p.T_le, p.one]
  H_max := show _ ≤ exp p.R by growth [p.sH', p.q_le, p.q_big, p.T_le]
  d_min := exp_le_exp.mpr (show -p.R ≤ _ by linarith only [p.q_le, p.q_big, p.T_le])
  d_max := exp_le_exp.mpr (show _ ≤ p.R by linarith only [p.q_le, p.q_big, p.T_le])

lemma long_valid : p.long.Valid where
  large := p.large
  τ_min := exp_le_exp.mpr (show -p.R ≤ _ by linarith only [p.T_le, p.l_nonneg, p.q_big, p.one])
  small := show p.long.τ * p.R ^ 5 ≤ 1 by growth [p.lτ, p.one, p.tiny, p.q_big, p.l_le]
  H_min := show exp (-p.R) ≤ _ by growth [p.lH, p.one, p.q_big, p.q_le]
  H_max := show _ ≤ exp p.R by growth [p.lH, p.q_le, p.q_big, p.T_le]
  d_min := p.short_valid.d_min
  d_max := p.short_valid.d_max

lemma sharp : 14 * p.long.ε ≤ p.target := by
  change 14 * (p.R ^ 200 * _) ≤ _
  growth unfold [target, farError] [p.lτ, p.one, p.tiny, p.q_big]

lemma slack_l : p.long.ε ≤ p.slack := by
  change p.R ^ 200 * _ ≤ _
  growth unfold [slack] [p.lτ, p.one, p.tiny, p.q_big, p.l_le]

lemma slack_s : p.short.ε ≤ p.slack := by
  change p.R ^ 200 * _ ≤ _
  growth unfold [slack] [p.sτ, p.one, p.tiny, p.q_big]

def low (i : Fin p.k) : Side K.G := ⟨⟨-i.val, -i.val + p.δ⟩, Finset.univ⟩
def top (g : K₀.G) : Side K.G := ⟨⟨-100 * p.q, -100 * p.q + 1 / 16⟩, fiber p.le g⟩

lemma low_span i : (p.low i).I.span = p.δ := add_sub_cancel_left _ _
lemma top_span g : (p.top g).I.span = 1 / 16 := add_sub_cancel_left _ _

lemma low_good i : (p.low i).Good :=
  ⟨lt_add_of_pos_right _ p.δ_pos, Finset.univ_nonempty⟩

lemma low_lo i : -p.q / 10 ≤ (p.low i).I.lo :=
  show _ ≤ -(i.val : ℝ) by linarith only [p.index i, p.size, p.μone]

lemma low_hi i : (p.low i).I.hi ≤ 1 :=
  show -(i.val : ℝ) + p.δ ≤ _ by linarith only [Nat.cast_nonneg (α := ℝ) i.val, p.δ_le]

lemma slope_low i x (hx : x ∈ (p.low i).I) : |x + i.val| ≤ p.δ := by
  change -(i.val : ℝ) ≤ x ∧ x < -(i.val : ℝ) + p.δ at hx
  rw [abs_le]
  constructor <;> linarith only [hx]

lemma low_vert i : exp (-4 * p.q - p.q / 10) ≤ (p.low i).vert := by
  have dens : (p.low i).density = 1 := full_density ..
  rw [Side.vert, dens, mul_one]
  apply le_trans _ (p.low_good i).pos.cost_lower.le
  rw [p.low_span, δ, ← exp_add, exp_le_exp]
  linarith only [p.low_lo i]

lemma low_short i : p.short.Low (p.low i) where
  toGood := p.low_good i
  lo := show -p.R ≤ _ by linarith only [p.low_lo i, p.T_le, p.q_le, p.q_big]
  hi := (p.low_hi i).trans p.one
  span := show _ ≤ p.R by growth [p.low_span i, p.δ_le, p.large]
  fit := by
    growth unfold [Side.lowOrd, Scale.vol] [p.sd, p.sτ, p.sH, p.q_big, p.low_hi i, p.low_vert i]

lemma low_fit i :
    p.Λ * ((p.low i).lowOrd p.long.d) ^ 2 * exp (p.low i).I.hi ≤ p.long.τ * p.long.vol := by
  growth unfold [Side.lowOrd, Λ] [p.ld, p.lτ, p.normalized, p.q_big, p.low_hi i, p.low_vert i]

lemma low_long i : p.long.Low (p.low i) where
  toGood := p.low_good i
  lo := (p.low_short i).lo
  hi := (p.low_short i).hi
  span := (p.low_short i).span
  fit := by
    apply le_trans _ (p.low_fit i)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) p.one_Λ) (exp_pos _).le

lemma top_horiz g : exp (-p.q) ≤ (p.top g).horiz := by
  have dens : (p.top g).density = 1 / K₀.d := fiber_density ..
  rw [Side.horiz, p.top_span, dens]
  growth [show (K₀.d : ℝ) ≤ p.R from p.deg, d_pos K₀, p.tiny, p.q_big]

lemma top_short g : p.short.High (p.top g) where
  pos := lt_add_of_pos_right _ (by norm_num)
  labels := fiber_nonempty ..
  lo := show -p.R ≤ -100 * p.q by linarith only [p.q_le, p.T_le, p.q_big]
  hi := show -100 * p.q + 1 / 16 ≤ p.R by linarith only [p.one, p.q_big]
  fit := by
    have he : (p.top g).I.hi = -100 * p.q + 1 / 16 := rfl
    growth unfold [Side.highOrd, Scale.vol]
      [p.sd, p.sτ, p.sH, p.sH', p.q_big, p.top_horiz g, he]

/-- Main/Spare -/
def high (b : Bool) : Side K.G :=
  ⟨if b then ⟨-p.T - p.W, -p.T + p.W⟩ else ⟨-p.T - p.W - 1, -p.T - p.W⟩, Finset.univ⟩

lemma high_disj : Disjoint (p.high true).region (p.high false).region :=
  Set.disjoint_left.mpr fun _ a b => a.1.1.not_gt b.1.2

lemma high_slope x (hx : x ∈ (p.high true).I) : |x + p.T| ≤ p.W := by
  change -p.T - p.W ≤ x ∧ x < -p.T + p.W at hx
  rw [abs_le]
  constructor <;> linarith only [hx]

lemma sight i x (hx : x ∈ (p.low i).I) t (ht : |t - p.T| ≤ p.μ) : x - t ∈ (p.high true).I := by
  change -p.T - p.W ≤ x - t ∧ x - t < -p.T + p.W
  unfold W spanHalf
  constructor <;> linarith only [abs_le.mp (p.slope_low i x hx), abs_le.mp ht,
    p.δ_le, p.index i, Nat.cast_nonneg (α := ℝ) i.val]

lemma high_span (b : Bool) : (p.high b).I.span = if b then 2 * p.W else 1 := by
  cases b <;> simp only [high, Seg.span, Bool.false_eq_true, ite_false, ite_true] <;> ring

lemma high_span_one b : 1 ≤ (p.high b).I.span := by
  rw [p.high_span]
  split <;> linarith only [p.W_one]

lemma high_horiz b : (p.high b).horiz = (p.high b).I.span := by
  have dens : (p.high b).density = 1 := full_density ..
  rw [Side.horiz, dens, mul_one]

lemma high_hi b : (p.high b).I.hi ≤ -p.T + p.q := by
  cases b <;> simp only [high, Bool.false_eq_true, ite_false, ite_true] <;>
    linarith only [p.W_le, p.W_one]

lemma high_fit b :
    p.Λ * ((p.high b).highOrd p.long.H) ^ 2 * exp (p.high b).I.hi ≤ p.long.τ * p.long.vol := by
  growth unfold [Side.highOrd, Λ]
    [p.lH, p.lτ, p.normalized, p.q_big, p.high_hi b, p.high_horiz b, p.high_span_one b]

lemma high_long b : p.long.High (p.high b) where
  pos := Seg.span_pos.mp (zero_lt_one.trans_le (p.high_span_one b))
  labels := Finset.univ_nonempty
  lo := by
    change -p.R ≤ _
    cases b <;> simp only [high, Bool.false_eq_true, ite_false, ite_true] <;>
      linarith only [p.W_le, p.q_le, p.T_le, p.q_big]
  hi := show _ ≤ p.R by linarith only [p.high_hi b, p.q_le, p.q_big, p.one]
  fit := by
    apply le_trans _ (p.high_fit b)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) p.one_Λ) (exp_pos _).le

def board : Board :=
  ⟨p.R * p.Λ, (p.high true).I.endpoints ∪ (p.high false).I.endpoints⟩

lemma board_le : p.R ≤ p.board.R := le_mul_of_one_le_right (by linarith only [p.one]) p.one_Λ

lemma modest : p.board.Modest := by
  have h := p.one.trans p.board_le
  exact ⟨h, by linarith only [h], (Count.endpoints _).union (Count.endpoints _)
    (by linarith only [h]) (by linarith only [h])⟩

lemma marks b : p.board.Marks (p.high b).I := by
  apply p.board.marks_of_subset
  cases b
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left

lemma precise : exp (-4 * p.board.R) ≤ exp (-p.T ^ 2 - exp p.l) := by
  have h : p.Λ ≤ p.board.R := le_mul_of_one_le_left (exp_pos _).le p.one
  exact exp_le_exp.mpr (show _ ≤ -p.R - p.Λ by linarith only [h, p.board_le, p.one])

abbrev Q (i : Fin p.k) := p.board.low (p.low i)
abbrev F (b : Bool) := p.board.high (p.high b)

lemma qualityQ i : (p.Q i).Quality p.board.R (exp (-4 * p.board.R)) :=
  Board.Controlled.low p.modest le_rfl
    ((neg_le_neg p.board_le).trans (p.low_long i).lo) ((p.low_long i).hi.trans p.board_le)

lemma qualityF b : (p.F b).Quality p.board.R (exp (-4 * p.board.R)) :=
  Board.Controlled.high p.modest le_rfl
    ((neg_le_neg p.board_le).trans (p.high_long b).lo) ((p.high_long b).hi.trans p.board_le)

lemma goodQ i : (p.Q i).Good := (p.qualityQ i).good (p.low_good i)
lemma goodF b : (p.F b).Good := (p.qualityF b).good (p.high_long b).toGood

end Plan

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Charting
