module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Chip


/-!
# Yield estimates on one chip
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}

/-- Limit length for a ticket series. -/
def Yield (T : System t) (a : Tick → Layout) (b : Tick → Tickets) (v : ℝ) :=
  Tendsto (fun i ↦ (a i).out (T.d i) (b i)) later (𝓝 v)

abbrev YieldFull (T : System t) (a : Tick → Layout) (v : ℝ) :=
  Yield T a (fun i ↦ (a i).all) v

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Compatible R] in
lemma Deck.pay_nonneg (D : Deck t) {w : ℝ} (hw : 0 < w) (b : Band) :
    0 ≤ D.pay w b :=
  sub_nonneg.mpr ((rk_mono le_top).trans (by rw [Sb.rk_top]; exact (D.space hw).le))

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Compatible R] in
lemma Deck.pay_none (D : Deck t) (w : ℝ) : D.pay w none = w := by
  simp [Deck.pay,D.void,Sb.rk_bot]

open Finset

private lemma product {ι : Type} (f g : ι → ℝ) (e : ℝ)
    (nn : ∀ j, 0 ≤ f j) (le : ∀ j, f j ≤ g j)
    (bd : ∀ j, g j ≤ 1) (gap : ∀ j, g j - f j ≤ e) (s : Finset ι) :
    |(∏ j ∈ s, f j) - (∏ j ∈ s, g j)| ≤ s.card * e := by
  classical
  have l s : (∏ j ∈ s, f j) ≤ (∏ j ∈ s, g j) :=
    prod_le_prod₀ (fun j _ ↦ nn j) (fun j _ ↦ le j)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (l _))]
  induction s using Finset.induction with
  | empty => simp
  | @insert j s n ih =>
    rw [prod_insert n, prod_insert n, card_insert_of_notMem n, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    have h : (∏ j ∈ s, f j) ≤ 1 :=
      prod_le_one₀ (fun _ _ ↦ nn _) (fun _ _ ↦ (le _).trans (bd _))
    linarith only [mul_nonneg (sub_nonneg.mpr (le j)) (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr (bd j)) (sub_nonneg.mpr (l s)),
      gap j, ih]

namespace Chip
variable {α : Type} [Fintype α] {c : Chip T α}

lemma yield_many (h : c.many = true) {b : Tick → ℕ → ℝ} {v : ℝ}
    (lo : ∀ i j, j < i.n → 0 ≤ b i j)
    (hi : ∀ i j, j < i.n → b i j ≤ 1)
    (prod : ∀ i, (∏ j : Fin i.n, b i j) = v) :
    Yield T c.layout (fun i j ↦ some (0,b i j)) (c.bonus * v) := by
  simp only [Yield, layout, spread, h, ↓reduceIte]
  simp only [Layout.out]
  refine c.limit.mul (tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ (fast (fun n ↦ n*2))
  filter_upwards [c.raw] with i e
  rw [Real.dist_eq, ← prod i, mul_assoc]
  have w : 1 - i.δ ≤ c.w i := by
    rw [e, c.unit h, ← cost]
    split <;> linarith only [c.cost_nn i,i.pos]
  have d (j : Fin i.n) := (T.deal i).at_ (c.pos i) le_rfl (lo i j j.2) (.inl rfl)
  refine (product _ _ (2*i.δ) (fun _ ↦ (T.d i).pay_nonneg (c.pos i) _)
    (fun j ↦ (d j).le.trans (by simp)) (fun j ↦ hi i j j.2) ?_ univ).trans (by simp)
  intro j; have := (d j).ge
  rw [sub_zero] at this
  rcases min_choice (c.w i) (b i j) with l|l <;> rw [l] at this <;>
    linarith only [this, w, hi i j j.2, i.pos]

set_option backward.isDefEq.respectTransparency.types false in
lemma yield_single (h : c.many = false) (w : Tendsto c.w later atTop)
    {a b : ℝ} (lo : 0 ≤ a) (hi : a ≤ b) :
    Yield T c.layout (fun _ _ ↦ some (a,b)) (c.bonus * (b-a)) := by
  simp [Yield, Layout.out, layout, spread, h]
  refine c.limit.mul (tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ fine))
  filter_upwards [w.eventually (eventually_ge_atTop b)] with i hb
  have d := (T.deal i).at_ (c.pos i) lo hi (.inr hb)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr d.le), sub_le_comm]
  exact min_eq_right ((sub_le_self b lo).trans hb) ▸ d.ge

lemma full_many (h : c.many = true) (f : c.face = some 1) :
    YieldFull T c.layout c.bonus := by
  simpa [YieldFull, layout, full, f] using!
    yield_many h (b := fun _ _ ↦ 1) (v := 1) (by simp) (by simp) (by simp)

lemma full_single (h : c.many = false) {v} (f : c.face = some v)
    (w : Tendsto c.w later atTop) :
    YieldFull T c.layout (c.bonus * v) := by
  simpa [YieldFull, layout, full, f] using!
    yield_single h w le_rfl (c.over v f).1

end Chip
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
