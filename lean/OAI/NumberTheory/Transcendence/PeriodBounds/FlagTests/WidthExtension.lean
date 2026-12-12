module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Block

/-!
# Width extension by shells

Variant of the blocking lemma. Suppose we can also descend vanishing
across a comparable-proportion direct sum cut. Then zeros at a dense
set of rates suffice (any schedule of widths). To line up widths,
we pad by powers to a comparable size, on both sides.

Builds on `Conjecture.Template.Width.Rate` and `.Dense`: common padding
and passage by continuity in the rate. Credits as in Block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Block.Test
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit
open Filter Topology

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m}

private lemma band {L : ℝ} (hL : 1 < L) {x q : ℝ} (hx : 0 < x) (hle : x ≤ q) :
    ∃ n : ℕ, q ≤ x * L^n ∧ x * L^n ≤ L * q := by
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near ((one_le_div hx).mpr hle) hL
  refine ⟨n+1, (div_le_iff₀' hx).mp hi.le, ?_⟩
  rw [pow_succ, ← mul_assoc, mul_comm _ L]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hx).mp lo) (by linarith)

/-- Put a register in a shell. -/
private lemma boost (hx : X.Warm) {L : ℕ} (ha : m.fire.Allows L) (hL : 1 < L)
    (q : ι → ℝ) {c : ℝ} (hle : ∀ i, X.dim i ≤ q i)
    (h : Tendsto (fun i => m.step i ^ 2 * Real.log (q i)) m.U (𝓝 c)) :
    ∃ Z : Safe m, Z.Warm ∧ Z.rate = c - X.rate ∧
      ∀ i, q i ≤ (X ◇ Z).dim i ∧ (X ◇ Z).dim i ≤ L * q i := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast hL
  choose n hn using fun i => band hL' (X.dim_pos i) (hle i)
  let Z := reg m (fun i => L ^ n i) (fun _ => pow_pos ha.pos _)
  have mul i : (X ◇ Z).dim i = X.dim i * Z.dim i := by
    change (Fintype.card (X i × Z i) : ℝ) = _
    rw [Fintype.card_prod, Nat.cast_mul]; rfl
  have hi i : q i ≤ (X ◇ Z).dim i ∧ (X ◇ Z).dim i ≤ L * q i := by
    rw [mul, show Z.dim i = (L:ℝ)^n i by rw [Frame.dim, card_reg, Nat.cast_pow]]
    exact hn i
  have qp i : 0 < q i := (X.dim_pos i).trans_le (hle i)
  have k := ((m.step_zero.pow 2).mul_const (Real.log L)).add h
  rw [zero_pow (by decide), zero_mul, zero_add] at k
  have hr : (X ◇ Z).HasRate c := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h k ?_ ?_
    · exact fun i => mul_le_mul_of_nonneg_left (Real.log_le_log (qp i) (hi i).1) (sq_nonneg _)
    · intro i
      dsimp
      rw [← mul_add, ← Real.log_mul (by linarith) (qp i).ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_log ((X ◇ Z).dim_pos i) (hi i).2) (sq_nonneg _)
  have : Z.HasRate (c - X.rate) :=
    (Tendsto.sub hr hx.hasRate).congr fun i => by
      dsimp
      rw [mul, Real.log_mul (X.dim_pos i).ne' (Z.dim_pos i).ne', ← mul_sub, add_sub_cancel_left]
  exact ⟨Z, this.warm_pow ha (fun _ => ⟨_,card_reg ..⟩), this.rate, hi⟩

variable {K : ℝ} (T : Test m K)

/-- Direct sum cut of comparable dimensions, descent principle.
Z (complement) need not satisfy warm. -/
def Cut : Prop :=
  ∀ (X Z : Safe m) (hx : X.Warm) (hy : (X.sum Z).Warm)
    (M : ℝ), (∀ i, X.dim i ≤ Z.dim i ∧ Z.dim i ≤ M * X.dim i) →
    T.val _ hy = 0 → T.val _ hx = 0

private lemma cut_of_double (h : T.Cut) (hx : X.Warm) (hy : Y.Warm) (M : ℝ)
    (hle : ∀ i, 2 * X.dim i ≤ Y.dim i ∧ Y.dim i ≤ M * X.dim i) (h0 : T.val _ hy = 0) :
    T.val _ hx = 0 := by
  have lt i : Fintype.card (X i) < Fintype.card (Y i) :=
    Nat.cast_lt (α := ℝ) |>.mp (show X.dim i < Y.dim i by linarith [(hle i).1, X.dim_pos i])
  let Z := reg m (fun i => Fintype.card (Y i) - Fintype.card (X i))
    (fun i => Nat.sub_pos_of_lt (lt i))
  let e (i) : Y i ≃ (X.sum Z) i := Fintype.equivOfCardEq (by
    change _ = Fintype.card (X i ⊕ Z i)
    rw [Fintype.card_sum, card_reg, Nat.add_sub_of_le (lt i).le])
  refine h _ _ hx (hy.equiv e) M (fun i => ?_) ((T.equiv hy _ e).symm.trans h0)
  have eq : Y.dim i = X.dim i + Z.dim i := by
    unfold Frame.dim
    rw [Fintype.card_congr (e i)]
    exact_mod_cast Fintype.card_sum (α := X i) (β := Z i)
  constructor <;> linarith [(hle i).1,(hle i).2,X.dim_pos i]

private lemma inherits (h : T.Cut) {L : ℕ} (ha : m.fire.Allows L) (hL : 1 < L)
    (hx : X.Warm) (hy : Y.Warm) (hle : X.rate ≤ Y.rate) (h0 : T.val _ hy = 0) :
    dist (T.val _ hx) 0 ≤ K * Real.sqrt (Y.rate - X.rate) := by
  have hl : 1 < (L:ℝ) := by exact_mod_cast hL
  let q i := max (X.dim i) (Y.dim i)
  have qp i : 0 < q i := (X.dim_pos i).trans_le (le_max_left ..)
  have qt : Tendsto (fun i => m.step i ^ 2 * Real.log (q i)) m.U (𝓝 Y.rate) := by
    rw [← max_eq_right hle]
    refine (Tendsto.max hx.hasRate hy.hasRate).congr fun i => ?_
    rcases le_total (X.dim i) (Y.dim i) with l|l
    · rw [show q i = _ from max_eq_right l]
      exact max_eq_right (mul_le_mul_of_nonneg_left (Real.log_le_log (X.dim_pos i) l) (sq_nonneg _))
    · rw [show q i = _ from max_eq_left l]
      exact max_eq_left (mul_le_mul_of_nonneg_left (Real.log_le_log (Y.dim_pos i) l) (sq_nonneg _))
  obtain ⟨A,hA,ra,ba⟩ := boost hx ha hL q (fun _ => le_max_left ..) qt
  have low i : Y.dim i ≤ 2*L*q i :=
    (le_max_right _ _).trans (le_mul_of_one_le_left (qp i).le (by linarith))
  have qt' : Tendsto (fun i => m.step i ^ 2 * Real.log (2*L*q i)) m.U (𝓝 Y.rate) := by
    simp_rw [Real.log_mul (show 2 * (L : ℝ) ≠ 0 by linarith) (qp _).ne', mul_add]
    simpa using ((m.step_zero.pow 2).mul_const (Real.log (2*L))).add qt
  obtain ⟨B,hB,rb,bb⟩ := boost hy ha hL _ low qt'
  have y : T.val _ (hy.pair hB) = 0 := by
    apply Eq.symm
    apply dist_le_zero.mp
    simpa [rb,h0] using T.pad hy hB
  have x : T.val _ (hx.pair hA) = 0 := by
    refine cut_of_double T h (hx.pair hA) (hy.pair hB) (L * (2*L)) (fun i => ?_) y
    exact ⟨(mul_le_mul_of_nonneg_left (ba i).2 (by norm_num)).trans
      (by rw [← mul_assoc]; exact (bb i).1),
      (bb i).2.trans (by rw [← mul_assoc]
                         exact mul_le_mul_of_nonneg_left (ba i).1 (by positivity))⟩
  rw [← ra, ← x]
  exact T.pad hx hA

/-- A cut-respecting test is zero if zero at widths with dense rates.
We can pad with powers of any allowed base > 1. -/
lemma zero_of_dense (h : T.Cut) (hK : 0 ≤ K)
    {L : ℕ} (ha : m.fire.Allows L) (hL : 1 < L)
    (hz : ∀ a b : ℝ, 0 ≤ a → a < b →
      ∃ (Y : Safe m) (hy : Y.Warm), a ≤ Y.rate ∧ Y.rate ≤ b ∧ T.val Y hy = 0)
    (X : Safe m) (hx : X.Warm) :
    T.val _ hx = 0 := by
  have e : Tendsto (fun x => K * Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).sqrt.const_mul K
  refine dist_le_zero.mp (ge_of_tendsto e ?_)
  filter_upwards [self_mem_nhdsWithin] with x px
  obtain ⟨Y,hy,lo,hi,y⟩ := hz X.rate (X.rate+x) hx.nonneg (lt_add_of_pos_right _ px)
  exact (T.inherits h ha hL hx hy lo y).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hK)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Block.Test
