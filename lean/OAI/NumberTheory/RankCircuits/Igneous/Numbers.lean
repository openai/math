module
-- OAI.NumberTheory.EllipticRank: added Horizon trigger.
public import OAI.NumberTheory.RankCircuits.ScaleSeq

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

def powerN (i e : ℕ) : ℕˢ := QN i ^ e

@[trop_trigger NSA.hnatCast] theorem powerN_cast (i e : ℕ) :
    (powerN i e : ℝˢ) = Q i ^ e := by
  unfold powerN Q
  standardize
  norm_cast

theorem powerN_pos (i e : ℕ) : 0 < powerN i e := by
  unfold powerN
  exact pow_pos (QN_pos i) _

/-- Basic width unit, Q 0. -/
@[trop_unfold] abbrev U : ℝˢ := Q 0
abbrev UN : ℕˢ := QN 0
theorem UN_cast : (UN : ℝˢ) = U := QN_cast _

/-- Ramp width. -/
@[trop_unfold] abbrev W : ℝˢ := U ^ 1024
abbrev WN : ℕˢ := powerN 0 1024
theorem WN_cast : (WN : ℝˢ) = W := powerN_cast ..

/-- Initial ZOOM radius. -/
@[trop_unfold] abbrev T : ℝˢ := U ^ 922
abbrev TN : ℕˢ := powerN 0 922
theorem TN_cast : (TN : ℝˢ) = T := powerN_cast ..

/-- Deck depth. -/
@[trop_unfold] abbrev J : ℝˢ := Q 200
abbrev JN : ℕˢ := QN 200
theorem JN_cast : (JN : ℝˢ) = J := QN_cast ..

/-- Row reserve per group. -/
@[trop_unfold] abbrev copies : ℝˢ := Q 450
abbrev copiesN : ℕˢ := QN 450
theorem copiesN_cast : (copiesN : ℝˢ) = copies := QN_cast ..

/-- Basic marker dimension. -/
@[trop_unfold] abbrev m : ℝˢ := Q 500 ^ 1000
abbrev mN : ℕˢ := powerN 500 1000
theorem mN_cast : (mN : ℝˢ) = m := powerN_cast ..

/-- Mask budget scale. -/
@[trop_unfold] abbrev breadth : ℝˢ := Q 500 ^ 5
abbrev breadthN : ℕˢ := powerN 500 5
theorem breadthN_cast : (breadthN : ℝˢ) = breadth := powerN_cast ..

/-- Signal buffer in ramp/MS marker shear. -/
@[trop_unfold] abbrev noiseCut : ℝˢ := Q 0 ^ 10
abbrev noiseCutN : ℕˢ := powerN 0 10
theorem noiseCutN_cast : (noiseCutN : ℝˢ) = noiseCut := powerN_cast ..

/-- Bound for scores of seeds/ignitions. -/
@[trop_unfold] abbrev seedCap : ℝˢ := Q 1000
abbrev seedCapN : ℕˢ := QN 1000
theorem seedCapN_cast : (seedCapN : ℝˢ) = seedCap := QN_cast ..

/-- Carrier bit-length in main slots (n). -/
@[trop_unfold] abbrev pencilWidth : ℝˢ := Q 1000000000
abbrev pencilWidthN : ℕˢ := QN 1000000000
theorem pencilWidthN_cast : (pencilWidthN : ℝˢ) = pencilWidth := QN_cast ..

/-- Frame-entry allowance. -/
@[trop_unfold] abbrev frameCap : ℝˢ := Q 700

/-- Long clock range allowance. -/
@[trop_unfold] abbrev clockCap : ℝˢ := W ^ 4

/-- High frequency reference. -/
@[trop_unfold] abbrev anchorFreq : ℝˢ := Q 2000000

/-- Anchor operational precision scale. -/
abbrev gS : Scale := QS 1000000

theorem bigExp {x : ℝˢ} (p : 0 < x) (h : 1 ≺ x) :
    0 < hexp x ∧ 1 ≺ₐ[x] hexp x :=
  ⟨by standardize; exact Real.exp_pos _, hexp_fast _ p h⟩

theorem expGap {x y : ℝˢ} (h : x ≺ y) (p : 0 < y) (b : 1 ≺ y) :
    1 ≺ₐ[hexp x] hexp y := by
  by_cases e : 2 ≤ hexp x
  · exact hexp_gap x y e p h
  · have : 0 < hexp x := by standardize; exact Real.exp_pos _
    trop [bigExp p b]

theorem log_gap_lt {x y : ℝˢ} (hx : 0 < x) (hy : 0 < y)
    (h : hlog x ≺ hlog y) (p : 0 < hlog y) (b : 1 ≺ hlog y) :
    1 ≺ₐ[x] y := by
  have a := expGap h p b
  rwa [show hexp (hlog x) = x by standardize with hx; exact Real.exp_log hx,
    show hexp (hlog y) = y by standardize with hy; exact Real.exp_log hy] at a

/-- Ē(i) = exp(U ^ (i+1)). Later sizes grow on the deck-depth base. -/
def expU (i : ℕ) : ℝˢ := hexp (U ^ (i+1))

/-- Ġ(i) = exp(J ^ (i+1)). -/
def expJ (i : ℕ) : ℝˢ := hexp (J ^ (i+1))

private theorem rising (x : ℝˢ) (p : 0 < x) (b : 1 ≺ x) (i : ℕ) :
    x ≤ x^(i+1) :=
  le_self_pow₀ (by trop) (Nat.succ_ne_zero i)

private theorem rise_gap (x : ℝˢ) (p : 0 < x) (b : 1 ≺ x)
    (i j : ℕ) (h : i < j) :
    1 ≺ₐ[hexp (x^(i+1))] hexp (x^(j+1)) := by
  have a : x^(i+1) * x ≤ x^(j+1) :=
    pow_succ x _ ▸ pow_le_pow_right₀ (by trop) (by omega)
  have := rising x p b i
  apply expGap <;> trop

theorem expU_gap (i j : ℕ) (h : i < j) :
    1 ≺ₐ[expU i] expU j :=
  rise_gap U (by trop) (by trop) i j h

theorem expJ_gap (i j : ℕ) (h : i < j) :
    1 ≺ₐ[expJ i] expJ j :=
  rise_gap J (by trop) (by trop) i j h

theorem log_expU (i : ℕ) : hlog (expU i) = U ^ (i+1) := by
  unfold expU; standardize; exact Real.log_exp _
theorem log_expJ (i : ℕ) : hlog (expJ i) = J ^ (i+1) := by
  unfold expJ; standardize; exact Real.log_exp _

theorem Q_expU_gap (i j : ℕ) :
    0 < expU j ∧ 1 ≺ₐ[Q i] expU j := by
  have p : 0 < expU j := by unfold expU; standardize; exact Real.exp_pos _
  have := rising U (by trop) (by trop) j
  refine ⟨p, log_gap_lt (by trop) p ?_ ?_ ?_⟩ <;> rw [log_expU] <;> trop

theorem expU_expJ_gap (i j : ℕ) :
    0 < expJ j ∧ 1 ≺ₐ[expU i] expJ j := by
  have p : 0 < expJ j := by unfold expJ; standardize; exact Real.exp_pos _
  have := rising J (by trop) (by trop) j
  have lo : U^(i+1) ≼ₐ[U] 1 := by
    refine ⟨i+1, ?_⟩
    rw [abs_one, mul_one, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _
  refine ⟨p, log_gap_lt (Q_expU_gap 0 i).1 p ?_ ?_ ?_⟩
  · rw [log_expU, log_expJ]; trop
  all_goals rw [log_expJ]; trop

-- Trigger comparisons past generous hardcoded ranks for convenience.
@[trop_trigger expU] theorem expU_large (j : ℕ) :
    0 < expU j ∧ 1 ≺ₐ[Q 1000000000000] expU j :=
  Q_expU_gap ..

@[trop_trigger expJ] theorem expJ_large (j : ℕ) :
    0 < expJ j ∧ 1 ≺ₐ[expU 1000000] expJ j :=
  expU_expJ_gap ..

attribute [trop_nat_chain expU] expU_gap
attribute [trop_nat_chain expJ] expJ_gap

/-- Row separation factor. -/
@[trop_unfold] abbrev shearBase : ℝˢ := expU 5119

/-- Marker separation for insertion. -/
@[trop_unfold] abbrev columnBase : ℝˢ := expU 6143

/-- Working fine accuracy (with depth exponent 4). -/
@[trop_unfold] abbrev S : ℝˢ := expJ 3

theorem log_shearBase : hlog shearBase = U ^ 5120 := log_expU _
theorem log_columnBase : hlog columnBase = U ^ 6144 := log_expU _
theorem log_S : hlog S = J ^ 4 := log_expJ _

example : 1 ≺ₐ[columnBase] S := by trop
example : 1 ≺ₐ[W] m := by trop

example : (0 : ℝˢ) < WN := by trop
example : 1 ≺ₐ[gS.v] pencilWidth := by trop

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

-- Reached when `BelowHorizon` unfolds.
@[trop_trigger horizonH] theorem horizon_beyond :
    1 ≺ₐ[expJ 1000000] horizonH := by
  have h : 1 ≺ₐ[expJ 1000000] hexp logHorizonCore := by
    unfold expJ
    simp only [Nat.reduceAdd]
    have := toLogHorizonCore (i := 201) (by decide)
    apply expGap
    · trop [logHorizonCore_pos]
    · exact logHorizonCore_pos
    · trop [logHorizonCore_pos]
  have p : 0 < hexp logHorizonCore := by standardize; exact Real.exp_pos _
  trop [horizonH_bounds]

example : BelowHorizon (expU 1024) := by trop

end OAI.NumberTheory.RankCircuits.Igneous
