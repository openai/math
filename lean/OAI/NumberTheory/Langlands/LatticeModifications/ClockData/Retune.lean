module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs

/-!
# Effective range of clock palettes

Our clock choices -- the several actual and dummy clocks per
leg with short-leg spread, and auxiliary clocks with a spread cap --
**do not restrict the effective width range**: every strict panel
price can be represented exactly. Even continuously on compact sets.

For each leg one price is the **total effective width** (`ClockData.span`);
the construction splits that width between the early and late effective jumps,
with a tiny symmetric perturbation. Each auxiliary value is realized by difference.

This concerns the **effective geometric/test direction**, not a
comparison across hardware, station inventories, etc.; in particular,
when using the representation here, arithmetic rank units (like
onset lengths) and other quantities on the station have to be read
with the **actual chosen** clocks.

`split_of_compact` gives the local uniform result. The positivity,
ordering and spread in `PitchRange` on the prescribed widths are
natural even if starting from many jumps (e.g., a leg width
proportional to some strictly positive weighted mean of lengths
in the leg, same factor across legs).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

set_option autoImplicit false

open Filter
open scoped Topology

variable {Leg : Type} (c : ClockData Leg)

/-- Strict effective panel prices in a chamber. -/
structure PitchRange (p : ℕ) (l : List Leg) (w : c.Panel → ℝ) : Prop where
  pos i : 0 < w i
  pairwise : l.Pairwise (fun i i' ↦ w (.inl i) < w (.inl i'))
  spread (i i' : Leg) : w (.inl i) < p * w (.inl i')

def tooth {n : ℕ} (δ : ℝ) (j : Fin n) : ℝ :=
  (1 + δ * ((j.val : ℝ) - (j.rev.val : ℝ))) / 2

/-- Clock realization. Choose any admissible aux onset lengths. -/
def splay (δ : ℝ) (w : c.Panel → ℝ) (y : c.Aux → ℝ) : c.Color
  | ⟨.inl i, j⟩ => Real.log (w (.inl i) * tooth δ j)
  | ⟨.inr i, j⟩ => Real.log (y i + w (.inr i) * j.val)

structure Witnesses (p : ℕ) (l : List Leg) (w : c.Panel → ℝ) (t : c.Color) : Prop where
  strict : c.Strict l t
  spread : c.Spread (Real.log p) t
  span : c.span (c.len t) = w

private def board (x : ℝ × (c.Panel → ℝ)) (i : Leg) (j) :=
  x.2 (.inl i) * tooth x.1 (j : Fin (c.jumps i))

private lemma board_zero (w) (i j) : c.board (0, w) i j = w (.inl i) / 2 := by simp [board, tooth, div_eq_mul_inv]

private lemma continuous_board (i j) : Continuous fun x ↦ c.board x i j := by
  unfold board tooth
  fun_prop

private structure Welcome (p : ℕ) (l : List Leg) (x : ℝ × (c.Panel → ℝ)) : Prop where
  pay i : 0 < x.2 i
  pos i j : 0 < c.board x i j
  pairwise : l.Pairwise fun i i' ↦ ∀ j k, c.board x i j < c.board x i' k
  band i j k : c.board x i j < Real.exp c.band * c.board x i k
  spread i i' j k : c.board x i j < p * c.board x i' k

variable {c} {p : ℕ} {l : List Leg} {w : c.Panel → ℝ}

private lemma PitchRange.welcome [Finite Leg] (h : c.PitchRange p l w) :
    ∀ᶠ x in 𝓝 (0, w), c.Welcome p l x := by
  have pay : ∀ᶠ x in 𝓝 ((0:ℝ), w), ∀ i, 0 < x.2 i :=
    eventually_all.mpr fun i ↦ (isOpen_lt continuous_const
      ((continuous_apply i).comp continuous_snd)).mem_nhds (h.pos _)
  have pos : ∀ᶠ x in 𝓝 (0, w), ∀ i j, 0 < c.board x i j := by
    simp only [eventually_all]
    intro i j
    exact (isOpen_lt continuous_const (c.continuous_board ..)).mem_nhds
      (by rw [Set.mem_ofPred_eq, board_zero]; exact half_pos (h.pos _))
  have pw : ∀ᶠ x in 𝓝 (0, w), l.Pairwise fun i i' ↦ ∀ j k, c.board x i j < c.board x i' k := by
    simp only [List.pairwise_iff_get, eventually_all]
    intro i i' hi j k
    refine (isOpen_lt (c.continuous_board ..) (c.continuous_board ..)).mem_nhds ?_
    rw [Set.mem_ofPred_eq, board_zero, board_zero]
    linarith [List.pairwise_iff_get.mp h.pairwise i i' hi]
  have band : ∀ᶠ x in 𝓝 (0, w), ∀ i j k, c.board x i j < Real.exp c.band * c.board x i k := by
    simp only [eventually_all]
    intro i j k
    refine (isOpen_lt (c.continuous_board ..)
      (continuous_const.mul (c.continuous_board ..))).mem_nhds ?_
    rw [Set.mem_ofPred_eq, Pi.mul_apply, board_zero, board_zero]
    exact lt_mul_of_one_lt_left (half_pos (h.pos _)) (Real.one_lt_exp_iff.mpr c.band_pos)
  have spr : ∀ᶠ x in 𝓝 (0, w), ∀ i i' j k, c.board x i j < p * c.board x i' k := by
    simp only [eventually_all]
    intro i i' j k
    refine (isOpen_lt (c.continuous_board ..)
      (continuous_const.mul (c.continuous_board ..))).mem_nhds ?_
    rw [Set.mem_ofPred_eq, Pi.mul_apply, board_zero, board_zero]
    linarith [h.spread i i']
  filter_upwards [pay, pos, pw, band, spr] with _ a d e f g
  exact ⟨a, d, e, f, g⟩

private lemma Welcome.realize {δ} (h : c.Welcome p l (δ, w)) (p0 : 0 < p) (δp : 0 < δ)
    (y : c.Aux → ℝ) (yp : ∀ i, 0 < y i)
    (small : ∀ i, y i + w (.inr i) < Real.exp c.auxCap.1 * y i) :
    c.Witnesses p l w (c.splay δ w y) := by
  have aux i (j : Fin 2) : 0 < y i + w (.inr i) * j.val :=
    add_pos_of_pos_of_nonneg (yp _) (mul_nonneg (h.pay _).le (Nat.cast_nonneg _))
  have lw (i j) : c.time (c.splay δ w y) (.inl i) j = Real.log (c.board (δ, w) i j) :=
    rfl
  have lt (i j i' j') (b : ℝ) (pos : 0 < b)
      (hi : c.board (δ, w) i j < b * c.board (δ, w) i' j') :
      c.time (c.splay δ w y) (.inl i) j - c.time (c.splay δ w y) (.inl i') j' < Real.log b := by
    have e := Real.log_lt_log (h.pos ..) hi
    rw [Real.log_mul pos.ne' (h.pos ..).ne'] at e
    rw [lw, lw]
    linarith
  have M (i) : StrictMono (c.time (c.splay δ w y) i) := by
    intro j k jk
    cases i with
    | inl i =>
      rw [lw, lw]
      refine Real.log_lt_log (h.pos ..) ?_
      refine mul_lt_mul_of_pos_left ?_ (h.pay _)
      have u : (j.val : ℝ) < k.val := by exact_mod_cast jk
      have v : (k.rev.val : ℝ) < j.rev.val := by exact_mod_cast Fin.rev_lt_rev.mpr jk
      unfold tooth
      apply div_lt_div_of_pos_right _ (by norm_num)
      exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) δp) _
    | inr i =>
      simp only [time, splay]
      exact Real.log_lt_log (aux i j)
        (add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast jk) (h.pay _)) _)
  refine ⟨⟨⟨M, fun i j k ↦ ?_, fun i ↦ ?_⟩, ?_⟩,
    fun i j i' j' ↦ lt i j i' j' _ (by exact_mod_cast p0) (h.spread ..), ?_⟩
  · simpa only [Real.log_exp] using lt i j i k _ (Real.exp_pos _) (h.band ..)
  · have wp : 0 < w (.inr i) := h.pay _
    have e := Real.log_lt_log (add_pos (yp _) wp) (small _)
    rw [Real.log_mul (Real.exp_pos _).ne' (yp _).ne', Real.log_exp] at e
    simpa [time, splay] using sub_lt_iff_lt_add.mpr e
  · refine h.pairwise.imp ?_
    intro i i' r j k
    rw [lw, lw]
    exact Real.log_lt_log (h.pos ..) (r j k)
  · ext i
    cases i with
    | inl i =>
      have e (j) : c.len (c.splay δ w y) ⟨.inl i, j⟩ = c.board (δ, w) i j :=
        Real.exp_log (h.pos ..)
      rw [span_inl, onset, onsetIdx, e, e]
      simp only [board, tooth, Fin.rev_rev]
      ring
    | inr i =>
      rw [span_inr]
      simp only [len, splay]
      rw [Real.exp_log (aux i 1),
        Real.exp_log (aux i 0)]
      simp

lemma PitchRange.splay [Finite Leg] (h : c.PitchRange p l w) (p0 : 0 < p)
    (y : c.Aux → ℝ) (yp : ∀ i, 0 < y i)
    (small : ∀ i, y i + w (.inr i) < Real.exp c.auxCap.1 * y i) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), c.Witnesses p l w (c.splay δ w y) := by
  have h1 : ∀ᶠ δ in 𝓝 (0:ℝ), c.Welcome p l (δ, w) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.welcome
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ g positive
  exact g.realize p0 positive y yp small

variable (c)

/-- Uniform choice: aux onset length equal to twice wanted aux price. -/
def fan (δ : ℝ) (w : c.Panel → ℝ) : c.Color :=
  c.splay δ w fun i ↦ 2 * w (.inr i)

structure Implements (p : ℕ) (l : List Leg) (δ : ℝ) (w : c.Panel → ℝ) : Prop
    extends c.Witnesses p l w (c.fan δ w) where
  continuous : ContinuousAt (c.fan δ) w

variable {c}

private lemma Welcome.implements {δ} (h : c.Welcome p l (δ, w)) (p0 : 0 < p) (δp : 0 < δ) :
    c.Implements p l δ w := by
  have pos (i) : 0 < w i := h.pay _
  have exp : 2 ≤ Real.exp c.auxCap.1 := by
    linarith [Real.add_one_le_exp c.auxCap.1, c.auxCap.2]
  refine ⟨h.realize p0 δp _ (fun i ↦ by linarith [pos (.inr i)]) ?_, ?_⟩
  · intro i
    nlinarith [pos (.inr i)]
  · rw [continuousAt_pi]
    rintro ⟨i|i, j⟩
    · simp only [fan, splay]
      exact ContinuousAt.log ((continuous_apply _).continuousAt.mul continuousAt_const)
        (h.pos i j).ne'
    · simp only [fan, splay]
      refine ContinuousAt.log (by fun_prop) ?_
      have wp := pos (.inr i)
      exact (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) wp)
        (mul_nonneg wp.le (Nat.cast_nonneg _))).ne'

/-- Uniform realization on a compact set of prices.

One can take `δ = 1/R` for all sufficiently large integers `R` here
(and finitely many such instances together). -/
theorem split_of_compact [Finite Leg] {K : Set (c.Panel → ℝ)} (p0 : 0 < p)
    (h : IsCompact K) (fits : ∀ w ∈ K, c.PitchRange p l w) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ K, c.Implements p l δ w := by
  have h1 : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ w ∈ K, c.Welcome p l (δ, w) :=
    h.eventually_forall_of_forall_eventually fun w hw ↦ (fits w hw).welcome
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ good pos w hw
  exact (good w hw).implements p0 pos

/-- Loose raw bounds, even if not Basic/Strict (no aux interval, no band).
Leg width as specified by our hardware: sum of exp times at onset and reverse.
Thus the compact realization even reaches these effective prices. -/
theorem pitch_span (p0 : 0 < p) {t : c.Color}
    (order : l.Pairwise (c.Before t)) (spr : c.Spread (Real.log p) t)
    (aux : ∀ i, t ⟨.inr i, (0:Fin 2)⟩ < t ⟨.inr i, (1:Fin 2)⟩) :
    c.PitchRange p l (c.span (c.len t)) where
  pos i := by
    cases i with
    | inl i =>
      rw [span_inl]
      exact add_pos (Real.exp_pos _) (Real.exp_pos _)
    | inr i =>
      rw [span_inr]
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (aux i))
  pairwise := by
    refine order.imp ?_
    intro i i' hi
    rw [span_inl, span_inl, onset, onset]
    exact add_lt_add (Real.exp_lt_exp.mpr (hi ..)) (Real.exp_lt_exp.mpr (hi ..))
  spread i i' := by
    have h (j k) : Real.exp (t ⟨.inl i, j⟩) < p * Real.exp (t ⟨.inl i', k⟩) := by
      have z := Real.exp_lt_exp.mpr (sub_lt_iff_lt_add.mp (spr i j i' k))
      rwa [Real.exp_add, Real.exp_log (by exact_mod_cast p0)] at z
    rw [span_inl, span_inl, onset, onset, mul_add]
    exact add_lt_add (h ..) (h ..)

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
