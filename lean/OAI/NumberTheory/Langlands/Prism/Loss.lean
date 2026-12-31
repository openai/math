module

public import OAI.NumberTheory.Langlands.Prism.Overlap
public import OAI.NumberTheory.Langlands.Union
import Mathlib.Tactic.Linarith

/-!
# Addition loss

The finite-window loss is `R.deficit w x`, for a tuple of cuts `x`. Taking
the limit as the window widens gives `R.loss x`, used when deficits are bounded
(`R.FiniteLoss x`). Usually also `x` is a finite independent tuple.

This is P8 “Winding a slot around an Artin symbol”, and P9's loss quantity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Combinatorics.Langlands Langlands

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)
  {ι : Type*}

/-- Sum after specialization. -/
def added (w : PosReal) (x : ι → L) : BTWin o w := ⨆ i, R.rect w (x i)

/-- Deficit in length: specialize-before-adding versus add-before-specializing. -/
def deficit (w : PosReal) (x : ι → L) : ℝ :=
  w * (rk (⨆ i, x i) - rk (R.added w x))

def loss (x : ι → L) : ℝ := ⨆ w, R.deficit w x

def FiniteLoss (x : ι → L) : Prop :=
  BddAbove (Set.range fun w => R.deficit w x)

/-- The pieces are independent and deficits are bounded. -/
structure Proper (x : ι → L) : Prop where
  indep : iSupIndep x
  finiteLoss : R.FiniteLoss x

lemma rect_le_added (w : PosReal) (x : ι → L) (i : ι) :
    R.rect w (x i) ≤ R.added w x :=
  le_iSup (fun j => R.rect w (x j)) i

lemma added_le (w : PosReal) (x : ι → L) : R.added w x ≤ R.rect w (⨆ i, x i) :=
  iSup_le fun i => R.rect_mono w (le_iSup x i)

lemma added_mono (w : PosReal) : Monotone (R.added w (ι := ι)) :=
  fun _ _ h => iSup_mono fun i => R.rect_mono w (h i)

lemma deficit_nonneg (w : PosReal) (x : ι → L) : 0 ≤ R.deficit w x :=
  mul_nonneg w.property.le (sub_nonneg.mpr ((rk_mono (R.added_le w x)).trans_eq (R.rk_rect ..)))

lemma deficit_zero_iff (w : PosReal) (x : ι → L) :
    R.deficit w x = 0 ↔ R.added w x = R.rect w (⨆ i, x i) := by
  rw [deficit, mul_eq_zero_iff_left w.property.ne', sub_eq_zero, ← R.rk_rect w (⨆ i, x i)]
  exact ⟨fun h => eq_of_le_of_rk_ge (R.added_le w x) h.le, fun h => by rw [h]⟩

lemma added_le_layer {v w : PosReal} {a : ℝ} (hf : Fits w a v) (x : ι → L) :
    R.added v x ≤ BTWin.layer a v (R.added w x) := by
  apply iSup_le
  intro i
  rw [← R.layer_rect hf]
  exact BTWin.layer_mono' _ _ (R.rect_le_added w x i)

lemma suffix_added {v w : PosReal} {a : ℝ} (ha : 0 ≤ a) (h : a + v.val = w) (x : ι → L) :
    BTWin.layer a v (R.added w x) = R.added v x := by
  rw [added, BTWin.layer_ending_iSup ha h]
  exact iSup_congr fun _ => R.layer_rect ⟨ha, h.le⟩ _

lemma prefix_added_deficit {u v w : PosReal} (h : u.val + v.val = w) (x : ι → L) :
    u.val * (rk (⨆ i, x i) - rk (BTWin.layer 0 u (R.added w x))) =
      R.deficit w x - R.deficit v x := by
  rw [deficit, deficit, mul_sub w.val, BTWin.len_split h,
    R.suffix_added u.property.le h, ← h]
  ring

lemma deficit_mono (x : ι → L) : Monotone (fun w => R.deficit w x) := by
  intro v w h
  have hf : Fits w (w.val - v.val) v :=
    ⟨sub_nonneg.mpr h, le_of_eq (sub_add_cancel ..)⟩
  have hlen := BTWin.layer_len_bound hf (R.added_le w x)
  rwa [R.suffix_added hf.nonneg (sub_add_cancel ..), R.layer_rect hf, rk_rect, rk_rect] at hlen

variable {R} {x y : ι → L}

lemma finiteLoss_of_bound {c : ℝ} (h : ∀ w, R.deficit w x ≤ c) : R.FiniteLoss x :=
  ⟨c, Set.forall_mem_range.mpr h⟩

lemma loss_le {c : ℝ} (h : ∀ w, R.deficit w x ≤ c) : R.loss x ≤ c :=
  ciSup_le h

lemma FiniteLoss.deficit_le (hx : R.FiniteLoss x) (w : PosReal) :
    R.deficit w x ≤ R.loss x := le_ciSup hx w

lemma FiniteLoss.tendsto (hx : R.FiniteLoss x) :
    Tendsto (fun w => R.deficit w x) atTop (𝓝 (R.loss x)) :=
  tendsto_atTop_ciSup (R.deficit_mono x) hx

lemma FiniteLoss.loss_nonneg (hx : R.FiniteLoss x) : 0 ≤ R.loss x :=
  (R.deficit_nonneg 1 x).trans (hx.deficit_le 1)

lemma Proper.deficit_le (hx : R.Proper x) (w : PosReal) :
    R.deficit w x ≤ R.loss x := hx.finiteLoss.deficit_le w

lemma Proper.tendsto (hx : R.Proper x) :
    Tendsto (fun w => R.deficit w x) atTop (𝓝 (R.loss x)) := hx.finiteLoss.tendsto

lemma Proper.loss_nonneg (hx : R.Proper x) : 0 ≤ R.loss x := hx.finiteLoss.loss_nonneg

variable (R) [CutOK L]

@[simp] lemma deficit_bot (w : PosReal) : R.deficit w (⊥ : ι → L) = 0 := by
  refine le_antisymm ?_ (R.deficit_nonneg ..)
  unfold deficit
  refine mul_nonpos_of_nonneg_of_nonpos w.property.le ?_
  simpa using rk_nonneg (R.added w (⊥ : ι → L))

lemma proper_bot : R.Proper (⊥ : ι → L) :=
  ⟨fun _ => disjoint_bot_left, finiteLoss_of_bound (fun _ => (R.deficit_bot _).le)⟩

@[simp] lemma loss_bot : R.loss (⊥ : ι → L) = 0 := by simp [loss]

lemma deficit_le_of_le [Finite ι] (w : PosReal) (hy : iSupIndep y) (h : x ≤ y) :
    R.deficit w x ≤ R.deficit w y := by
  cases nonempty_fintype ι
  unfold deficit
  apply mul_le_mul_of_nonneg_left _ w.property.le
  suffices rk (R.added w y) - rk (R.added w x) ≤ rk (⨆ i, y i) - rk (⨆ i, x i) by
    linarith only [this]
  exact (sub_rk_le_gap ..).trans ((gap_iSup _ _).trans (by
    rw [hy.rk_iSup, (hy.mono h).rk_iSup, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [gap, inf_eq_right.mpr (R.rect_mono w (h i)), rk_rect, rk_rect]))

variable {R} [Finite ι]

lemma Proper.mono (hy : R.Proper y) (h : x ≤ y) : R.Proper x :=
  ⟨hy.indep.mono h, finiteLoss_of_bound fun w =>
    (R.deficit_le_of_le w hy.indep h).trans (hy.deficit_le w)⟩

lemma Proper.loss_le_loss (hy : R.Proper y) (h : x ≤ y) : R.loss x ≤ R.loss y :=
  loss_le fun w => (R.deficit_le_of_le w hy.indep h).trans (hy.deficit_le w)

end OAI.NumberTheory.Langlands.Prism
