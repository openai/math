module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.BTWin.WindowEnds
import Mathlib.Tactic.Linarith

/-!
# Excess intersection in prism windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {L : Type*} [CompleteLattice L] [Ranked L] (R : Prism L o)

/-- Intersection length in the `w`-window in excess of the generic intersection. -/
def overlap (w : PosReal) (a b : L) : ℝ :=
  w * (rk (R.rect w a ⊓ R.rect w b) - rk (a ⊓ b))

/-- Limit of `overlap`. Intended under `Acute`. -/
def excess (a b : L) : ℝ := ⨆ w, R.overlap w a b

/-- Excess intersection bounded as the window widens. -/
def Acute (a b : L) : Prop :=
  BddAbove (Set.range fun w => R.overlap w a b)

lemma overlap_eq (w : PosReal) (a b : L) :
    R.overlap w a b = w * (rk (a ⊔ b) - rk (R.rect w a ⊔ R.rect w b)) := by
  unfold overlap
  congr 1
  have h := rk_sup_add_rk_inf (R.rect w a) (R.rect w b)
  rw [rk_rect, rk_rect] at h
  linarith only [h, rk_sup_add_rk_inf a b]

lemma overlap_nonneg (w : PosReal) (a b : L) : 0 ≤ R.overlap w a b := by
  rw [overlap, ← R.rk_rect w (a ⊓ b)]
  exact mul_nonneg w.property.le <| sub_nonneg.mpr <| rk_mono <|
    le_inf (R.rect_mono w inf_le_left) (R.rect_mono w inf_le_right)

lemma overlap_comm (w : PosReal) (a b : L) : R.overlap w a b = R.overlap w b a := by
  rw [overlap, overlap, inf_comm (R.rect w a), inf_comm a]

lemma overlap_mono [RankCC X] (a b : L) : Monotone (fun w => R.overlap w a b) := by
  intro v w h
  have hf : Fits w 0 v := Fits.start h
  have hm : R.rect w (a ⊓ b) ≤ R.rect w a ⊓ R.rect w b :=
    le_inf (R.rect_mono w inf_le_left) (R.rect_mono w inf_le_right)
  have hlen := BTWin.layer_len_bound hf hm
  rwa [BTWin.layer_zero_inf, R.layer_rect hf, R.layer_rect hf, R.layer_rect hf,
    rk_rect, rk_rect] at hlen

lemma excess_comm (a b : L) : R.excess a b = R.excess b a :=
  iSup_congr fun _ => R.overlap_comm ..

variable {R} {a b : L}

lemma Acute.symm (h : R.Acute a b) : R.Acute b a := by
  simpa only [Acute, R.overlap_comm _ a b] using h

lemma Acute.overlap_le (h : R.Acute a b) (w : PosReal) :
    R.overlap w a b ≤ R.excess a b :=
  le_ciSup h w

lemma Acute.tendsto [RankCC X] (h : R.Acute a b) :
    Tendsto (fun w => R.overlap w a b) atTop (𝓝 (R.excess a b)) :=
  tendsto_atTop_ciSup (R.overlap_mono a b) h

lemma overlap_zero_iff_inf (w : PosReal) :
    R.overlap w a b = 0 ↔ R.rect w (a ⊓ b) = R.rect w a ⊓ R.rect w b := by
  rw [overlap, mul_eq_zero_iff_left w.property.ne', sub_eq_zero,
    ← R.rk_rect w (a ⊓ b)]
  exact ⟨fun h => eq_of_le_of_rk_ge
    (le_inf (R.rect_mono w inf_le_left) (R.rect_mono w inf_le_right)) h.le,
    fun h => by rw [h]⟩

lemma overlap_zero_iff_sup (w : PosReal) :
    R.overlap w a b = 0 ↔ R.rect w (a ⊔ b) = R.rect w a ⊔ R.rect w b := by
  rw [R.overlap_eq, mul_eq_zero_iff_left w.property.ne', sub_eq_zero,
    ← R.rk_rect w (a ⊔ b)]
  exact ⟨fun h => (eq_of_le_of_rk_ge
    (sup_le (R.rect_mono w le_sup_left) (R.rect_mono w le_sup_right)) h.le).symm,
    fun h => by rw [h]⟩

lemma acute_of_bound {c : ℝ} (h : ∀ w, R.overlap w a b ≤ c) :
    R.Acute a b :=
  ⟨c, Set.forall_mem_range.mpr h⟩

lemma excess_le {c : ℝ} (h : ∀ w, R.overlap w a b ≤ c) :
    R.excess a b ≤ c := ciSup_le h

lemma Acute.excess_nonneg (h : R.Acute a b) : 0 ≤ R.excess a b :=
  (R.overlap_nonneg 1 a b).trans (h.overlap_le _)

end OAI.NumberTheory.Langlands.Prism
