module

public import OAI.NumberTheory.Langlands.PrismSandwich
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.PairInd

/-!
# Identity prisms and variants

If X is identified with a space of flags, this gives a prism
sending those flags back to X. This applies e.g. to X = Score2,
or a general BT cone via recognition. Completeness is not
needed; it's enough that scaled indicators are covered.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L]

lemma Score.ge_scale_ind {w : ℝ} (hw : 0 < w) (u : L) (t : ℝ) :
    ((Score.ind u).scale w).ge t =
      if t ≤ 0 then ⊤ else if t ≤ w then u else ⊥ := by
  rw [Score.ge_scale _ hw, Score.ge_ind]
  simp only [div_le_iff₀ hw, zero_mul, one_mul]

lemma Score.range_scale_ind {w : ℝ} (hw : 0 < w) (u : L) :
    ((Score.ind u).scale w).InRange 0 w := by
  constructor
  · intro t
    rw [ge_scale_ind hw, ge_constant]
    split <;> simp
  · intro t
    rw [ge_scale_ind hw, ge_constant]
    by_cases ht : t ≤ w
    · simp [ht]
    · simp [ht, show ¬t ≤ 0 from fun h => ht (h.trans hw.le)]

variable [Ranked L] [CutOK L]
  {X : Type*} [Lattice X] [Ranked X] [BT X]

structure IsScoreChart (o : X) (e : X → Score L) : Prop where
  le_iff {x y} : e x ≤ e y ↔ x ≤ y
  map_base : e o = 0
  map_shift (x t) : e (shift x t) = (e x).addConst t
  map_sup (x y) : e (x ⊔ y) = e x ⊔ e y
  map_inf (x y) : e (x ⊓ y) = e x ⊓ e y
  mass : BT.mass X = rk (⊤ : L)
  mean (x) : (e x).mean = rk x - rk o
  covers (w : PosReal) (u : L) : ∃ x, e x = (Score.ind u).scale w

namespace IsScoreChart

variable {o : X} {e : X → Score L} (h : IsScoreChart o e)
include h

lemma injective : Function.Injective e :=
  fun _ _ k => le_antisymm (h.le_iff.mp k.le) (h.le_iff.mp k.ge)

lemma map_scalar (t : ℝ) : e (shift o t) = .constant t := by
  rw [h.map_shift, h.map_base]
  ext
  simp only [Score.ge_addConst, Score.zero_def, Score.ge_constant, sub_nonpos]

lemma exists_rect (w : PosReal) (u : L) :
    ∃ r : BTWin o w, e r.val.val = (Score.ind u).scale w := by
  obtain ⟨x, hx⟩ := h.covers w u
  refine ⟨⟨⟨x, ?_, ?_⟩⟩, hx⟩
  · rw [← h.le_iff, h.map_base, hx]
    exact (Score.range_scale_ind w.property u).1
  · rw [← h.le_iff, h.map_scalar, hx]
    exact (Score.range_scale_ind w.property u).2


private lemma map_layer {w v : PosReal} {a : ℝ} (fit : Fits w a v)
    (u : L) (x : BTWin o w) (hx : e x.val.val = (Score.ind u).scale w) :
    e (BTWin.layer a v x).val.val = (Score.ind u).scale v := by
  rw [BTWin.layer, BTWin.val_val_clip, h.map_sup, h.map_inf, h.map_scalar,
    h.map_base, h.map_shift, hx]
  ext t
  rw [Score.ge_sup, Score.ge_inf, Score.ge_addConst, Score.ge_scale_ind w.property,
    Score.ge_scale_ind v.property, Score.zero_def, Score.ge_constant, Score.ge_constant]
  rcases le_or_gt t 0 with k|k
  · simp [k]
  rcases le_or_gt t v with k'|k'
  · have lo : 0 < t - -a := by linarith [fit.nonneg]
    have hi : t - -a ≤ w := by linarith [fit.end_le]
    simp [lo.not_ge, hi, k.not_ge, k', -sub_neg_eq_add]
  · simp [k.not_ge, k'.not_ge]

lemma exists_prism :
    ∃ R : Prism L o, ∀ w u, e (R.rect w u).val.val = (Score.ind u).scale w := by
  choose r hr using h.exists_rect
  refine ⟨⟨r, ?_, ?_, ?_, h.mass⟩, hr⟩
  · intro w u v huv
    rw [BTWin.le_def, ← h.le_iff, hr, hr]
    intro t
    rw [Score.ge_scale_ind w.property, Score.ge_scale_ind w.property]
    split_ifs
    exacts [le_rfl, huv, le_rfl]
  · intro w u
    apply mul_left_cancel₀ w.property.ne'
    rw [BTWin.len_eq, ← h.mean, hr, Score.mean_scale _ w.property.le, Score.mean_ind]
  · intro w a v fit u
    apply BTWin.ext
    apply h.injective
    rw [h.map_layer fit u _ (hr _ _), hr]

def prism : Prism L o := h.exists_prism.choose

lemma map_rect (w : PosReal) (u : L) :
    e (h.prism.rect w u).val.val = (Score.ind u).scale w :=
  h.exists_prism.choose_spec w u

lemma ge_map_strip {s t : ℝ} (hst : s < t) (u : L) (r : ℝ) :
    (e (h.prism.strip s t u)).ge r =
      if r ≤ s then ⊤ else if r ≤ t then u else ⊥ := by
  rw [Prism.strip_of_pos _ hst, h.map_shift, h.map_rect, Score.ge_addConst,
    Score.ge_scale_ind (sub_pos.mpr hst)]
  simp only [sub_nonpos, sub_le_sub_iff_right]

lemma sandwich (x : X) : h.prism.Sandwich (e x) x := by
  constructor
  · intro s t hst
    rw [← h.le_iff, h.map_sup, h.map_scalar]
    intro r
    rw [h.ge_map_strip hst, Score.ge_sup, Score.ge_constant]
    split_ifs with _ k
    · exact le_sup_right
    · exact ((e x).ge_antitone k).trans le_sup_left
    · exact bot_le
  · intro s t hst
    rw [← h.le_iff, h.map_inf, h.map_sup, h.map_scalar, h.map_scalar]
    intro r
    rw [h.ge_map_strip hst, Score.ge_inf, Score.ge_sup, Score.ge_constant,
      Score.ge_constant]
    by_cases k : r ≤ s
    · simp [k]
    rw [ite_eq_right k, ite_eq_right k, sup_bot_eq]
    split
    · exact inf_le_left.trans ((e x).ge_le_gt (lt_of_not_ge k))
    · exact inf_le_right

end OAI.NumberTheory.Langlands.IsScoreChart
