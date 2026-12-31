module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ChipCore

/-!
# Profile calculus on a chip

`Valid` helpers; vertical changes of window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open MT EN Analysis.Langlands.Square Set MeasureTheory Filter
open Arrows.Scene.Windows
open scoped Ac

variable {p : ℕ} {s a b h t : ℝ} {f g : Image}

theorem narrow_shell (p : ℕ) (s) : Narrow (Real.log p) (shell p s) :=
  ⟨_, Ico_subset_Icc_self⟩

theorem measurableSet_shell (p : ℕ) (s) : MeasurableSet (shell p s) :=
  measurableSet_Ico

theorem valid_of (hm : AEMeasurable f rays)
    (hn : ∀ᵐ x ∂rays, 0 ≤ f x) (ht : TopLE f (max 0 h))
    (hb : InBand f (shell p s)) : Valid p s h f := by
  refine ⟨mask_of_memLp (narrow_shell p s) ?_ hn hb, ht⟩
  refine memLp_top_of_bound hm.aestronglyMeasurable (max 0 h) ?_
  filter_upwards [hn, ht] with x hx hx'
  rwa [Real.norm_of_nonneg hx]

theorem Valid.congr (hf : Valid p s h f) (e : f =ᵐ[rays] g) : Valid p s h g :=
  valid_of (hf.reg.aestronglyMeasurable.aemeasurable.congr e)
    ((hf.nonneg.and e).mono fun _ t => t.1.trans_eq t.2)
    ((hf.top.and e).mono fun _ t => t.2.ge.trans t.1)
    (hf.band.transfer (e.mono fun _ eq z => eq.symm.trans z))

theorem Valid.aemeasurable (hf : Valid p s h f) : AEMeasurable f rays :=
  hf.reg.aestronglyMeasurable.aemeasurable

theorem Valid.mono (hf : Valid p s a f) (hab : a ≤ b) : Valid p s b f :=
  ⟨hf.toMask, hf.top.mono fun _ t => t.trans (max_le_max le_rfl hab)⟩

theorem Valid.of_le (hf : Valid p s h f) (hm : AEMeasurable g rays)
    (hn : ∀ᵐ x ∂rays, 0 ≤ g x) (he : g ≤ᵐ[rays] f) :
    Valid p s h g :=
  ⟨hf.toMask.of_le hm hn he, (he.and hf.top).mono fun _ t => t.1.trans t.2⟩

theorem valid_zero (p s h) : Valid p s h 0 :=
  ⟨mask_zero _, Eventually.of_forall fun _ => le_max_left ..⟩

theorem Valid.inf_left (hf : Valid p s h f) (hg : Valid p s b g) :
    Valid p s h (f ⊓ g) :=
  hf.of_le (hf.aemeasurable.inf hg.aemeasurable)
    ((hf.nonneg.and hg.nonneg).mono fun _ t => le_inf t.1 t.2)
    (Eventually.of_forall fun _ => inf_le_left)

theorem Valid.inf (hf : Valid p s h f) (hg : Valid p s h g) :
    Valid p s h (f ⊓ g) :=
  hf.inf_left hg

theorem Valid.sup (hf : Valid p s h f) (hg : Valid p s h g) :
    Valid p s h (f ⊔ g) :=
  ⟨hf.toMask.sup hg.toMask, (hf.top.and hg.top).mono fun _ t => sup_le t.1 t.2⟩

theorem Valid.indicator (hf : Valid p s h f) {A : Set Xi} (hA : MeasurableSet A) :
    Valid p s h (A.indicator f) := by
  refine ⟨hf.toMask.indicator hA, ?_⟩
  filter_upwards [hf.top] with x hx
  by_cases e : x ∈ A <;> simp [e,hx]

theorem Valid.zero_of_notMem (hf : Valid p s h f) :
    ∀ᵐ x ∂rays, x.2 ∉ shell p s → f x = 0 :=
  hf.band.mono fun _ t hx => not_ne_iff.mp (mt t hx)

theorem flat_apply {x : Xi} (h : ℝ) (hx : x.2 ∈ shell p s) :
    flat p s h x = max 0 h :=
  by simp [flat, hx]

theorem flat_outside {x : Xi} (h : ℝ) (hx : x.2 ∉ shell p s) :
    flat p s h x = 0 :=
  by simp [flat, hx]

theorem valid_flat (p s h) : Valid p s h (flat p s h) := by
  refine valid_of ?_ (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact aemeasurable_const.indicator ((measurableSet_shell p s).preimage measurable_snd)
  · by_cases hx : x.2 ∈ shell p s <;> simp [flat, hx]
  · by_cases hx : x.2 ∈ shell p s <;> simp [flat, hx]
  · contrapose!; exact flat_outside h

theorem Valid.le_flat (hf : Valid p s h f) : f ≤ᵐ[rays] flat p s h := by
  filter_upwards [hf.top, hf.zero_of_notMem] with x hx he
  by_cases e : x.2 ∈ shell p s
  · rwa [flat_apply h e]
  · rw [flat_outside h e, he e]

theorem Valid.peel (hf : Valid p s a f) (st : Step a b t) :
    Valid p s b (peel t f) := by
  refine valid_of ((hf.aemeasurable.sub aemeasurable_const).sup aemeasurable_const)
    (Eventually.of_forall fun _ => le_max_right ..) ?_ ?_
  · exact hf.top.mono fun _ hx =>
      max_le (sub_le_iff_le_add.mpr (hx.trans st.le)) (le_max_left ..)
  · refine hf.band.transfer (Eventually.of_forall fun x hx => ?_)
    simp [MT.peel, hx, st.nonneg]

theorem Valid.peel_zero (hf : Valid p s h f) : MT.peel 0 f =ᵐ[rays] f :=
  hf.nonneg.mono fun x hx => by simp [MT.peel, hx]

theorem Valid.fade (hf : Valid p s h f) (ht : 0 ≤ t) :
    Valid p s h (fade t f) :=
  hf.of_le ((hf.aemeasurable.sub (aemeasurable_const.div continuous_radius.measurable.aemeasurable)).sup
    aemeasurable_const) (Eventually.of_forall fun _ => le_max_right ..)
    (hf.nonneg.mono fun x hx => max_le (sub_le_self _ (div_nonneg ht (radius_pos x).le)) hx)

variable [Fact p.Prime] {m : Mode}

theorem Valid.spend (hf : Valid p s h f) (ht : 0 ≤ t) :
    Valid p s h (spend m p t f) := by
  cases m with
  | base => exact hf.fade (mul_nonneg ht (Real.log_nonneg
      (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)))
  | zoom =>
    by_cases e : t = 0
    · simpa [MT.spend, e]
    · simpa [MT.spend, e] using valid_zero p s h

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
variable (C : WChip G p m s)
variable (T : Type) [Finite T] [AddCommGroup T] [PPow p T]
local notation "W" => G.socket.W

theorem rise_val (h : a ≤ b) (hf : Valid p s a f) :
    (W).drop a b 0 (C.val T a f) = C.val T b f :=
  (C.drop_val T (.rise h) hf).trans (C.val_congr T (hf.peel (.rise h)) (hf.mono h) hf.peel_zero)

theorem read_rise (h : a ≤ b) (hf : Valid p s a f) :
    (W).read b (C.val T b f) = (W).read a (C.val T a f) := by
  rw [← C.rise_val T h hf, read_drop _ (.rise h), neg_zero, shift_zero]
  exact sup_eq_left.mpr (read_nonneg ..)

theorem trim_val_zero (h : a ≤ b) (hf : Valid p s b f) :
    (W).trim a b 0 (C.val T b f) = C.val T a (flat p s a ⊓ f) := by
  apply read_injective
  rw [read_trim _ (.rise h), shift_zero,
    ← C.read_rise T h ((valid_flat p s a).inf_left hf),
    C.val_inf T ((valid_flat p s a).mono h) hf, read_inf,
    C.read_rise T h (valid_flat ..), C.val_flat, read_top, inf_comm]

theorem trim_val_zero_of_valid (h : a ≤ b) (hf : Valid p s a f) :
    (W).trim a b 0 (C.val T b f) = C.val T a f :=
  (C.trim_val_zero T h (hf.mono h)).trans
    (C.val_congr T ((valid_flat ..).inf hf) hf (hf.le_flat.mono fun _ hx => inf_eq_right.mpr hx))

theorem read_eq (ha : Valid p s a f) (hb : Valid p s b f) :
    (W).read a (C.val T a f) = (W).read b (C.val T b f) :=
  (le_total a b).elim (fun h => (C.read_rise T h ha).symm) (fun h => C.read_rise T h hb)

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
