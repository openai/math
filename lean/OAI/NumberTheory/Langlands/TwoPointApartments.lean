module

public import OAI.Geometry.Langlands.RelativeDisplacement
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.BTDual
import OAI.Probability.Langlands.Call

/-!
# Two-point apartments: realization

Shortcut: lower cones force one-point stochastic dominance, by comparing
gap increments between strikes at/below the tip. The expectation bound and
its dual force upper/lower constructions to coincide with the expected rank.
-/

noncomputable section

open MeasureTheory Set OrderDual
namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] (x y : X)

public theorem Ramp.memLp_displacement (f : Ramp) :
    MemLp f 2 (displacement x y) := by
  apply ((Geometry.Langlands.memLp_displacement x y).norm.add (memLp_const |f 0|)).mono'
    f.continuous.aestronglyMeasurable
  exact .of_forall (fun t => by simpa using f.abs_le t)

public theorem Ramp.integrable_displacement (f : Ramp) :
    Integrable f (displacement x y) :=
  (f.memLp_displacement ..).integrable (by norm_num)

@[simp] public theorem displacement_toDual :
    displacement (toDual x) (toDual y) = displacement y x := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro s
  rw [callPayoff_displacement, shift_toDual, gap_toDual, gap_shift_left, neg_neg]

namespace BT

open Probability.Langlands

omit [BT X] in
private theorem gap_step {a b w z : X} (h : a ≤ b) (hz : b ⊓ w ≤ z) :
    gap z b - gap z a ≤ gap w b - gap w a := by
  have hm := gap_sup_add_gap_inf (b ⊓ w) z b a
  rw [sup_eq_right.mpr hz, sup_eq_left.mpr h, inf_eq_left.mpr hz, inf_eq_right.mpr h] at hm
  calc
    _ ≤ gap (b ⊓ w) b - gap (b ⊓ w) a := by linarith
    _ = _ := by
      unfold gap
      rw [inf_comm b w, inf_assoc, inf_assoc, inf_idem, inf_eq_right.mpr h]
      ring

/-- One lower cone bounds a tail. -/
public theorem tail_le_of_inf {z : X} {s u t : ℝ}
    (hz : shift x u ⊓ shift y (u - s) ≤ z) (ht : t < u) :
    (displacement x y).real (Ici s) ≤ (displacement x z).real (Ioi t) := by
  have h₁ := (callSecants_callPayoff (integrable_displacement x z) ht).1
  have hs : t - (u - s) < s := by linarith
  have h₂ := (callSecants_callPayoff (integrable_displacement x y)).upper_closed hs
  have h₃ := gap_step (shift_mono_right x ht.le) hz
  rw [gap_shift_left, gap_shift_left, shift_shift, shift_shift, ← sub_eq_add_neg,
    ← sub_eq_add_neg, sub_sub_cancel] at h₃
  simp only [callPayoff_displacement] at h₁ h₂
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
  linear_combination h₁ + h₃ + h₂

variable (f : Ramp)

private theorem rank_lb {z : X} (hz : ∀ s, shift x (f s) ⊓ shift y (f s - s) ≤ z) :
    rk x + ∫ t, f t ∂(displacement x y) ≤ rk z := by
  have hf := f.continuous.measurable
  rw [← le_sub_iff_add_le', ← integral_displacement x z, ← integral_id_map hf.aemeasurable]
  apply integral_id_le_of_real_Ioi_le
    ((integrable_id_map hf.aemeasurable).mpr (f.integrable_displacement ..))
    (integrable_displacement ..)
  · rw [Measure.real, Measure.map_apply hf MeasurableSet.univ, preimage_univ, ← Measure.real,
      displacement_univ, displacement_univ]
  intro t
  rw [Measure.real, Measure.real, ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (measure_ne_top _ _), Measure.map_apply hf measurableSet_Ioi,
    (measurableSet_Ioi.preimage hf).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  rcases K.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨s, hs, hm⟩ := hc.exists_isLeast h
  apply (measure_mono (show K ⊆ Ici s from fun _ ht => hm ht)).trans
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tail_le_of_inf x y (hz s) (hK hs))

private theorem rank_ub {z : X} (hz : ∀ s, z ≤ shift x (f s) ⊔ shift y (f s - s)) :
    rk z ≤ rk x + ∫ t, f t ∂(displacement x y) := by
  let g : Ramp := ⟨fun t => t - f t, fun a b => by
    rcases le_total b a with h | h
    · apply le_trans _ (le_max_left ..)
      linarith [f.monotone h]
    · apply le_trans _ (le_max_right ..)
      linarith [f.sub_le h]⟩
  have hd (s : ℝ) :
      shift (toDual y) (g s) ⊓ shift (toDual x) (g s - s) ≤ toDual z := by
    rw [shift_toDual, shift_toDual, show g s = s - f s from rfl, neg_sub, neg_sub, sub_sub_cancel,
      inf_comm]
    exact hz s
  have hb := rank_lb _ _ g hd
  rw [rk_toDual, rk_toDual, displacement_toDual, show ⇑g = fun t => t - f t from rfl,
    integral_sub (f := fun t => t) (integrable_displacement ..) (f.integrable_displacement ..),
    integral_displacement] at hb
  linarith

private theorem inf_le_sup (s t : ℝ) :
    shift x (f s) ⊓ shift y (f s - s) ≤ shift x (f t) ⊔ shift y (f t - t) := by
  rcases le_total s t with h | h
  · exact inf_le_left.trans ((shift_mono_right x (f.monotone h)).trans le_sup_left)
  · exact inf_le_right.trans ((shift_mono_right y (show f s - s ≤ f t - t by
      linarith [f.sub_le h])).trans le_sup_right)

variable [RankCC X]

private theorem lub :
    IsLUB (range fun s => shift x (f s) ⊓ shift y (f s - s)) (apt x y f) := by
  let : Nonempty X := ⟨x⟩
  apply Classical.epsilon_spec
  apply Ranked.exists_isLUB _ (range_nonempty _)
  exact ⟨_, forall_mem_range.mpr (fun s => inf_le_sup x y f s 0)⟩

private theorem lo (s : ℝ) : shift x (f s) ⊓ shift y (f s - s) ≤ apt x y f :=
  (lub ..).1 (mem_range_self s)

private theorem hi (t : ℝ) : apt x y f ≤ shift x (f t) ⊔ shift y (f t - t) :=
  (lub ..).2 (forall_mem_range.mpr (fun s => inf_le_sup x y f s t))

private theorem rk_eq :
    rk (apt x y f) = rk x + ∫ t, f t ∂(displacement x y) :=
  le_antisymm (rank_ub _ _ _ (hi x y f)) (rank_lb _ _ _ (lo x y f))

private theorem glb :
    IsGLB (range fun s => shift x (f s) ⊔ shift y (f s - s)) (apt x y f) := by
  refine ⟨forall_mem_range.mpr (hi x y f), fun z hz => ?_⟩
  rw [← sup_eq_left]
  symm
  apply eq_of_le_of_rk_ge le_sup_left
  rw [rk_eq]
  exact rank_ub _ _ _ (fun s => sup_le (hi ..) (hz (mem_range_self s)))

private theorem apt_eq {z : X}
    (h₁ : ∀ s, shift x (f s) ⊓ shift y (f s - s) ≤ z)
    (h₂ : ∀ s, z ≤ shift x (f s) ⊔ shift y (f s - s)) : apt x y f = z :=
  le_antisymm ((lub ..).2 (forall_mem_range.mpr h₁)) ((glb ..).2 (forall_mem_range.mpr h₂))

private theorem apt_add' (t : ℝ) :
    apt x y (f.add t) = shift (apt x y f) t := by
  apply apt_eq
  · intro s
    simpa only [shift_inf, shift_shift, Ramp.add_apply, add_sub_right_comm (f s) t s] using
      shift_mono_left t (lo x y f s)
  · intro s
    simpa only [shift_sup, shift_shift, Ramp.add_apply, add_sub_right_comm (f s) t s] using
      shift_mono_left t (hi x y f s)

private theorem aptMono : Monotone (apt x y) :=
  fun _ _ h => (lub ..).2 (forall_mem_range.mpr (fun s => (inf_le_inf
    (shift_mono_right x (h s)) (shift_mono_right y (sub_le_sub_right (h s) s))).trans (lo ..)))

private theorem apt_sup' (g : Ramp) :
    apt x y (f ⊔ g) = apt x y f ⊔ apt x y g := by
  refine le_antisymm ((lub ..).2 ?_) (sup_le (aptMono _ _ le_sup_left) (aptMono _ _ le_sup_right))
  rintro _ ⟨s, rfl⟩
  simp only [Ramp.sup_apply]
  rcases max_choice (f s) (g s) with h | h
  · rw [h]; exact (lo ..).trans le_sup_left
  · rw [h]; exact (lo ..).trans le_sup_right

private theorem apt_inf' (g : Ramp) :
    apt x y (f ⊓ g) = apt x y f ⊓ apt x y g := by
  refine le_antisymm (le_inf (aptMono _ _ inf_le_left) (aptMono _ _ inf_le_right)) ((glb ..).2 ?_)
  rintro _ ⟨s, rfl⟩
  simp only [Ramp.inf_apply]
  rcases min_choice (f s) (g s) with h | h
  · rw [h]; exact inf_le_left.trans (hi ..)
  · rw [h]; exact inf_le_right.trans (hi ..)

variable (X) in
public theorem charted : Charted X where
  apt_zero _ _ := apt_eq _ _ _ (by simp) (by simp)
  apt_id _ _ := apt_eq _ _ _ (by simp) (by simp)
  apt_add x y f := apt_add' x y f
  apt_sup x y f := apt_sup' x y f
  apt_inf x y f := apt_inf' x y f
  rk_apt x y f := rk_eq x y f
  isLUB_apt x y f := lub x y f
  isGLB_apt x y f := glb x y f
  displacement_apt x y f g := by
    have hm : AEMeasurable (fun t => g t - f t) (displacement x y) :=
      (g.continuous.sub f.continuous).measurable.aemeasurable
    apply displacement_eq
    · exact (integrable_id_map hm).mpr
        ((g.integrable_displacement ..).sub (f.integrable_displacement ..))
    intro s
    rw [callPayoff_map hm, gap_eq, ← apt_add', ← apt_sup', rk_eq, rk_eq, add_sub_add_left_eq_sub,
      ← integral_sub (Ramp.integrable_displacement ..) (Ramp.integrable_displacement ..)]
    apply integral_congr_ae
    refine .of_forall (fun t => ?_)
    dsimp
    rw [← max_sub_sub_right, sub_self, sub_add_eq_sub_sub]

end BT
end OAI.NumberTheory.Langlands
