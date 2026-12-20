module

public import OAI.NumberTheory.HeckeWeil.AR.Flags
public import OAI.NumberTheory.HeckeWeil.AR.ExtendedAPI
public import OAI.NumberTheory.HeckeWeil.AR.Rank
import OAI.NumberTheory.HeckeWeil.AR.Layers

/-!
# Canonical flags, first moment space

The `OAI.NumberTheory.HeckeWeil.AR` technology gives CAT(0) lattice geometry, on the finite-distance
component of **any** suitable extended length lattice. To realize flags over
an arbitrary rank lattice, we will apply this to the first-moment space,
where we can prove completeness in the weaker d₁ metric. We then pick out
exactly the desired filtrations as that component.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.AR.ELat
open scoped ENNReal

namespace OAI.NumberTheory.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

theorem measurable_tail {f : ℝ → L} (h : Antitone f) : Measurable (tailLen f) :=
  (len_mono.comp_antitone h).measurable.sub
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

theorem measurable_gap {f g : ℝ → L} (h : Antitone f) (k : Antitone g) :
    Measurable (fun t => gap (f t) (g t)) :=
  (len_mono.comp_antitone h).measurable.sub
    (len_mono.comp_antitone (h.inf k)).measurable

theorem measurable_dist {f g : ℝ → L} (h : Antitone f) (k : Antitone g) :
    Measurable (fun t => dist (f t) (g t)) := by
  simp_rw [dist_eq_d1, d1]; exact (measurable_gap h k).add (measurable_gap k h)

@[ext] structure First (L : Type u) [RankLat L] where
  atLevel : ℝ → L
  anti : Antitone atLevel
  left (t : ℝ) : ContinuousWithinAt atLevel (Iic t) t
  int : Integrable (tailLen atLevel) volume

namespace First

instance : CoeFun (First L) (fun _ => ℝ → L) := ⟨atLevel⟩

instance : Zero (First L) := ⟨{
  atLevel t := if t ≤ 0 then ⊤ else ⊥
  anti := by intro s t h; dsimp; split_ifs <;> first | exact le_top | exact bot_le | grind
  left t := by
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt t 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      simp [h, hs.trans h]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s (hs : 0 < s)
      simp [h.not_ge, hs.not_ge]
  int := by
    refine (integrable_zero _ _ _).congr (Eventually.of_forall fun t => ?_)
    simp only [tailLen]; split <;> simp
}⟩

theorem zero_apply (t : ℝ) : (0 : First L) t = if t ≤ 0 then ⊤ else ⊥ := rfl

theorem tail_abs (f : ℝ → L) (t : ℝ) :
    |tailLen f t| = dist (f t) ((0 : First L) t) := by
  rw [tailLen, zero_apply]
  split
  · rw [dist_top, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (len_le_total _))]
  · rw [dist_bot, sub_zero, abs_of_nonneg (len_nonneg _)]

instance : Lattice (First L) where
  __ := PartialOrder.lift atLevel (fun _ _ => First.ext)

  inf x y :=
    { atLevel := fun t => x t ⊓ y t
      anti := x.anti.inf y.anti
      left t := (x.left t).inf (y.left t)
      int :=
        (x.int.abs.add y.int.abs).mono'
          (measurable_tail (x.anti.inf y.anti)).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            simp only [Real.norm_eq_abs, tail_abs, Pi.add_apply]
            simpa using dist_inf_le (x t) (y t) ((0 : First L) t) ((0 : First L) t)) }

  sup x y :=
    { atLevel := fun t => x t ⊔ y t
      anti := x.anti.sup y.anti
      left t := (x.left t).sup (y.left t)
      int :=
        (x.int.abs.add y.int.abs).mono'
          (measurable_tail (x.anti.sup y.anti)).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            simp only [Real.norm_eq_abs, tail_abs, Pi.add_apply]
            simpa using dist_sup_le (x t) (y t) ((0 : First L) t) ((0 : First L) t)) }

  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k t := le_inf (h t) (k t)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k t := sup_le (h t) (k t)

def trace (x : First L) : ℝ := ∫ t, tailLen x t

@[simp] theorem trace_zero : trace (0 : First L) = 0 := by
  have : tailLen (0 : First L) = fun _ => 0 := by
    funext t; rw [tailLen, zero_apply]; split <;> simp
  simp [trace, this]

theorem shift_trace (x : First L) (s : ℝ) :
    Integrable (tailLen (fun t => x (t - s))) ∧
      (∫ t, tailLen (fun t => x (t - s)) t) = trace x + total L * s := by
  have e : tailLen (fun t => x (t - s)) =
      fun t => tailLen x (t - s) + Layers.ker (fun _ => total L) s t := by
    funext t
    simp only [tailLen, Layers.ker, sub_nonpos]
    ring
  obtain ⟨h,k⟩ := Layers.ker_integral (continuous_const (y := total L)) s
  rw [e]
  refine ⟨(x.int.comp_sub_right s).add h, ?_⟩
  rw [integral_add (x.int.comp_sub_right s) h, integral_sub_right_eq_self, k]
  simp [trace, mul_comm]

def slide (x : First L) (s : ℝ) : First L where
  atLevel t := x (t - s)
  anti := fun _ _ h => x.anti (by gcongr)
  left t :=
    (x.left (t-s)).comp (f := fun t => t - s) (s := Iic t) (continuousWithinAt_id.sub continuousWithinAt_const)
      (fun u h => show u - s ≤ t - s from sub_le_sub h le_rfl)
  int := (shift_trace x s).1

def penalty (x y : First L) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (gap (x t) (y t))

theorem trace_mono : Monotone (trace (L := L)) :=
  fun {x y} h => integral_mono x.int y.int fun t =>
    sub_le_sub (len_mono (h t)) le_rfl

theorem penalty_of_le {x y : First L} (h : x ≤ y) :
    penalty y x = ENNReal.ofReal (trace y - trace x) := by
  rw [trace, trace, ← integral_sub y.int x.int]
  have e (t) : tailLen y t - tailLen x t = gap (y t) (x t) := by
    rw [gap_of_ge (h t), tailLen, tailLen]; ring
  have hi : Integrable (fun t => tailLen y t - tailLen x t) := y.int.sub x.int
  rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun t => by dsimp; rw [e]; exact gap_nonneg ..)]
  simp_rw [penalty, e]

theorem penalty_zero {x y : First L} : penalty x y = 0 ↔ x ≤ y := by
  rw [penalty, lintegral_eq_zero_iff (measurable_gap x.anti y.anti).ennreal_ofReal]
  simp only [EventuallyEq, Pi.zero_apply, ENNReal.ofReal_eq_zero,
    show ∀ a b : L, gap a b ≤ 0 ↔ gap a b = 0 from
      fun _ _ => ⟨fun h => le_antisymm h (gap_nonneg ..), Eq.le⟩, gap_eq_zero]
  constructor
  · intro h t
    apply le_of_tendsto_of_tendsto_of_frequently (x.left t) (y.left t)
    intro hb
    obtain ⟨u,hu,hu'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hb
    obtain ⟨v,hv,huv,hvt⟩ := (Measure.dense_of_ae h).exists_between hu
    exact hu' ⟨huv,hvt.le⟩ hv
  · exact fun h => Eventually.of_forall h

instance : ELat (First L) where
  eGap := penalty
  move := slide
  mass := total L
  mass_nonneg := total_nonneg L
  eGap_zero := penalty_zero
  eGap_chain h k := by
    rw [penalty_of_le h, penalty_of_le k, penalty_of_le (h.trans k),
      ← ENNReal.ofReal_add (sub_nonneg.mpr (trace_mono k)) (sub_nonneg.mpr (trace_mono h))]
    congr 1; ring
  eGap_inf x y := lintegral_congr fun _ => congrArg _ (gap_inf ..)
  eGap_sup x y := lintegral_congr fun _ => congrArg _ (gap_sup ..)
  move_zero x := by ext; simp [slide]
  move_move x s t := by ext; simp [slide, sub_sub, add_comm t s]
  monotone_move x _ _ h t := x.anti (sub_le_sub le_rfl h)
  eGap_move x y s :=
    lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (gap (x t) (y t))) s
  eGap_move_self x {s} h := by
    have he : trace (slide x s) = trace x + total L * s := (shift_trace x s).2
    rw [penalty_of_le (show x ≤ slide x s from fun t => x.anti (sub_le_self t h)), he]
    congr 1; ring

theorem move_apply (x : First L) (s t) : move x s t = x (t-s) := rfl

theorem eGap_eq (x y : First L) :
    eGap x y = ∫⁻ t, ENNReal.ofReal (gap (x t) (y t)) := rfl

theorem eGap_toReal {x y : First L} (h : x ≤ y) :
    (eGap y x).toReal = y.trace - x.trace := by
  change (penalty y x).toReal = _
  rw [penalty_of_le h, ENNReal.toReal_ofReal (sub_nonneg.mpr (trace_mono h))]

theorem of_isFil_int {f : ℝ → L} (h : IsFil f) : Integrable (tailLen f) :=
  h.tail.mono (measurable_tail h.anti).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
      exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))

end First
end OAI.NumberTheory.ShaFiniteness.FrameFlags
