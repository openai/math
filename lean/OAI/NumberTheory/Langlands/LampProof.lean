module

public import OAI.NumberTheory.Langlands.BTLamp
public import OAI.Geometry.Langlands.BTDilations
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # Lamps constitute a lattice

Use the two doubling operations: doubling and shaving off the bottom or top
by one. For points in the unit slab, these operations move the point down,
respectively up. Either is fixed precisely for lamps.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
namespace Lamp

open Geometry.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X]

open _root_.Filter in
lemma intersect {α : Type*} [UniformSpace α] {s t : Set α}
    (hs : IsComplete s) (ht : IsClosed t) : IsComplete (s ∩ t) := by
  intro f cf hf
  obtain ⟨x,hx,hl⟩ := hs f cf (hf.trans (principal_mono.mpr Set.inter_subset_left))
  have := cf.1
  refine ⟨x,⟨hx,ht.mem_of_tendsto (show Tendsto id f (nhds x) from tendsto_id'.mpr hl)
    ?_⟩,hl⟩
  exact hf Set.inter_subset_right

lemma complete [RankCC X] : letI := Ranked.metricSpace X
    IsComplete {x : X | IsLamp x} := by
  let := Ranked.metricSpace X
  have e : {x : X | IsLamp x} = Set.Icc 0 (shift 0 1) ∩
      {x | gap x (shift 0 (1/2)) = (rk x - rk (0:X)) / 2} := by
    ext x
    exact ⟨fun h : IsLamp x => ⟨⟨h.nonneg,h.le_one⟩, h.tight⟩,
      fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  exact intersect (isComplete_Icc_rk _ _) (isClosed_eq
    (continuous_gap.comp (continuous_id.prodMk continuous_const))
    ((continuous_rk.sub continuous_const).div_const _))

variable [MetricSpace X]

@[expose] public def lower (x : X) : X := shift (dilate 2 x) (-1) ⊔ 0

@[expose] public def upper (x : X) : X := dilate 2 x ⊓ shift 0 1

variable [BTMetric X] [BTCone X]

lemma gap_double (x : X) :
    gap (dilate 2 x) (shift 0 1) = 2 * gap x (shift 0 (1/2)) := by
  rw [← gap_dilate _ _ (by norm_num : (0:ℝ) ≤ 2),
      dilate_shift _ (by norm_num),dilate_zero]
  norm_num

lemma rk_lower (x : X) :
    rk (lower x) - rk (0:X) = 2 * gap x (shift 0 (1/2)) := by
  unfold lower
  rw [← gap_eq,gap_shift_left,neg_neg,gap_double]

lemma rk_upper (x : X) :
    rk (upper x) - rk (0:X) =
      2 * (rk x - rk (0:X)) - 2 * gap x (shift 0 (1/2)) := by
  rw [← gap_double,gap]
  unfold upper
  linarith [rk_dilate x (by norm_num : (0:ℝ) ≤ 2)]

variable {x : X}

lemma lower_le (h₀ : 0 ≤ x) (h₁ : x ≤ shift 0 1) : lower x ≤ x := by
  have hv := antitone_dilate (le_shift_iff.mp h₁) (by norm_num : (1:ℝ) ≤ 2)
  dsimp only at hv
  rw [one_dilate,dilate_shift _ (by norm_num)] at hv
  refine sup_le ?_ h₀
  have := shift_mono_left 1 hv
  norm_num at this
  exact this

lemma le_upper (h₀ : 0 ≤ x) (h₁ : x ≤ shift 0 1) : x ≤ upper x :=
  le_inf (by simpa using monotone_dilate h₀ (by norm_num : (1:ℝ) ≤ 2)) h₁

public lemma iff_lower (h₀ : 0 ≤ x) (h₁ : x ≤ shift 0 1) :
    IsLamp x ↔ lower x = x := by
  constructor
  · intro h
    exact eq_of_le_of_rk_ge (lower_le h₀ h₁) (by linarith [h.tight,rk_lower x])
  · intro h
    have := rk_lower x
    rw [h] at this
    exact ⟨h₀,h₁,by linarith⟩

public lemma iff_upper (h₀ : 0 ≤ x) (h₁ : x ≤ shift 0 1) :
    IsLamp x ↔ upper x = x := by
  constructor
  · intro h
    exact (eq_of_le_of_rk_ge (le_upper h₀ h₁) (by linarith [h.tight,rk_upper x])).symm
  · intro h
    have := rk_upper x
    rw [h] at this
    exact ⟨h₀,h₁,by linarith⟩

lemma ok [RankCC X] : LampOK X where
  complete_lamp := complete
  sup_lamp {x y} h k := by
    rw [iff_lower (le_sup_of_le_left h.nonneg) (sup_le h.le_one k.le_one)]
    calc
      _ = lower x ⊔ lower y := by
        unfold lower
        rw [dilate_sup,shift_sup,sup_sup_sup_comm _ 0 _ 0,sup_idem]
      _ = _ := by
        rw [(iff_lower h.nonneg h.le_one).mp h,(iff_lower k.nonneg k.le_one).mp k]
  inf_lamp {x y} h k := by
    rw [iff_upper (le_inf h.nonneg k.nonneg) (inf_le_of_left_le h.le_one)]
    calc
      _ = upper x ⊓ upper y := by
        unfold upper
        rw [dilate_inf,inf_inf_inf_comm _ (shift 0 1) _ (shift 0 1),inf_idem]
      _ = _ := by
        rw [(iff_upper h.nonneg h.le_one).mp h,(iff_upper k.nonneg k.le_one).mp k]

end Lamp

public theorem lampAPI : LampAPI where
  lampOK_rankCC _ := by intros; exact Lamp.ok
  lampOK_btic X := by
    intros
    have := BTMetric.rankCC X
    exact Lamp.ok

end OAI.NumberTheory.Langlands
