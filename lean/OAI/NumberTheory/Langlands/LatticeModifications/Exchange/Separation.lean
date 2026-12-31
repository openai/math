module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
import OAI.NumberTheory.Langlands.ValuationFraction
import OAI.NumberTheory.Langlands.TeichMul
import OAI.NumberTheory.Langlands.WittVector.LocalRing
import OAI.NumberTheory.Langlands.BallField

/-!
# Stability of tag separation

Also division in the frame depth filtration and integral approximation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

open Tags Langlands.Witt
open _root_.WittVector (teichmuller)

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K
local notation "ι" => algebraMap A R
local notation "L(" t ")" => -Real.log ‖t‖

variable {t : unitBall K} {s : ℝ} {γ α : Tag p K}

omit [CharP K p] [PerfectRing K p] in
lemma loss_nonneg : 0 ≤ L(t) :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) t.property)

lemma log_prime_pos : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))

omit [CharP K p] [PerfectRing K p] in
lemma pRad_loss (ht : t ≠ 0) : pRad p (L(t) / Real.log p) = ‖t‖ := by
  rw [neg_div, pRad_log p (norm_pos_iff.mpr ht)]

lemma depth_anti {d : ℝ} (hle : d ≤ s) : depth p K s ≤ depth p K d :=
  Frame.ideal_anti (div_le_div_of_nonneg_right hle log_prime_pos.le)

lemma mem_loss (ht : t ≠ 0) :
    teichmuller p t ∈ integralDepth p K L(t) := by
  rw [integralDepth, teichmuller_mem_bracket, Deep, pRad_loss ht]

lemma dvd_of_loss {w : A} (ht : t ≠ 0) (hw : w ∈ integralDepth p K L(t)) :
    teichmuller p t ∣ w := by
  have hd (i) : t ∣ w.digit i := by
    rw [unitBall.dvd_iff_norm_le, ← pRad_loss (p := p) ht]
    exact mem_bracket.mp hw i
  choose x hx using hd
  obtain ⟨v, hv⟩ := WittVector.exists_digit (p := p) x
  refine ⟨v, WittVector.ext_digit (fun i => ?_)⟩
  rw [WittVector.digit_teichmuller_mul, hv, hx]

lemma divide_depth {x : R} (ht : t ≠ 0) (h : ι (teichmuller p t) * x ∈ depth p K s) :
    x ∈ depth p K (s - L(t)) := by
  obtain ⟨a, ha⟩ := Frame.approx x (s / Real.log p)
  have hi := (depth p K s).mul_mem_left (ι (teichmuller p t)) ha
  rw [mul_sub] at hi
  have hm : Frame.of (Laurent.teich p t * a) ∈ depth p K s := by
    rw [map_mul, Laurent.teich_def, ← Frame.algebraMap_eq]
    simpa only [sub_sub_cancel] using sub_mem h hi
  rw [← sub_add_cancel x (Frame.of a)]
  refine add_mem (depth_anti (sub_le_self _ loss_nonneg) ha) ?_
  rw [depth, Frame.of_mem_ideal, Laurent.mem_bracket] at hm ⊢
  intro i
  specialize hm i
  rw [Laurent.digit_teich_mul, Deep, norm_mul] at hm
  rw [Deep, sub_div, sub_eq_add_neg, pRad_add, pRad_neg, pRad_loss ht, ← div_eq_mul_inv,
    le_div_iff₀' (norm_pos_iff.mpr ht)]
  exact hm

lemma map_depth_iff {w : A} :
    ι w ∈ depth p K s ↔ w ∈ integralDepth p K s :=
  Frame.algebraMap_mem_ideal

lemma integralDepth_proper (hs : 0 < s) : integralDepth p K s ≠ ⊤ := by
  intro e
  have hm : teichmuller p 1 ∈ integralDepth p K s := by simp [e]
  rw [integralDepth, teichmuller_mem_bracket, Deep, norm_one, ← pRad_zero p] at hm
  exact (pRad_strictAnti p (div_pos hs log_prime_pos)).not_ge hm

lemma unit_of_deep {w : A} (hs : 0 < s) (h : 1 - w ∈ integralDepth p K s) : IsUnit w := by
  let : IsLocalRing A := WittVector.isLocalRing ..
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self w).resolve_right fun hw => ?_
  exact integralDepth_proper hs (Ideal.eq_top_of_isUnit_mem _ h hw)

lemma integralDepth_anti {d : ℝ} (hle : d ≤ s) :
    integralDepth p K s ≤ integralDepth p K d :=
  fun _ h => map_depth_iff.mp (depth_anti hle (map_depth_iff.mpr h))

lemma Separates.perturb {γ' α' : Tag p K} (h : Separates γ α t) (hs : L(t) < s)
    (hg : γ.α - γ'.α ∈ integralDepth p K s)
    (ha : α.α - α'.α ∈ integralDepth p K s) : Separates γ' α' t := by
  refine ⟨h.ne, ?_⟩
  obtain ⟨a, b, he⟩ := Ideal.mem_span_pair.mp h.mem
  let w := a * γ'.α + b * α'.α
  have he' : teichmuller p t - w ∈ integralDepth p K s := by
    rw [← he, show _ - w = _ from add_sub_add_comm .., ← mul_sub, ← mul_sub]
    exact add_mem (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ ha)
  have hw : w ∈ integralDepth p K L(t) := by
    simpa only [sub_sub_cancel] using sub_mem (mem_loss h.ne) (integralDepth_anti hs.le he')
  obtain ⟨u, hu⟩ := dvd_of_loss h.ne hw
  rw [hu, ← mul_one_sub] at he'
  have hv : IsUnit u := by
    refine unit_of_deep (sub_pos.mpr hs) (map_depth_iff.mp ?_)
    apply divide_depth h.ne
    rw [← map_mul, map_depth_iff]
    exact he'
  apply (Ideal.unit_mul_mem_iff_mem _ hv).mp
  rw [mul_comm, ← hu]
  exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩

lemma tags_difference (γ α : Tag p K) :
    ∃ s : ℝ, 0 < s ∧ γ.α - α.α ∈ integralDepth p K s := by
  obtain ⟨a, ha, hg⟩ := γ.deep
  obtain ⟨b, hb, hh⟩ := α.deep
  refine ⟨min a b, lt_min ha hb, ?_⟩
  simpa only [sub_sub_sub_cancel_right] using
    sub_mem (integralDepth_anti (min_le_left a b) hg)
      (integralDepth_anti (min_le_right a b) hh)

lemma assoc_of_dvd (h : γ.α ∣ α.α) : Associated γ.α α.α := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨s, hs, h⟩ := tags_difference γ α
  rw [hw, ← mul_one_sub, ← map_depth_iff, map_mul,
    Ideal.unit_mul_mem_iff_mem _ γ.unit, map_depth_iff] at h
  exact ⟨(unit_of_deep hs h).unit, hw.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
