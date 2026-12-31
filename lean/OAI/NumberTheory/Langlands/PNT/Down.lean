module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.FinPlace.Relative

/-!
# Summing weights down to a subfield
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Finset Real Module

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : FinPlace K} {w : FinPlace L}

theorem q_le (h : w.restrict (algebraMap K L) = v) : v.q ≤ w.q := by
  rw [← FinPlace.q_pow_inertiaDeg h]
  exact Nat.le_self_pow (w.inertiaDeg_pos K).ne' _

theorem q_eq (h : w.restrict (algebraMap K L) = v) (hq : w.q = w.p.val) :
    v.q = w.q := by
  subst v
  refine le_antisymm (q_le rfl) ?_
  rw [hq, ← w.p_restrict (algebraMap K L)]
  exact FinPlace.p_le_q _

variable (K)

@[expose] def down (f : FinPlace L → ℝ) (v : FinPlace K) : ℝ :=
  ∑ w ∈ v.over (algebraMap K L), f w

theorem theta_down (f : FinPlace L → ℝ) (h : ∀ w, f w ≠ 0 → w.q = w.p.val) (X : ℝ) :
    (ideals K).theta (down K f) X = (ideals L).theta f X := by
  classical
  have hm : ∀ w ∈ (ideals L).through X, w.restrict (algebraMap K L) ∈ (ideals K).through X :=
    fun _ hw => (ideals K).mem_through.mpr (le_trans (Nat.cast_le.mpr (q_le rfl))
      ((ideals L).mem_through.mp hw))
  unfold Size.theta
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun v hv => ?_
  rw [down, smul_sum]
  symm
  refine (sum_subset (s₂ := v.over (algebraMap K L))
    (fun w hw => (w.mem_over ..).mpr (mem_filter.mp hw).2) ?_).trans ?_
  · intro w hw hw'
    have he := (w.mem_over ..).mp hw
    have hz : f w = 0 := by
      by_contra hn
      refine hw' (mem_filter.mpr ⟨(ideals L).mem_through.mpr ?_,he⟩)
      change (w.q : ℝ) ≤ _
      rw [← q_eq he (h _ hn)]
      exact (ideals K).mem_through.mp hv
    rw [hz, smul_zero]
  · refine sum_congr rfl fun w hw => ?_
    by_cases hn : f w = 0
    · simp [hn]
    change log w.q • _ = log v.q • _
    rw [q_eq ((w.mem_over ..).mp hw) (h _ hn)]

variable {K} (L)

theorem sum_ef (v : FinPlace K) :
    ∑ w ∈ v.over (algebraMap K L), w.ramIdx K * w.inertiaDeg K = finrank K L := by
  rw [← v.sum_ramIdx_mul_inertiaDeg L]
  symm
  refine sum_bij (fun w _ => w.1) (fun w _ => (w.1.mem_over ..).mpr w.2)
    (fun _ _ _ _ => Subtype.ext) ?_ (fun _ _ => rfl)
  exact fun w hw => ⟨⟨w,(w.mem_over ..).mp hw⟩,mem_univ _,rfl⟩

theorem over_card_le (v : FinPlace K) :
    (v.over (algebraMap K L)).card ≤ finrank K L := by
  rw [← sum_ef L v, card_eq_sum_ones]
  exact sum_le_sum fun w _ => Nat.mul_pos (w.ramIdx_pos K) (w.inertiaDeg_pos K)

end OAI.NumberTheory.Langlands.PNT
