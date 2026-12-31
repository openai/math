module

public import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.Tactic.Linarith

/-!
# Bounded and finite flags
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] (F G : Score L) {a b : ℝ}

theorem ge_eq_top (a : ℝ) : F.ge a = ⊤ ↔ constant a ≤ F := by
  constructor
  · intro h t
    rw [ge_constant]
    split
    next ht => exact h.ge.trans (F.ge_antitone ht)
    next => exact bot_le
  · intro h
    exact top_unique (by simpa using h a)

@[simp] theorem gt_constant (a t : ℝ) :
    (constant (L := L) a).gt t = if t < a then ⊤ else ⊥ := by
  split
  next h => exact top_unique (by simpa using (constant (L := L) a).ge_le_gt h)
  next h =>
    exact bot_unique (iSup₂_le fun s hs => by
      rw [ge_constant, ite_eq_right ((not_lt.mp h).trans_lt hs).not_ge])

theorem gt_eq_bot (b : ℝ) : F.gt b = ⊥ ↔ F ≤ constant b := by
  rw [le_iff_gt]
  constructor
  · intro h t
    rw [gt_constant]
    split
    · exact le_top
    next ht => exact (F.gt_antitone (not_lt.mp ht)).trans h.le
  · intro h
    exact bot_unique (by simpa using h b)

theorem constant_mono : Monotone (constant (L := L)) :=
  fun a b h => (ge_eq_top ..).mp (by simp [h])

@[simp] theorem bounded_constant (a : ℝ) : (constant (L := L) a).Bounded :=
  ⟨a,a,le_rfl,le_rfl⟩

@[simp] theorem bounded_zero : (0 : Score L).Bounded := bounded_constant _

@[simp] theorem gt_ind (x : L) (t : ℝ) :
    (ind x).gt t = if t < 0 then ⊤ else if t < 1 then x else ⊥ := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [ite_eq_left ht]
    exact top_unique (by simpa using (ind x).ge_le_gt ht)
  rw [ite_eq_right ht.not_gt]
  rcases lt_or_ge t 1 with h|h
  · rw [ite_eq_left h]
    refine le_antisymm (iSup₂_le fun s hs => ?_) (by simpa [not_le.mpr (zero_lt_one (α := ℝ))] using (ind x).ge_le_gt h)
    rw [ge_ind, ite_eq_right (ht.trans_lt hs).not_ge]
    split <;> simp
  rw [ite_eq_right h.not_gt]
  exact bot_unique (iSup₂_le fun s hs => by
    rw [ge_ind, ite_eq_right (ht.trans_lt hs).not_ge, ite_eq_right (h.trans_lt hs).not_ge])

@[simp] theorem bounded_ind (x : L) : (ind x).Bounded :=
  ⟨0,1,(ge_eq_top ..).mp (by simp),(gt_eq_bot ..).mp (by simp)⟩

variable {F G}

theorem Bounded.of_le_le {H : Score L} (hf : F.Bounded) (hh : H.Bounded)
    (h₁ : F ≤ G) (h₂ : G ≤ H) : G.Bounded := by
  obtain ⟨a,_,ha,-⟩ := hf
  obtain ⟨_,b,-,hb⟩ := hh
  exact ⟨a,b,ha.trans h₁,h₂.trans hb⟩

/-- Finite-step constant score. -/
@[simp] theorem finiteStep_constant (a : ℝ) : (constant (L := L) a).FiniteStep :=
  (finite_singleton (⊥ : L) |>.insert ⊤).subset <| by
    rintro _ ⟨t,rfl⟩
    rw [ge_constant]
    split <;> simp

@[simp] theorem finiteStep_ind (x : L) : (ind x).FiniteStep :=
  (finite_singleton (⊥ : L) |>.insert x |>.insert ⊤).subset <| by
    rintro _ ⟨t,rfl⟩
    rw [ge_ind]
    split_ifs <;> simp

variable [Ranked L] [CutOK L]

theorem FiniteStep.bounded (h : F.FiniteStep) : F.Bounded := by
  let := Ranked.metricSpace L
  have hc : IsClosed (range F.ge) := Set.Finite.isClosed h
  obtain ⟨a,ha⟩ := hc.mem_of_tendsto F.tendsto_ge_atBot (.of_forall fun _ => mem_range_self _)
  obtain ⟨b,hb⟩ := hc.mem_of_tendsto F.tendsto_ge_atTop (.of_forall fun _ => mem_range_self _)
  exact ⟨a,b,(ge_eq_top ..).mp ha,(gt_eq_bot ..).mp (bot_unique ((F.gt_le_ge b).trans hb.le))⟩

theorem ae_ge_iff : (∀ᵐ t ∂F.law, a ≤ t) ↔ constant a ≤ F := by
  change (∀ᵐ t ∂F.law, t ∈ Ici a) ↔ _
  rw [← ge_eq_top]
  rw [ae_iff]
  change F.law (Ici a)ᶜ = 0 ↔ _
  rw [← measureReal_eq_zero_iff, measureReal_compl measurableSet_Ici, law_real_Ici,
    law_real_univ, sub_eq_zero, eq_comm]
  exact ⟨fun h => eq_of_le_of_rk_ge le_top h.ge, congrArg _⟩

theorem ae_le_iff : (∀ᵐ t ∂F.law, t ≤ b) ↔ F ≤ constant b := by
  rw [ae_iff, ← gt_eq_bot]
  simp only [not_le]
  change F.law (Ioi b) = 0 ↔ _
  rw [← measureReal_eq_zero_iff, law_real_Ioi, ← rk_bot (α := L)]
  exact ⟨fun h => (eq_of_le_of_rk_ge bot_le h.le).symm, congrArg _⟩

theorem ae_mem_iff : (∀ᵐ t ∂F.law, t ∈ Icc a b) ↔ F.InRange a b := by
  simp only [mem_Icc, eventually_and, ae_ge_iff, ae_le_iff, InRange]

theorem Bounded.l2 (h : F.Bounded) : F.L2 := by
  obtain ⟨a,b,h⟩ := h
  refine (integrable_const ((max (-a) b)^2)).mono' (by fun_prop) ?_
  filter_upwards [ae_mem_iff.mpr h] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg t)]
  exact sq_le_sq.mpr ((abs_le.mpr ⟨by linarith [ht.1, le_max_left (-a) b],
    ht.2.trans (le_max_right (-a) b)⟩).trans (le_abs_self _))

omit [CutOK L] in
theorem L2.l1 (h : F.L2) : F.L1 := by
  change Integrable _ _ at h
  refine (h.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
  exact .of_forall fun t => by
    change ‖t‖ ≤ t^2 + 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [sq_nonneg t, sq_nonneg (t + 1)],
      by linarith [sq_nonneg t, sq_nonneg (t - 1)]⟩

end OAI.NumberTheory.Langlands.Score
