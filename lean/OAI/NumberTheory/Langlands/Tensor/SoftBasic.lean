module

public import OAI.NumberTheory.Langlands.Tensor.Scale
import Mathlib.Algebra.BigOperators.Field

/-! # Basic properties of soft maximum -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {ι : Type*} {w : ℝ} {f : ι → WithBot ℝ} {a : WithBot ℝ}

theorem soft_nonpos (hw : w ≤ 0) (f : ι → WithBot ℝ) :
    soft w f = ⨆ i, f i := ite_eq_right (not_lt.mpr hw)

/-- Work in mass coordinates. -/
def mass (w : ℝ) (a : WithBot ℝ) : ℝ :=
  wexp (↑(w⁻¹) * a)

theorem soft_pos (hw : 0 < w) (f : ι → WithBot ℝ) :
    soft w f = ↑w * wlog (∑ᶠ i, mass w (f i)) := ite_eq_left hw

theorem strictMono_mass (hw : 0 < w) : StrictMono (mass w) :=
  fun _ _ h => strictMono_wexp (mul_lt_mul_of_pos_left h
    (WithBot.coe_lt_coe.mpr (inv_pos.mpr hw)))

@[simp]
theorem mass_nonneg (w a) : 0 ≤ mass w a := wexp_nonneg _

theorem mass_bot (hw : w ≠ 0) : mass w ⊥ = 0 := by
  rw [mass, coe_mul_bot (inv_ne_zero hw), wexp_bot]

@[simp] theorem mass_zero (w) : mass w 0 = 1 := by simp [mass]

theorem mass_add (w a b) : mass w (a+b) = mass w a * mass w b := by
  simp [mass, coe_mul_add, wexp_add]

theorem mass_credit (hw : w ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    mass w (↑w * wlog x) = x := by
  rw [mass, inv_mul_price hw, wexp_wlog hx]

variable [Finite ι]

theorem mass_soft (hw : 0 < w) (f : ι → WithBot ℝ) :
    mass w (soft w f) = ∑ᶠ i, mass w (f i) := by
  let := Fintype.ofFinite ι
  rw [soft_pos hw, finsum_eq_sum_of_fintype,
    mass_credit hw.ne' (Finset.sum_nonneg fun _ _ => mass_nonneg ..)]

theorem soft_le_nonpos (hw : w ≤ 0) : soft w f ≤ a ↔ ∀ i, f i ≤ a := by
  rw [soft_nonpos hw]
  exact ciSup_le_iff' (Set.finite_range f).bddAbove

theorem le_soft (w : ℝ) (f : ι → WithBot ℝ) (i : ι) : f i ≤ soft w f := by
  rcases le_or_gt w 0 with h | h
  · exact (soft_le_nonpos h).mp le_rfl i
  let := Fintype.ofFinite ι
  rw [← (strictMono_mass h).le_iff_le, mass_soft h, finsum_eq_sum_of_fintype]
  exact Finset.single_le_sum (f := fun j => mass w (f j))
    (fun _ _ => mass_nonneg ..) (Finset.mem_univ i)

@[gcongr]
theorem soft_mono {g : ι → WithBot ℝ} (h : ∀ i, f i ≤ g i) :
    soft w f ≤ soft w g := by
  rcases le_or_gt w 0 with hw | hw
  · exact (soft_le_nonpos hw).mpr fun i => (h i).trans (le_soft ..)
  let := Fintype.ofFinite ι
  rw [← (strictMono_mass hw).le_iff_le, mass_soft hw, mass_soft hw,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun i _ => (strictMono_mass hw).monotone (h i)

@[simp]
theorem soft_eq_bot : soft w f = ⊥ ↔ ∀ i, f i = ⊥ := by
  refine ⟨fun e i => le_bot_iff.mp (e ▸ le_soft w f i), fun e => ?_⟩
  rcases le_or_gt w 0 with h | h
  · exact le_bot_iff.mp <| (soft_le_nonpos h).mpr fun i => (e i).le
  apply (strictMono_mass h).injective
  simp [mass_soft h, e, mass_bot h.ne']

theorem soft_le_credit (hw : 0 ≤ w) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ᶠ i, r i ≤ 1)
    (h : ∀ i, f i ≤ a + ↑w * wlog (r i)) : soft w f ≤ a := by
  rcases hw.eq_or_lt with rfl | hw
  · exact (soft_le_nonpos le_rfl).mpr fun i => by simpa using h i
  refine (soft_mono h).trans ?_
  let := Fintype.ofFinite ι
  rw [← (strictMono_mass hw).le_iff_le, mass_soft hw]
  simp only [mass_add, mass_credit hw.ne' (hr _)]
  rw [finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  rw [finsum_eq_sum_of_fintype] at hs
  exact mul_le_of_le_one_right (mass_nonneg ..) hs

theorem soft_exists_credit (hw : 0 ≤ w) (f : ι → WithBot ℝ) :
    ∃ r : ι → ℝ, (∀ i, 0 ≤ r i) ∧ (∑ᶠ i, r i ≤ 1) ∧
      ∀ i, f i ≤ soft w f + ↑w * wlog (r i) := by
  rcases hw.eq_or_lt with rfl | hw
  · exact ⟨fun _ => 0, fun _ => le_rfl, by simp, by simpa using le_soft 0 f⟩
  by_cases e : soft w f = ⊥
  · exact ⟨fun _ => 0, fun _ => le_rfl, by simp, fun i => by rw [soft_eq_bot.mp e i]; exact bot_le⟩
  have h : 0 < mass w (soft w f) := by
    rw [← mass_bot hw.ne']
    exact strictMono_mass hw (bot_lt_iff_ne_bot.mpr e)
  let := Fintype.ofFinite ι
  refine ⟨fun i => mass w (f i) / mass w (soft w f), fun i => by
    exact div_nonneg (mass_nonneg ..) h.le, ?_, ?_⟩
  · rw [finsum_eq_sum_of_fintype, ← Finset.sum_div, ← finsum_eq_sum_of_fintype,
      ← mass_soft hw, div_self h.ne']
  · intro i
    rw [← (strictMono_mass hw).le_iff_le, mass_add, mass_credit hw.ne'
      (div_nonneg (mass_nonneg ..) h.le), mul_div_cancel₀ _ h.ne']

theorem soft_parameter {v : ℝ} (h : w ≤ v) (f : ι → WithBot ℝ) :
    soft w f ≤ soft v f := by
  rcases le_or_gt w 0 with hw | hw
  · exact (soft_le_nonpos hw).mpr (le_soft v f)
  obtain ⟨r,hr,hs,hf⟩ := soft_exists_credit (hw.le.trans h) f
  refine soft_le_credit hw.le r hr hs fun i => (hf i).trans (add_le_add_right ?_ _)
  let := Fintype.ofFinite ι
  have hi : wlog (r i) ≤ 0 := by
    rw [wlog_le_iff, wexp_zero]
    rw [finsum_eq_sum_of_fintype] at hs
    exact (Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)).trans hs
  cases e : wlog (r i)
  · rw [coe_mul_bot (hw.trans_le h).ne']; exact bot_le
  · rw [e] at hi
    exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonpos_right h (WithBot.coe_le_coe.mp hi))

@[gcongr]
theorem soft_le_soft {g : ι → WithBot ℝ} {v : ℝ} (hw : w ≤ v) (h : ∀ i, f i ≤ g i) :
    soft w f ≤ soft v g := (soft_parameter hw f).trans (soft_mono h)

end OAI.NumberTheory.Langlands.Tensor
