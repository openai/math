module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.LocalBasic
public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity

/-!
# Index laws discharged; residue measurement
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index

open ArithmeticGeometry.Langlands

theorem laws_true : Laws where
  zero h := by rw [gap, boxOut_zero h, ENNReal.zero_div]
  trans h k := by rw [gap, gap, gap, ←ENNReal.add_div, boxOut_add k h]
  sup _ _ := by rw [gap, gap, boxOut_sup_left]
  inf _ _ := by rw [gap, gap, boxOut_inf_right]
  map_le _ _ _ := ENNReal.div_le_div (boxOut_map_le ..) le_rfl
  comap_le _ _ _ := ENNReal.div_le_div (boxOut_comap_le ..) le_rfl

/-- Residue length via a cut on rational brackets. -/
theorem cut {p : ℕ} [Fact p.Prime] (I : Ideal (AinfC p)) (hp : (p:AinfC p) ∈ I)
    {x : ℝ} (pos : 0 ≤ x) (h : ∀ q : ℚ, 0 ≤ q → (boxBracket p q ∈ I ↔ x ≤ q)) :
    gap ⊤ I = ENNReal.ofReal x := by
  have pr : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have l := Real.log_pos pr
  have d (q : ℚ) (qn : 0 ≤ q) :
      boxVal p (boxBracket p q) / ENNReal.ofReal (Real.log p) = ENNReal.ofReal q := by
    rw [boxVal_boxBracket, ENNReal.ofReal_mul (by positivity), ENNReal.mul_div_cancel_right]
    · positivity
    · exact ENNReal.ofReal_ne_top
  have le (q : ℚ) (qx : x ≤ q) : gap ⊤ I ≤ ENNReal.ofReal q := by
    have qn : 0 ≤ q := by exact_mod_cast pos.trans qx
    rw [←d q qn, gap, boxOut_residue p I hp]
    exact ENNReal.div_le_div (iInf₂_le _ ((h q qn).mpr qx)) le_rfl
  have ge (q : ℚ) (qn : 0 ≤ q) (qx : (q:ℝ) < x) :
      ENNReal.ofReal q ≤ gap ⊤ I := by
    rw [←d q qn, gap, boxOut_residue p I hp]
    refine ENNReal.div_le_div (le_iInf₂ fun a ha => ?_) le_rfl
    by_contra! v
    obtain ⟨c, b, e⟩ := boxVal_div p v.le
    apply qx.not_ge
    rw [←h q qn, sub_eq_iff_eq_add.mp e]
    exact I.add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ha)
  obtain ⟨q, _, _⟩ := exists_rat_btwn (show x < x + 1 by linarith)
  have fin : gap ⊤ I ≠ ⊤ := ((le q (by linarith)).trans_lt ENNReal.ofReal_lt_top).ne
  rw [←ENNReal.ofReal_toReal fin]
  congr 1
  apply le_antisymm
  · by_contra! g
    obtain ⟨r, f, k⟩ := exists_rat_btwn g
    exact k.not_ge ((ENNReal.toReal_le_toReal fin ENNReal.ofReal_ne_top).mpr
      (le r f.le) |>.trans_eq (ENNReal.toReal_ofReal (pos.trans f.le)))
  · by_contra! g
    obtain ⟨r, f, k⟩ := exists_rat_btwn g
    have rn := ENNReal.toReal_nonneg.trans f.le
    apply f.not_ge
    rw [←ENNReal.toReal_ofReal rn]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top fin).mpr (ge r (by exact_mod_cast rn) k)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index
