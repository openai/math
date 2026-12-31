module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Grow
public import OAI.NumberTheory.Langlands.ParamArchDefs
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.Param.Unitary

/-! # Torus weights of growing reeds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open ArchBlock Param

set_option backward.isDefEq.respectTransparency.types false in
private def dial : ℂˣ →ₜ* Circle where
  toFun z := ⟨(z.val / ‖z.val‖ : ℂ) ^ 2, by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    simp [z.ne_zero]⟩
  map_one' := by ext; simp
  map_mul' x y := by
    apply Circle.ext
    simp [mul_pow, mul_div_mul_comm]
  continuous_toFun := by
    apply Continuous.subtype_mk
    have a := Units.continuous_val (M := ℂ)
    exact (a.div (Complex.continuous_ofReal.comp a.norm) (by simp)).pow 2

/-- Weights as HT labels. -/
def series (n : ℕ) : Multiset ℤ :=
  Finset.univ.val.map fun i : Fin (n+1) => n - (2 : ℤ) * i.val

def bands (n : ℕ) : Multiset (ℤ × ℂ) :=
  (series n).map fun a => (2*a, 0)

lemma series_abs {n a} (h : a ∈ series n) : |a| ≤ n := by
  obtain ⟨i,-,rfl⟩ := Multiset.mem_map.mp h
  rw [abs_le]
  omega

set_option backward.isDefEq.respectTransparency.types false in
private lemma diag (n : ℕ) :
    (sym n).comp (SU2.torus.comp dial) = ((bands n).map weightParam).sum := by
  ext z
  rw [char_comp, char_sym, char_sum_weightParam]
  simp only [bands, series, Multiset.map_map]
  change (SU2.sym n).char (SU2.torus (dial z)) = _
  rw [SU2.char_sym_torus]
  change _ = ∑ i : Fin (n+1), weightChar (2*((n : ℤ)-2*i.val), 0) z
  apply Finset.sum_congr rfl
  intro i _
  change ((z.val / ‖z.val‖ : ℂ)^2)^_ = _
  norm_num [weightChar, zpow_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma bands_one : bands 1 = (plane 2 0).weights := by
  have : (Finset.univ (α := Fin (1+1))) = {0,1} := by decide
  norm_num [bands, series, this, ArchBlock.weights]

lemma weights_grow {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    {P : Param (LocalWeil K)} (h : P.Unitary) {σ : K →+* ℂ} (hσ : P.weights σ = bands 1)
    (n : ℕ) : (grow P n).weights σ = bands n := by
  rw [weights_eq_iff, ← diag] at hσ ⊢
  rw [grow_comp h, hσ, ← grow_comp (unitary_of_compact _), grow_sym]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
