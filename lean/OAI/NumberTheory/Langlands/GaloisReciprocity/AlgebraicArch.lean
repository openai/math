module

public import OAI.NumberTheory.Langlands.CoreArch

public import OAI.NumberTheory.Langlands.Param.ArchWeights

/-!
# Interpreting integral weights of infinity parameters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArchBlock
open scoped ComplexConjugate

/-- The archimedean weight of an algebraic character of ℂˣ
with the given (holomorphic, antiholomorphic) exponents. -/
def algWeight (ab : ℤ × ℤ) : ℤ × ℂ :=
  (ab.1-ab.2, (ab.1+ab.2:ℂ)/2)

lemma lIntegral_iff_algWeight (a : ℤ × ℂ) :
    LIntegral a ↔ a ∈ Set.range algWeight := by
  rw [lIntegral_iff]
  exact ⟨fun ⟨u,v,h,j⟩ => ⟨(u,v), Prod.ext h.symm j.symm⟩,
    by rintro ⟨⟨u,v⟩,rfl⟩; exact ⟨_,_,rfl,rfl⟩⟩

lemma algWeight_flip (a b : ℤ) :
    flipWeight (algWeight (a,b)) = algWeight (b,a) := by
  simp [flipWeight,algWeight,add_comm]

lemma weightChar_alg (a b : ℤ) (z : ℂˣ) :
    weightChar (algWeight (a,b)) z = z.val ^ a * conj z.val ^ b := by
  let r : ℂ := ‖z.val‖
  have hr : r ≠ 0 := by simp [r]
  let t : ℂ := z.val / r
  have ht : t ≠ 0 := div_ne_zero z.ne_zero hr
  have hc : t⁻¹ * r = conj z.val := by
    dsimp [t]
    rw [inv_div, div_mul_eq_mul_div, div_eq_iff z.ne_zero, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    simp [r,sq]
  have hz : t * r = z.val := div_mul_cancel₀ _ hr
  change t ^ (a-b) * Complex.exp (((a:ℂ) + b)/2 * (2 * _)) = _
  have he : Complex.exp (Real.log ‖z.val‖) = r := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr z.ne_zero)]
  rw [← mul_assoc (((a:ℂ)+b)/2), div_mul_cancel₀ _ (by norm_num),add_mul,
    Complex.exp_add,Complex.exp_int_mul,Complex.exp_int_mul,he,
    zpow_sub₀ ht,div_eq_mul_inv, ← inv_zpow, ← hc]
  calc
    _ = (t*r)^a * (t⁻¹*r)^b := by rw [mul_zpow,mul_zpow]; ring
    _ = _ := by rw [hz]

lemma all_lIntegral_iff (s : Multiset (ℤ × ℂ)) :
    (∀ a ∈ s, LIntegral a) ↔ ∃ t : Multiset (ℤ × ℤ), s = t.map algWeight := by
  simp_rw [lIntegral_iff_algWeight]
  constructor
  · induction s using Multiset.induction with
    | empty => exact fun _ => ⟨0,rfl⟩
    | cons a s ih =>
      intro h
      obtain ⟨w,rfl⟩ := h a (by simp)
      obtain ⟨t,rfl⟩ := ih fun b hb => h b (by simp [hb])
      exact ⟨w ::ₘ t,by simp⟩
  · rintro ⟨t,rfl⟩ a ha
    obtain ⟨w,-,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨_,rfl⟩


lemma algebraic_weights_iff {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (P : Param (LocalWeil K)) (σ : K →+* ℂ) (t : Multiset (ℤ × ℤ)) :
    P.weights σ = t.map algWeight ↔ ∀ z : ℂˣ, P.char (Param.complexIn σ z) =
      (t.map fun a => z.val ^ a.1 * conj z.val ^ a.2).sum := by
  rw [Param.weights_eq_iff_char]
  have h (z : ℂˣ) : (weightChar · z) ∘ algWeight =
      (fun a => z.val ^ a.1 * conj z.val ^ a.2) := funext fun _ => weightChar_alg _ _ _
  simp_rw [Multiset.map_map,h]

end OAI.NumberTheory.Langlands.GaloisReciprocity
