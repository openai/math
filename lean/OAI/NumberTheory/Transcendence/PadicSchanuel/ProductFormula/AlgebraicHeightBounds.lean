module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.HeightBound
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

public section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open OAI.NumberTheory.Transcendence.Schanuel
open MvPolynomial

open scoped MvPolynomialNorm

lemma alg_sized (m : ℕ) {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ H, ∀ a : Fin m → ℂ, PolynomialGap.SizedRoot a H x := by
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  obtain ⟨P,hp,e⟩ := hx.restrictScalars ℤ
  let Q : MvPolynomial (Option (Fin m)) ℤ := Polynomial.aeval (X none) P
  have hq : Q ≠ 0 := fun h => hp (by
    apply_fun aeval (fun _ => (Polynomial.X : Polynomial ℤ)) at h
    unfold Q at h
    rw [← Polynomial.aeval_algHom_apply, aeval_X,
      Polynomial.aeval_X_left, map_zero] at h
    exact h)
  obtain ⟨H,bH⟩ := exists_nat_gt ‖Q‖
  refine ⟨max H Q.totalDegree, fun a => ⟨Q,le_max_right ..,fun j => ?_,hq,?_⟩⟩
  · exact (norm_coeff_le j Q).trans <| bH.le.trans <|
      (Nat.cast_le.mpr (le_max_left ..)).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · unfold Q
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact e

lemma alg_height {x : ℂ} (hx : IsAlgebraic ℚ x) :
    ∃ C : ℝ, ∀ μ : Places.Law, μ.h x ≤ C := by
  obtain ⟨H,r⟩ := alg_sized 0 hx
  have h (μ : Places.Law) : Places.Supports μ Fin.elim0 0 :=
    fun hf hn => μ.nonneg hf fun v => hn v fun i => i.elim0
  exact ⟨_, fun μ =>
    Places.Box.height (h μ) le_rfl algebraicIndependent_empty_type (r _)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
