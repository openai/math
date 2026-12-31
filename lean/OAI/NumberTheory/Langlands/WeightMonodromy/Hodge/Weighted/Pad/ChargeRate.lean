module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Pad.Charge
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI

/-!
# Charge rates via height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.NumberField Real ArithmeticGeometry.Langlands.WeilHeightFacts

namespace Pad

open ArithmeticGeometry.Langlands Combinatorics.Langlands

variable {E : Type} [Field E] [NumberField E]
  {A A' B : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  {π₁ : B →+ A} {τ : B →+ A'}
  {p : Pad E B} (X : p.Print π₁) (Y : p.Print τ)
  {m : B → B} {a : E} {C : ℝ}

theorem charge_rate (h : p.Stamp m a)
    {I : Ideal (𝓞 E)} (hne : I ≠ ⊥)
    (hi : ∀ x : 𝓞 E, x ∈ I → IsIntegral ℤ (a * x))
    (hC : 1 ≤ C)
    (w : (E →+* ℂ) → ℝ) (hw : ∀ σ, 1 ≤ w σ)
    (hy : Y.bound ≤ C * Y.gap)
    (hx : ∀ σ, ‖σ a‖ * X.bound ≤ w σ * (C * Y.gap)) :
    logSize (carries X Y m) ≤
      4 * (Module.finrank ℚ E * log (24*C) + (log I.absNorm + ∑ σ, log (w σ))) := by
  let : Finite (𝓞 E ⧸ I) :=
    (Ideal.absNorm_ne_zero_iff _).mp (mt Ideal.absNorm_eq_zero_iff.mp hne)
  have c0 := zero_lt_one.trans_le hC
  have c1 := mul_nonneg c0.le Y.pos.le
  have wc σ := zero_lt_one.trans_le (hw σ)
  apply (charge X Y h (Ideal.Quotient.mk I) (fun x y e =>
    ⟨⟨_,hi (x-y) (Ideal.Quotient.eq.mp e)⟩,rfl⟩)
    (fun σ => 4 * C * w σ)
    (fun σ => one_le_mul_of_one_le_of_one_le (by linarith) (hw σ)) ?_).trans
  · have e σ : log (6*(4*C*w σ)) = log (24*C) + log (w σ) := by
      rw [← log_mul (by positivity) (wc σ).ne']
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun σ _ => e σ), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Embeddings.card, nsmul_eq_mul]
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
    linarith only [log_nonneg (show (1 : ℝ) ≤ Nat.card (𝓞 E ⧸ I) by
      exact_mod_cast Nat.card_pos (α := 𝓞 E ⧸ I))]
  · intro σ
    linarith only [hx σ, hy.trans (le_mul_of_one_le_left c1 (hw σ))]

theorem charge_height [WeilHeightFacts] (h : p.Stamp m a)
    (hC : 1 ≤ C) (hx : X.bound ≤ C * X.gap) :
    logSize (carries X X m) ≤
      4 * Module.finrank ℚ E * (log (24*C) + weilHeight a) := by
  obtain ⟨I,hi,hi',eq⟩ := weilHeight_denomIdeal a
  apply (charge_rate X X h hi (fun x => (hi' x).mp) hC (fun σ => max 1 ‖σ a‖)
    (fun _ => le_max_left ..) hx (fun σ =>
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..)
          (mul_nonneg (zero_le_one.trans hC) X.pos.le)))).trans_eq
  rw [eq]
  ring

end Pad
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
