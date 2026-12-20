module

public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open NumberField Filter
namespace OAI.NumberTheory.ShaFiniteness

variable {K : Type} [Field K] [NumberField K]

/-- Round a field element at infinity by an algebraic integer. -/
theorem round_integer (x : K) :
    ∃ y : K, IsIntegral ℤ y ∧ ∀ σ : Arch K, ‖σ (y - x)‖ ≤ exp (adelicCost K) := by
  let b : Place K → K := fun
    | .arch _ => x
    | .fin _ => 0
  have hb : ∀ᶠ v in cofinite, b v = 0 :=
    (cofinite_place _).mpr (Eventually.of_forall fun _ => rfl)
  have hb' : ∀ {v w : Place K}, v.abs = w.abs → b v = b w := by
    rintro (σ|v) (τ|w) h
    · rfl
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · rfl
  have := placeAPI
  obtain ⟨y,-,hy⟩ := PlaceAPI.approx (Divisor.arch (adelicCost K)) (by simp) b hb hb'
  refine ⟨y, ?_, fun σ => hy (.arch σ)⟩
  exact integral_of_fin fun p v => by simpa [b] using hy (.fin ⟨p,v⟩)

/-- Algebraic integers of log house at most `adelicCost K + 1` span `K`. -/
theorem small_span (K : Type) [Field K] [NumberField K] :
    Submodule.span ℚ {x : K | (Divisor.arch (adelicCost K + 1)).Cost x} = ⊤ := by
  let B := exp (adelicCost K)
  have hB : 0 < B := exp_pos _
  let V := Submodule.span ℚ {x : K | (Divisor.arch (adelicCost K + 1)).Cost x}
  have mem (n : ℕ) (x : K) (hi : IsIntegral ℤ x)
      (hx : ∀ σ : Arch K, ‖σ x‖ ≤ B * ((5+n)/2)) : x ∈ V := by
    induction n generalizing x with
    | zero =>
        apply Submodule.subset_span
        refine Divisor.cost_arch.mpr ⟨hi, fun σ => (hx σ).trans ?_⟩
        rw [exp_add]
        refine mul_le_mul_of_nonneg_left ?_ hB.le
        push_cast
        linarith [quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)]
    | succ n ih =>
        obtain ⟨y,hy,h⟩ := round_integer (x / 2)
        have step (z : K) (hz : IsIntegral ℤ z)
            (h : ∀ σ : Arch K, ‖σ (z - x / 2)‖ ≤ B) : z ∈ V := by
          refine ih z hz (fun σ => ?_)
          nth_rw 1 [← sub_add_cancel z (x/2)]
          rw [map_add]
          apply (norm_add_le ..).trans
          conv_lhs => rhs; rw [map_div₀, map_ofNat, norm_div, Complex.norm_ofNat]
          specialize hx σ
          push_cast at hx
          linarith [h σ, mul_nonneg hB.le (Nat.cast_nonneg (α := ℝ) n)]
        rw [← sub_add_cancel x y]
        refine V.add_mem (step _ (hi.sub hy) (fun σ => ?_)) (step y hy h)
        rw [show x - y - x/2 = -(y - x/2) by ring, map_neg, norm_neg]
        exact h σ
  change V = ⊤
  apply top_unique
  rw [← (integralBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  obtain ⟨M,hM⟩ := Finite.exists_le (fun σ : Arch K => ‖σ (integralBasis K i)‖)
  obtain ⟨n,hn⟩ := exists_nat_gt (M * 2 / B)
  refine mem n _ ?_ (fun σ => (hM σ).trans ?_)
  · rw [integralBasis_apply]
    exact (RingOfIntegers.basis K i).prop
  · linarith [(div_lt_iff₀ hB).mp hn]

end OAI.NumberTheory.ShaFiniteness
