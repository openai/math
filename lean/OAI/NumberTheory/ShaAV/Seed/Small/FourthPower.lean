module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

open Filter Real

namespace SAV.SeedSmall

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

lemma fourthPower
    (V : ℕ → Submodule R A)
    (hm : ∀ i j, V i * V j ≤ V (i+j))
    (T : ℕ → A →ₗ[R] A)
    (ht : ∀ i j x y, T (i+j) (x*y) = T i x * T j y)
    (hv : ∀ᶠ m in atTop, V (m+4) ≤ V m * (V 1).map (T 1))
    (s : ℕ → ℝ → Set A)
    (hs_mono : ∀ n, Monotone (s n))
    (hs_mul : ∀ {i j a b x y}, x ∈ s i a → y ∈ s j b → x*y ∈ s (i+j) (a+b))
    (hs_T : ∀ {i a x}, x ∈ s i a → T i x ∈ s (4*i) a)

    (hsmall : ∀ i, ∃ a, V i ≤ Submodule.span R (s i a)) :
    ∃ C > (0:ℝ), ∀ i : ℕ, V i ≤ Submodule.span R (s i (C * log (i+2))) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hv
  have hpow (i j) : (V i).map (T i) * (V j).map (T j) ≤ (V (i+j)).map (T (i+j)) := by
    rw [Submodule.mul_le]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y, hm _ _ (Submodule.mul_mem_mul hx hy), ht ..⟩
  have split (m) (hm : M ≤ m) (k : ℕ) (hk : 1 ≤ k) :
      V (m+4*k) ≤ V m * (V k).map (T k) := by
    induction k,hk using Nat.le_induction with
    | base => exact hM _ hm
    | succ k hk ih =>
      rw [Nat.mul_succ, ← add_assoc]
      calc
        _ ≤ V (m+4*k) * (V 1).map (T 1) := hM _ (by omega)
        _ ≤ V m * (V k).map (T k) * (V 1).map (T 1) := mul_le_mul_left ih _
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (hpow _ _) _
  obtain ⟨B,hB⟩ : ∃ B, ∀ i < M+4, V i ≤ Submodule.span R (s i B) := by
    choose b hb using hsmall
    obtain ⟨B,hB⟩ := (Set.finite_range (fun i : Fin (M+4) => b i.val)).bddAbove
    exact ⟨B, fun i hi => (hb i).trans (Submodule.span_mono (hs_mono i (hB ⟨⟨i,hi⟩,rfl⟩)))⟩
  have lp : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨C,hC,hCB⟩ : ∃ C > (0:ℝ), B ≤ C * log 2 :=
    ⟨max 1 (B / log 2), lt_of_lt_of_le zero_lt_one (le_max_left ..),
      (div_le_iff₀ lp).mp (le_max_right ..)⟩
  refine ⟨C,hC, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < M+4
    · refine (hB _ hi).trans (Submodule.span_mono (hs_mono i (hCB.trans
        (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ?_) hC.le))))
      linarith [(Nat.cast_nonneg (α := ℝ) i)]
    obtain ⟨m,hml,hmh,k,hk,rfl⟩ :
        ∃ m, M ≤ m ∧ m < M+4 ∧ ∃ k, 1 ≤ k ∧ i = m+4*k :=
      ⟨M + (i-M)%4, by omega, by omega, (i-M)/4, by omega, by omega⟩
    refine (split m hml k hk).trans
      ((mul_le_mul' (hB m hmh) (Submodule.map_mono (ih k (by omega)))).trans ?_)
    rw [Submodule.map_span, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩
    refine hs_mono _ ?_ (hs_mul hx (hs_T hy))
    refine (add_le_add_left hCB _).trans ?_
    rw [←mul_add, ←log_mul (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply log_le_log (by positivity)
    exact_mod_cast show 2*(k+2) ≤ m+4*k+2 by omega

end SAV.SeedSmall
