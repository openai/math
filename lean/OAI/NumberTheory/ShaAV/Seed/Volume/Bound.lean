module
public import OAI.NumberTheory.ShaAV.Seed.Volume.Factor
public import OAI.NumberTheory.ShaAV.Seed.Volume.DetEstimate

/-!
# Global determinant bound

Combine the determinant factorization with the local absolute-value estimate
and product formula.
-/

namespace SAV.Volume

open Finset Real OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Module

private lemma alg_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ i j, M i j ∈ alg) : M.det ∈ alg := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => zsmul_mem (prod_mem fun i _ => h _ i) _

/-- Summing the local estimates, once we have the common algebraic scalar `c`. -/
private lemma global_bound {ι Z : Type*} [Fintype ι] [Nonempty ι] [Fintype Z]
    {D A : ℝ} (hD : (Fintype.card ι : ℝ) ≤ D) (hA : 0 ≤ A)
    (a : ι → World → ℝ) (b : Z → World → ℝ)
    (ha : ∀ i, WFinite (a i) ∧ asum (a i) ≤ A) (hb : ∀ z, WFinite (b z))
    {c : ℂ} (hc : c ∈ alg) (hne : c ≠ 0)
    (h : ∀ w : World, w.v c * exp (∑ z, b z w) ≤
      exp (winf (Fintype.card ι * log (Fintype.card ι)) w + ∑ i, a i w)) :
    ∑ z, asum (b z) ≤ D * (log D + A) := by
  have hin : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  let H : ℝ := Fintype.card ι * log (Fintype.card ι)
  calc
    _ = asum (fun w => log (w.v c) + ∑ z, b z w) := by
      rw [asum_add, asum_log_v hc, zero_add, asum_sum]
    _ ≤ asum (fun w => winf H w + ∑ i, a i w) :=
      asum_mono ((WFinite.log_v hc).add (.sum fun z _ => hb z))
        ((WFinite.winf _).add (.sum fun i _ => (ha i).1)) (fun w => by
          rw [← exp_le_exp, exp_add, exp_log (w.v.pos hne)]
          exact h w)
    _ = H + ∑ i, asum (a i) := by rw [asum_add, asum_winf, asum_sum]
    _ ≤ H + ∑ _ : ι, A := by gcongr; exact (ha _).2
    _ = Fintype.card ι * (log (Fintype.card ι) + A) := by simp [H, mul_add]
    _ ≤ _ := mul_le_mul hD
      (add_le_add_left (log_le_log (by positivity) hD) _)
      (add_nonneg (log_nonneg hin) hA) (le_trans (by positivity) hD)

variable {X Z : Type*} [Fintype Z] [Nonempty Z]

/-- Under the setup of `volume_factor`, at every place we choose a
multiplier. Each choice gives the same scalar relation between a determinant
and product. An upper bound `a` on logs of entries of the matrices and a
lower bound `b` on logs of the factors on roots thus give a global inequality.
Here `A` bounds the global entry cost and `D` the determinant size. -/
public lemma bound (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E]
    {D A : ℝ} (hD : ↑(finrank ℂ E) ≤ D) (hA : 0 ≤ A)
    (T : Set X) (detect : ∀ g ∈ E, (∀ x ∈ T, g x = 0) → g = 0)
    (root : Z → X) (K B : Set (X → ℂ))
    (kernel : ∀ g, g ∈ Submodule.span ℂ K ↔ g ∈ E ∧ ∀ z, g (root z) = 0)
    (interp : Submodule.span ℂ ((fun g => g ∘ root) '' B) = ⊤)
    (a : X → World → ℝ) (b : Z → World → ℝ)
    (ha : ∀ x ∈ T, WFinite (a x) ∧ asum (a x) ≤ A) (hb : ∀ z, WFinite (b z))
    (upper : ∀ (w : World), ∀ g ∈ K, ∀ x ∈ T, g x ∈ alg ∧ w.v (g x) ≤ exp (a x w))
    (multiplier : ∀ (w : World), ∃ p : X → ℂ,
      (∀ g ∈ B, p * g ∈ E) ∧
      (∀ g ∈ B, ∀ x ∈ T, (p * g) x ∈ alg ∧ w.v ((p * g) x) ≤ exp (a x w)) ∧
      ∀ z, p (root z) ∈ alg ∧ exp (b z w) ≤ w.v (p (root z))) :
    ∑ z, asum (b z) ≤ D * (log D + A) := by
  classical
  let u := World.inf (RingEquiv.refl ℂ)
  obtain ⟨p₀, hp₀, hu₀, hl₀⟩ := multiplier u
  have nonzero z : p₀ (root z) ≠ 0 := by
    intro h
    exact ((exp_pos _).trans_le (hl₀ z).2).ne' (by rw [h, map_zero])
  obtain ⟨m, row, k, f, hdim, hr, hk, hf, hv, factor⟩ :=
    volume_factor E T detect root K B kernel interp p₀ hp₀ nonzero
  have hn : (∏ z, p₀ (root z)) ≠ 0 := prod_ne_zero_iff.mpr fun z _ => nonzero z
  let c := volume row k (fun z => p₀ * f z) / (∏ z, p₀ (root z))
  have hc : c ∈ alg := by
    refine alg.div_mem (alg_det _ ?_) (prod_mem fun z _ => (hl₀ z).1)
    rintro i (j | z)
    · exact (upper u _ (hk j) _ (hr i)).1
    · exact (hu₀ _ (hf z) _ (hr i)).1
  refine global_bound (le_trans (by exact_mod_cast hdim) hD) hA (a ∘ row) b
    (fun i => ha _ (hr i)) hb hc (div_ne_zero hv hn) ?_
  intro w
  obtain ⟨p, hp, hu, hl⟩ := multiplier w
  calc
    _ ≤ w.v c * w.v (∏ z, p (root z)) :=
      mul_le_mul_of_nonneg_left (by
        rw [exp_sum, map_prod]
        exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun z _ => (hl z).2))
        (w.v.nonneg _)
    _ = w.v (volume row k fun z => p * f z) := by
      rw [← map_mul]
      unfold c
      rw [div_mul_eq_mul_div, ← factor p hp, mul_div_cancel_right₀ _ hn]
    _ ≤ _ := det_estimate w (by
      rintro i (j | z)
      · exact (upper w _ (hk j) _ (hr i)).2
      · exact (hu _ (hf z) _ (hr i)).2)

end SAV.Volume
