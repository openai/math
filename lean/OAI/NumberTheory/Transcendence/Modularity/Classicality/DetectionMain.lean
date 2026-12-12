module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionNorm

/-!
# Proof of mixed-weight column detection
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Detection

open Finset

variable {N : ℕ} [NeZero N]

theorem top {f : ℍ → ℂ} {k i i' : ℕ}
    (hf : f ∈ pureForm N k) (hi : i ≤ i') (k' : ℕ) :
    qmCoeff N k' i' ((diffOp^i) f) =
      if k' = k ∧ i' = i then rising k i • f else 0 := by
  have h : layer (pureForm N) timesE (k+2*i) i ≤ (qmCoeff N k' i').ker := by
    refine layer_le (fun l j hj _ g hg => ?_)
    rw [LinearMap.mem_ker, timesE_pow, (pure_cov hg).qmCoeff_eq, ite_eq_right (by omega)]
  have e := LinearMap.mem_ker.mp (h (pure_triangle.power hf i))
  rw [timesE_pow, map_sub, map_smul, (pure_cov hf).qmCoeff_eq, sub_eq_zero] at e
  rw [e]
  split <;> simp

theorem separate (s : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℍ → ℂ)
    (hf : ∀ k j, f k j ∈ pureForm N (k+2))
    (M : ℂ) (hm : M ≠ 0)
    (h : ∑ p ∈ s, M^p.2 • (diffOp^p.2) (f p.1 p.2) = 0) :
    ∀ p ∈ s, f p.1 p.2 = 0 := by
  classical
  by_contra! ne
  obtain ⟨⟨k,j⟩,hp,hj⟩ := exists_max_image
    (s.filter fun p => f p.1 p.2 ≠ 0) Prod.snd (by
      obtain ⟨x,hx,h⟩ := ne
      exact ⟨x, mem_filter.mpr ⟨hx,h⟩⟩)
  obtain ⟨hp,hne⟩ := mem_filter.mp hp
  apply hne
  replace h := congrArg (qmCoeff N (k+2) j) h
  rw [map_sum, map_zero, sum_eq_single_of_mem _ hp] at h
  · rw [map_smul, top (hf _ _) le_rfl] at h
    simpa [smul_eq_zero, hm, rising_ne] using h
  · rintro ⟨k',j'⟩ h' diff
    by_cases hz : f k' j' = 0
    · simp [hz]
    rw [map_smul, top (hf _ _) (hj _ (mem_filter.mpr ⟨h',hz⟩)),
      ite_eq_right (by simpa using Ne.symm diff), smul_zero]

theorem common (N M : ℕ) [NeZero N] (hm : 0 < M) (hle : M ≤ N) :
    ∃ C : ℕ, ∀ (D : ℕ) (f : ℕ → ℕ → ℍ → ℂ),
      (∀ k j, f k j ∈ pureForm N (k+2)) → (∀ k j, Width M (f k j)) →
      (∀ n : ℕ, n ≤ C * (D+1)^8 → (∑ k ∈ range (D+1),
        ∑ j ∈ range (D+1), (n : ℂ)^j * Q (n/M) (f k j)) = 0) →
      ∀ k ≤ D, ∀ j ≤ D, f k j = 0 := by
  obtain ⟨C,t⟩ := mixed_sturm N
  have hm' : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨C * 3^8, fun D f hf hw h k hk j hj =>
    separate (range (D+1) ×ˢ range (D+1)) f hf M hm' ?_ (k,j) (by simp [hk, hj])⟩
  apply t (3*D+2)
  · apply Submodule.sum_mem
    rintro ⟨l,i⟩ hp
    simp only [mem_product, mem_range] at hp
    apply Submodule.smul_mem
    exact mixed_mono (show l+2+2*i ≤ _ by omega)
      (mixed_layer (pure_triangle.le (mem_layer (hf l i) rfl (Nat.lt_succ_self _))))
  intro n hn
  rw [map_sum]
  by_cases he : ∃ r : ℕ, (n:ℚ)/N = r/M
  · obtain ⟨r,e⟩ := he
    have rl : r ≤ n := by
      have hq : (r:ℚ)/M ≤ (n:ℚ)/M := e ▸ div_le_div_of_nonneg_left
        (by positivity) (by positivity) (by exact_mod_cast hle)
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hq
    rw [e, ← h r ((rl.trans hn).trans (by
      rw [mul_assoc, ← mul_pow, show 3 * D + 2 + 1 = 3*(D+1) by omega])), sum_product]
    refine sum_congr rfl (fun l _ => sum_congr rfl (fun i _ => ?_))
    rw [map_smul, (hw l i).regular.Q_diffOp_pow, smul_eq_mul, ← mul_assoc, ← mul_pow]
    push_cast
    rw [mul_div_cancel₀ _ hm']
  · exact sum_eq_zero fun p _ =>
      not_ne_iff.mp fun ne => he ((((hw p.1 p.2).diffOp_pow p.2).smul _).support ne)

omit [NeZero N] in
theorem pure {k : ℕ} (f : CuspForm Γ(N) (Weight.wt k)) : ⇑f ∈ pureForm N (k+2) := by
  rw [pureForm, Nat.cast_add, Nat.cast_ofNat]
  exact ⟨(f : ModularForm Γ(N) (Weight.wt k)), rfl⟩

public theorem assemblyStep : Detection where
  level N _ := by
    obtain ⟨C,t⟩ := common N N (NeZero.pos N) le_rfl
    refine ⟨C, fun D f h k hk j hj => DFunLike.coe_injective
      (t D (fun k j => f k j) (fun _ _ => pure _) (fun _ _ => width_gamma _)
        ?_ k hk j hj)⟩
    simpa [Q_gamma] using h
  level1 N _ := by
    obtain ⟨C,t⟩ := common N 1 one_pos (NeZero.pos N)
    refine ⟨C, fun D f h k hk j hj => DFunLike.coe_injective
      (t D (fun k j => f k j) (fun k j => pure (atGamma (f k j)))
        (fun _ _ => width_gamma1 _) ?_ k hk j hj)⟩
    simpa [Q_gamma1] using h

end Detection
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
