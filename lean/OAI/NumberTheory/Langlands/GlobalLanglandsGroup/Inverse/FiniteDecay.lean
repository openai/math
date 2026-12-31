module

public import OAI.NumberTheory.Langlands.MGL.LocalDecay
public import OAI.NumberTheory.Langlands.BZ.ExponentBound
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.BZ.Blocks
import OAI.NumberTheory.Langlands.FiniteRS.PrimalSeries
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.MGL.RowSize
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.BasicTop

/-!
# Local decay at a finite place

This file deduces a crude local decay estimate from finite RS theory.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open BZ MGL FiniteRS Filter _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {ψ : AddCharacter K} {W : MGL n K → ℂ}

variable {π : SmRep (MGL n K)}

-- As in FiniteRS.cone_simple, here not using integer coordinates.
omit [IsUltrametricDist K] in
private lemma neighbor (hw : W ∈ Whittaker ψ π) (hψ : ψ ≠ 1)
    (i j : Fin n) (h : i.val + 1 = j.val) :
    ∀ᶠ B in atTop, ∀ a, W (diag a) ≠ 0 → uvol (a i / a j) ≤ B := by
  have hl : i < j := by omega
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by_contra fun hn =>
    hψ (AddCharacter.ext (not_exists_not.mp hn))
  have hlim : Tendsto (fun x ↦ root hl.ne (x * t)) (𝓝 0) (𝓝 1) := by
    simpa using! (continuous_root hl.ne).tendsto _ |>.comp
      ((tendsto_id (x := 𝓝 (0 : K))).mul_const t)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (Whittaker_smooth hw))
  filter_upwards [eventually_ge_atTop (ε⁻¹ ^ absDegree K)] with B hB a hn
  apply le_trans _ hB
  rw [uvol_eq_modulus, coe_modulus]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  by_contra! hgt
  let y := (a i / a j : Kˣ)
  have d : dist (y.val⁻¹) 0 < ε := by
    rwa [dist_zero_right, norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr y.ne_zero) hε]
  have e := he d (diag a)
  rw [diag_mul_root, mul_inv_cancel_left₀ y.ne_zero,
    (Whittaker_isWhittaker hw).eq (root_mem_unip hl t), simpleSum_root, ite_eq_left h] at e
  exact ht (Subtype.ext (mul_right_cancel₀ hn (e.trans (one_mul _).symm)))

omit [IsUltrametricDist K] in
private lemma neighbor_all (hw : W ∈ Whittaker ψ π) (hψ : ψ ≠ 1) :
    ∀ᶠ B in atTop, ∀ a, W (diag a) ≠ 0 → ratios a ≤ B := by
  have e := eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
    eventually_all.mpr fun h ↦ neighbor hw hψ i j h
  filter_upwards [eventually_ge_atTop 1, e] with B hB he a hn
  exact (ratios_le_iff ..).mpr ⟨hB, fun i j h ↦ he i j h a hn⟩

omit [IsUltrametricDist K] in
private lemma ratios_bounded (hw : W ∈ Whittaker ψ π) (hψ : ψ ≠ 1) :
    ∀ᶠ B in atTop, ∀ k : maxK n K, ∀ a, W (diag a * k.val) ≠ 0 → ratios a ≤ B :=
  eventually_range (right_range_finite hw continuous_subtype_val)
    (fun W B ↦ ∀ a, W (diag a) ≠ 0 → ratios a ≤ B)
    (fun k ↦ neighbor_all (Whittaker_right hw k.val) hψ)

private lemma normalize (a : Fin n → Kˣ) (k : maxK n K) (hn : 0 < n) :
    ∃ z : Kˣ, let g := scalar (Fin n) z * (diag a * k.val)
      ‖lastRow g‖ ≤ 1 ∧ (detNorm g)⁻¹ ≤ diagWeight a ^ (2 * n) := by
  let l : Fin n := ⟨n - 1, by omega⟩
  let b := (fun _ ↦ (a l)⁻¹) * a
  refine ⟨(a l)⁻¹, ?_⟩
  dsimp only
  rw [← mul_assoc, ← diag_const, ← map_mul]
  constructor
  · have h : diag b ∈ mirab n K := by
      rw [mem_mirab]
      ext i
      rw [lastRow, val_diag, Matrix.vecMul_diagonal, eLast_apply]
      split
      · have : i = l := Fin.ext (by simp [l]; omega)
        simp [this, b]
      · rw [zero_mul]
    rw [lastRow_mul_of_mem_mirab h, ← rowSize_eq_norm]
    exact rowSize_lastRow_le_one k
  · rw [map_mul, detNorm_of_mem_maxK k.prop, mul_one,
      detNorm, MonoidHom.comp_apply, det_diag, ← map_inv, ← Finset.prod_inv_distrib, map_prod]
    apply le_trans _ (show ∏ _i : Fin n, diagWeight a ^ 2 ≤ _ from le_of_eq (by simp [pow_mul]))
    apply Finset.prod_le_prod₀
    · exact fun _ _ ↦ (uvol_pos _).le
    · intro i _
      rw [Pi.mul_apply, mul_inv_rev, inv_inv, map_mul, pow_two]
      exact mul_le_mul (by simpa [diagWeight_inv] using uvol_le_diagWeight a⁻¹ i)
        (uvol_le_diagWeight a l) (uvol_pos _).le (diagWeight_pos _).le

private lemma decay_of_growth (hn : 0 < n) (hg : Growth π n 0)
    (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π)
    (hc : ∀ z g, ‖W (scalar (Fin n) z * g)‖ = ‖W g‖) : LocalDecay W := by
  obtain ⟨B, hb, hb'⟩ := ((eventually_gt_atTop 0).and (ratios_bounded hw hψ)).exists
  obtain ⟨C, hC⟩ := hg.bound hψ hw zero_lt_one 1
  refine ⟨2 * n, fun J ↦ ⟨max 1 C * B^J, by positivity, fun a k ↦ ?_⟩⟩
  have hd := diagWeight_pos a
  by_cases h : W (diag a * k.val) = 0
  · rw [h, norm_zero, zero_mul]
    positivity
  rw [mul_right_comm (max 1 C)]
  apply mul_le_mul _ (pow_le_pow_left₀ (ratios_pos _).le (hb' k a h) _)
    (pow_nonneg (ratios_pos _).le _) (by positivity)
  obtain ⟨z, hz, hz'⟩ := normalize a k hn
  apply le_trans _ (mul_le_mul_of_nonneg_left hz' (by positivity))
  rw [← hc z, ← div_eq_mul_inv, le_div_iff₀ (detNorm_pos _)]
  simpa using (hC _ hz).trans (le_max_right 1 C)

lemma finiteDecay [ExponentBound K] {p : Irr K} {w : MGL p.rank K → ℂ}
    (hn : 0 < p.rank) (hp : p.Tempered) (hψ : ψ ≠ 1) (hw : w ∈ Whittaker ψ p.rep)
    (hc : ∀ z g, ‖w (scalar (Fin p.rank) z * g)‖ = ‖w g‖) : LocalDecay w :=
  decay_of_growth hn (growth_rep p rfl (fun s hs ↦ by rw [hp s hs, neg_zero]) _) hψ hw hc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
