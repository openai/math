module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GUnits

/-!
# Conjugation of local principal levels

A condition number criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.GLq
open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Elementwise MatrixUltra

variable (q : Nat.Primes)

/-- Sup max norm on matrix entries. -/
def sm (g : GLq q) := ‖g.val‖

lemma entry_le_sm (g : GLq q) (i j) : ‖g i j‖ ≤ sm q g :=
  g.val.norm_entry_le_entrywise_sup_norm

lemma sm_pos (g : GLq q) : 0 < sm q g := norm_pos_iff.mpr g.ne_zero

@[simp] lemma sm_one : sm q 1 = 1 := by simp [sm]

lemma sm_mul_le (g h : GLq q) : sm q (g*h) ≤ sm q g * sm q h :=
  norm_mul_le g.val h.val

lemma exists_sm (g : GLq q) : ∃ i j, sm q g = ‖g i j‖ := by
  by_contra! h
  exact lt_irrefl _ ((Matrix.norm_lt_iff (sm_pos q g)).mpr (fun i j =>
    (entry_le_sm q g i j).lt_of_ne (h i j).symm))

lemma sm_le_iff (g : GLq q) (r : ℝ) :
    sm q g ≤ r ↔ ∀ i j, ‖g i j‖ ≤ r := by
  obtain ⟨i, j, e⟩ := exists_sm q g
  exact ⟨fun h u v => (entry_le_sm q g u v).trans h, fun h => e.le.trans (h i j)⟩

lemma exists_zpow_sm (g : GLq q) : ∃ k : ℤ, sm q g = r q ^ k := by
  obtain ⟨i, j, e⟩ := exists_sm q g
  have h := norm_pos_iff.mp ((sm_pos q g).trans_eq e)
  exact ⟨_, e.trans (norm_ordq q (Units.mk0 _ h))⟩

lemma inv_entry_norm (g : GLq q) (i j : Fin 2) :
    ‖g⁻¹ i j‖ = ‖g.det.val‖⁻¹ * ‖g j.rev i.rev‖ := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [norm_mul]

lemma sm_inv (g : GLq q) :
    sm q g⁻¹ = ‖g.det.val‖⁻¹ * sm q g := by
  apply le_antisymm
  · rw [sm_le_iff]
    intro i j
    rw [inv_entry_norm]
    exact mul_le_mul_of_nonneg_left (entry_le_sm ..) (by positivity)
  · obtain ⟨i, j, e⟩ := exists_sm q g
    simpa only [Fin.rev_rev, inv_entry_norm, ← e] using entry_le_sm q g⁻¹ j.rev i.rev

lemma det_norm (g : GLq q) :
    ‖g.det.val‖ = sm q g / sm q g⁻¹ := by
  rw [eq_div_iff (sm_pos q g⁻¹).ne', sm_inv,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr g.det.ne_zero)]

lemma val_z_mul (u : ℚ_[q]ˣ) (g : GLq q) :
    (z q u * g).val = u.val • g.val := by
  ext i j
  fin_cases i <;> simp [mul_apply, Fin.sum_univ_two]

lemma sm_z_mul (u : ℚ_[q]ˣ) (g : GLq q) :
    sm q (z q u * g) = ‖u.val‖ * sm q g := by
  rw [sm, val_z_mul, norm_smul, sm]

@[simp] lemma sm_z (u : ℚ_[q]ˣ) : sm q (z q u) = ‖u.val‖ := by
  simpa using sm_z_mul q u 1

/-- Condition number. -/
def condNum (g : GLq q) := sm q g * sm q g⁻¹

lemma one_le_condNum (g : GLq q) : 1 ≤ condNum q g := by
  simpa [condNum] using sm_mul_le q g g⁻¹

lemma condNum_pos (g : GLq q) : 0 < condNum q g :=
  zero_lt_one.trans_le (one_le_condNum q g)

@[simp] lemma condNum_inv (g : GLq q) : condNum q g⁻¹ = condNum q g := by simp [condNum, mul_comm]

@[simp] lemma condNum_one : condNum q 1 = 1 := by simp [condNum]

lemma condNum_mul_le (g h : GLq q) : condNum q (g*h) ≤ condNum q g * condNum q h := by
  unfold condNum
  rw [mul_inv_rev, mul_mul_mul_comm (sm q g), mul_comm (sm q g⁻¹)]
  exact mul_le_mul (sm_mul_le ..) (sm_mul_le ..) (sm_pos ..).le
    (mul_nonneg (sm_pos ..).le (sm_pos ..).le)

@[simp] lemma condNum_z (u : ℚ_[q]ˣ) : condNum q (z q u) = 1 := by
  simp [condNum, ← map_inv]

lemma mem_K_sm_eq (g : GLq q) :
    g ∈ K q ↔ sm q g = 1 ∧ sm q g⁻¹ = 1 := by
  rw [mem_K, ← sm_le_iff, det_norm, div_eq_one_iff_eq (sm_pos q g⁻¹).ne']
  have h := one_le_condNum q g
  unfold condNum at h
  have := sm_pos q g
  constructor
  · rintro ⟨h1, e⟩
    rw [← e] at h ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, e⟩; simp [h1,e]

lemma sm_of_mem_K {g : GLq q} (hg : g ∈ K q) : sm q g = 1 :=
  ((mem_K_sm_eq q g).mp hg).1

lemma condNum_of_mem_K {g : GLq q} (hg : g ∈ K q) : condNum q g = 1 := by
  simp [condNum, sm_of_mem_K q hg, sm_of_mem_K q (inv_mem hg)]

lemma mem_K_sm (g : GLq q) :
    g ∈ K q ↔ sm q g ≤ 1 ∧ sm q g⁻¹ ≤ 1 := by
  rw [mem_K_sm_eq]
  refine ⟨fun h => ⟨h.1.le, h.2.le⟩, ?_⟩
  rintro ⟨h1,h2⟩
  exact ⟨h1.antisymm ((one_le_condNum q g).trans (mul_le_of_le_one_right (sm_pos ..).le h2)),
    h2.antisymm ((one_le_condNum q g).trans (mul_le_of_le_one_left (sm_pos ..).le h1))⟩

lemma mem_Kp_norm (m) (g : GLq q) :
    g ∈ Kp q m ↔ ‖g.det.val‖ = 1 ∧ ‖g.val - 1‖ ≤ r q ^ m := by
  have hm := pow_pos (r_pos q) m
  rw [mem_Kp, mem_K, ← sm_le_iff]
  change ((_ ∧ _) ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ _) ↔ _
  rw [← Matrix.norm_le_iff hm.le, and_assoc, and_iff_right_iff_imp]
  rintro ⟨-,h⟩
  unfold sm
  rw [← sub_add_cancel g.val 1]
  exact (IsUltrametricDist.norm_add_le_max ..).trans <|
    max_le (h.trans (r_pow_le ..)) (by simp)

private lemma test (m : ℕ) (i : Fin 2) :
    ∃ k ∈ Kp q m, ∀ A B : Matrix (Fin 2) (Fin 2) ℚ_[q], ∀ s t,
      ‖(A * (k.val - 1) * B) s t‖ = ‖A s i.rev‖ * r q ^ m * ‖B i t‖ := by
  let c : ℚ_[q] := (q.val : ℚ_[q]) ^ m
  have h : ‖c‖ = r q ^ m := by rw [← norm_q, ← norm_pow]
  fin_cases i
  · refine ⟨l q c, (l_mem_Kp ..).mpr h.le, ?_⟩
    simp [mul_apply, Fin.sum_univ_two, norm_mul, h]
  · refine ⟨n q c, (n_mem_Kp ..).mpr h.le, ?_⟩
    simp [mul_apply, Fin.sum_univ_two, norm_mul, h]

private lemma dev_conj (g k : GLq q) :
    (g⁻¹ * k * g).val - 1 = g⁻¹.val * (k.val - 1) * g.val := by
  rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, ← Units.val_mul g⁻¹ g, inv_mul_cancel,
    Units.val_one]

/-- A criterion for power containment of conjugated principal sets. -/
theorem conj_Kp_le (g : GLq q) (d e : ℕ) :
    (∀ k ∈ Kp q e, g⁻¹ * k * g ∈ Kp q d) ↔
      condNum q g * (r q)^e ≤ (r q)^d := by
  constructor
  · intro h
    obtain ⟨i,j,hij⟩ := exists_sm q g
    obtain ⟨k, hk, hk'⟩ := test q e i
    have hh := ((mem_Kp_norm ..).mp (h k hk)).2
    rw [dev_conj, Matrix.norm_le_iff (pow_pos (r_pos q) d).le] at hh
    specialize hh j.rev j
    rw [hk', inv_entry_norm, Fin.rev_rev, Fin.rev_rev, ← hij, ← sm_inv] at hh
    rwa [condNum, mul_assoc, mul_comm (sm q g)]
  · intro h k hk
    rw [mem_Kp_norm] at hk ⊢
    constructor
    · rw [map_mul, map_mul, map_inv, mul_comm g.det⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      exact hk.1
    · rw [dev_conj]
      rw [condNum, mul_assoc, mul_comm (sm q g)] at h
      apply (norm_mul_le ..).trans
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_right _ (sm_pos ..).le
      apply (norm_mul_le ..).trans
      exact mul_le_mul_of_nonneg_left hk.2 (sm_pos ..).le

end OAI.NumberTheory.Transcendence.Modularity.GLq
