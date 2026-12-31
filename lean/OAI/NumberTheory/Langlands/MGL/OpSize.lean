module

public import OAI.NumberTheory.Langlands.MGL.Size
public import OAI.NumberTheory.Langlands.MGL.RowSize

import OAI.NumberTheory.Langlands.MaxK

/-!
# Operator norm bounds

Local field matrix size as operator norm on row vectors. In particular
submultiplicativity, transpose invariance and entry bounds.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MGL
open Matrix

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (A B : Matrix (Fin n) (Fin n) K)

omit [LocalFld K] in
private lemma div_bound {x : Fin n → K} {c : ℝ} (hc : 0 ≤ c)
    (h : rowSize (x ᵥ* A) ≤ rowSize x * c) :
    rowSize (x ᵥ* A) / rowSize x ≤ c := by
  by_cases hx : x = 0
  · simpa [hx] using hc
  exact (div_le_iff₀' (rowSize_pos hx)).mpr h

omit [LocalFld K] in
lemma opSize_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, rowSize (x ᵥ* A) ≤ rowSize x * c) :
    opSize A ≤ c :=
  ciSup_le fun x => div_bound A hc (h x)

private lemma le_sum (x : Fin n → K) :
    rowSize (x ᵥ* A) ≤ rowSize x * ∑ i, rowSize (A i) := by
  rw [vecMul_eq_sum, Finset.mul_sum]
  refine (rowSize_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [rowSize_smul]
  exact mul_le_mul_of_nonneg_right (norm_le_rowSize x i) (rowSize_nonneg _)

lemma opSize_le_sum : opSize A ≤ ∑ i, rowSize (A i) :=
  opSize_le A (Finset.sum_nonneg fun _ _ => rowSize_nonneg _) (le_sum A)

private lemma div_le (x : Fin n → K) :
    rowSize (x ᵥ* A) / rowSize x ≤ opSize A :=
  le_ciSup ⟨_, Set.forall_mem_range.mpr fun y =>
    div_bound A (Finset.sum_nonneg fun _ _ => rowSize_nonneg _) (le_sum A y)⟩ x

lemma opSize_nonneg : 0 ≤ opSize A := by simpa using div_le A 0

lemma rowSize_vecMul_le (x : Fin n → K) :
    rowSize (x ᵥ* A) ≤ rowSize x * opSize A := by
  by_cases hx : x = 0
  · simp [hx]
  exact (div_le_iff₀' (rowSize_pos hx)).mp (div_le ..)

lemma opSize_mul_le : opSize (A * B) ≤ opSize A * opSize B := by
  refine opSize_le _ (mul_nonneg (opSize_nonneg _) (opSize_nonneg _)) fun x => ?_
  rw [← vecMul_vecMul, ← mul_assoc]
  exact (rowSize_vecMul_le ..).trans
    (mul_le_mul_of_nonneg_right (rowSize_vecMul_le ..) (opSize_nonneg _))

lemma opSize_add_le : opSize (A + B) ≤ opSize A + opSize B := by
  refine opSize_le _ (add_nonneg (opSize_nonneg _) (opSize_nonneg _)) fun x => ?_
  rw [vecMul_add, mul_add]
  exact (rowSize_add_le ..).trans (add_le_add (rowSize_vecMul_le ..) (rowSize_vecMul_le ..))

lemma rowSize_le_opSize (i : Fin n) : rowSize (A i) ≤ opSize A := by
  have h := rowSize_vecMul_le A (Pi.single i 1)
  rw [single_vecMul, one_smul, rowSize_single, norm_one, one_mul] at h
  exact h

lemma entry_le_opSize (i j : Fin n) : ‖A i j‖ ≤ opSize A :=
  (norm_le_rowSize _ j).trans (rowSize_le_opSize A i)

lemma rowSize_mulVec_le (x : Fin n → K) :
    rowSize (A *ᵥ x) ≤ opSize A * rowSize x := by
  obtain ⟨y, hy, e⟩ := exists_rowSize_eq_norm_dotProduct (A *ᵥ x)
  rw [e, dotProduct_comm, dotProduct_mulVec]
  exact (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_right
    ((rowSize_vecMul_le ..).trans (mul_le_of_le_one_left (opSize_nonneg A) hy))
    (rowSize_nonneg _))

@[simp] lemma opSize_transpose : opSize Aᵀ = opSize A := by
  have h (C : Matrix (Fin n) (Fin n) K) : opSize Cᵀ ≤ opSize C := by
    refine opSize_le _ (opSize_nonneg _) fun x => ?_
    rw [vecMul_transpose, mul_comm]
    exact rowSize_mulVec_le ..
  exact (h A).antisymm (h Aᵀ)

lemma det_le_opSize : ‖A.det‖ ≤ opSize A ^ n := by
  apply (norm_det_le_prod_rowSize A).trans
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => rowSize_nonneg _)
      (fun i _ => rowSize_le_opSize A i)

@[fun_prop]
lemma continuous_opSize : Continuous (opSize (n := n) (K := K)) := by
  let d (C : Matrix (Fin n) (Fin n) K) := ∑ i, rowSize (C i)
  have hd : Continuous d := by unfold d; fun_prop
  have hd0 : d 0 = 0 := Finset.sum_eq_zero fun _ _ => rowSize_zero
  have h (C D : Matrix (Fin n) (Fin n) K) :
      opSize C ≤ opSize D + d (C - D) := by
    nth_rw 1 [← add_sub_cancel D C]
    exact (opSize_add_le ..).trans (add_le_add le_rfl (opSize_le_sum _))
  refine continuous_iff_continuousAt.mpr fun C => ?_
  have lo : Continuous fun D => opSize C - d (C - D) := by fun_prop
  have hi : Continuous fun D => opSize C + d (D - C) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun D => sub_le_iff_le_add.mpr (h C D)) (fun D => h D C)
  · simpa only [sub_self, hd0, sub_zero] using lo.tendsto C
  · simpa only [sub_self, hd0, add_zero] using hi.tendsto C

omit [LocalFld K] in
lemma opSize_diagonal_le (a : Fin n → K) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖a i‖ ≤ c) :
    opSize (diagonal a) ≤ c := by
  refine opSize_le _ hc fun x => ?_
  rw [mul_comm]
  refine rowSize_le_of_coord hc fun i => ?_
  rw [vecMul_diagonal, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

lemma opSize_le_mul {c : ℝ} (h : ∀ i j, ‖A i j‖ ≤ c) :
    opSize A ≤ (n : ℝ) ^ 2 * c := by
  apply (opSize_le_sum A).trans
  rw [sq, mul_assoc]
  have r (x : ℝ) : (n : ℝ) * x = ∑ _ : Fin n, x := by simp
  rw [r, r c]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.univ_sum_single (A i)]
  exact (rowSize_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    (rowSize_single ..).trans_le (h i j))

lemma opSize_le_ultra [IsUltrametricDist K] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A i j‖ ≤ c) :
    opSize A ≤ c := by
  refine opSize_le _ hc fun x => ?_
  rw [rowSize_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (rowSize_nonneg _) hc)).mpr fun j => ?_
  apply (norm_dotProduct_le x (fun i => A i j)).trans
  refine mul_le_mul_of_nonneg_left ?_ (rowSize_nonneg _)
  rw [rowSize_eq_norm]
  exact (pi_norm_le_iff_of_nonneg hc).mpr fun i => h i j

section

variable (g h : MGL n K)

@[fun_prop]
lemma continuous_groupSize : Continuous (groupSize (n := n) (K := K)) := by
  unfold groupSize; fun_prop

omit [LocalFld K] in
lemma groupSize_pos : 0 < groupSize g := zero_lt_one.trans_le (one_le_groupSize g)

omit [LocalFld K] in
lemma opSize_le_groupSize : opSize g.val ≤ groupSize g :=
  le_max_of_le_right (le_max_left ..)

lemma entry_le_groupSize (i j : Fin n) : ‖g.val i j‖ ≤ groupSize g :=
  (entry_le_opSize ..).trans (opSize_le_groupSize _)

omit [LocalFld K] in
lemma groupSize_le {c : ℝ} (hc : 1 ≤ c) (h₁ : opSize g.val ≤ c)
    (h₂ : opSize g⁻¹.val ≤ c) : groupSize g ≤ c :=
  max_le hc (max_le h₁ h₂)

lemma groupSize_mul_le : groupSize (g * h) ≤ groupSize g * groupSize h := by
  have H (x y : MGL n K) : opSize (x * y).val ≤ groupSize x * groupSize y :=
    (opSize_mul_le ..).trans (mul_le_mul (opSize_le_groupSize _) (opSize_le_groupSize _)
      (opSize_nonneg _) (groupSize_pos _).le)
  refine groupSize_le _ (one_le_mul_of_one_le_of_one_le (one_le_groupSize _)
    (one_le_groupSize _)) (H ..) ?_
  rw [mul_inv_rev g h, mul_comm (groupSize g)]
  simpa using H h⁻¹ g⁻¹

omit [LocalFld K] in
@[simp] lemma groupSize_one : groupSize (1 : MGL n K) = 1 :=
  groupSize_of_mem_maxK (maxK n K).one_mem

lemma groupSize_eq_one_iff : groupSize g = 1 ↔ g ∈ maxK n K := by
  refine ⟨fun hg => mem_maxK.mpr fun x => ?_, groupSize_of_mem_maxK⟩
  have hle (y) (p : MGL n K) (hp : groupSize p = 1) :
      rowSize (y ᵥ* p.val) ≤ rowSize y :=
    (rowSize_vecMul_le ..).trans (mul_le_of_le_one_right (rowSize_nonneg _)
      ((opSize_le_groupSize _).trans hp.le))
  refine (hle _ _ hg).antisymm ?_
  have := hle (x ᵥ* g.val) g⁻¹ ((groupSize_inv _).trans hg)
  rwa [vecMul_vecMul, Units.mul_inv, vecMul_one] at this

@[simp] lemma groupSize_transpose : groupSize (transpose g) = groupSize g := by
  change max 1 (max (opSize g.valᵀ) (opSize g⁻¹.valᵀ)) = _
  rw [opSize_transpose, opSize_transpose]
  rfl

@[simp] lemma groupSize_contragredient :
    groupSize (contragredient g) = groupSize g :=
  (groupSize_transpose g⁻¹).trans (groupSize_inv g)

omit [LocalFld K] in
lemma groupSize_diag_le (a : Fin n → Kˣ) {c : ℝ} (hc : 1 ≤ c)
    (ha : ∀ i, ‖(a i).val‖ ≤ c) (hb : ∀ i, ‖(a i)⁻¹.val‖ ≤ c) :
    groupSize (diag a) ≤ c :=
  groupSize_le _ hc (opSize_diagonal_le _ (zero_le_one.trans hc) ha)
    (opSize_diagonal_le _ (zero_le_one.trans hc) hb)

end

end OAI.NumberTheory.Langlands.MGL
