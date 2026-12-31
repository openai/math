module

public import OAI.NumberTheory.Langlands.MGL.OpSize
import OAI.NumberTheory.Langlands.MaxK

/-!
# Diagonal action viewed through a marking

A line flag for the row-vector Mahler estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

open Matrix MGL

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

def HoldsLine (g : MGL n K) (z : Fin n → Kˣ) :=
  ∀ (i : Fin n) (x : Fin n → K), (∀ j < i, x j = 0) → x i ≠ 0 →
    ‖x i‖ * ‖(z i).val‖ ≤ rowSize (x ᵥ* (g * diag z).val) * groupSize g

variable [LocalFld K]

private lemma tilt (g : MGL n K) (x) (i) :
    ‖x i‖ ≤ rowSize (x ᵥ* g.val) * groupSize g := by
  have h := (rowSize_vecMul_le g⁻¹.val (x ᵥ* g.val)).trans
    (mul_le_mul_of_nonneg_left (opSize_le_groupSize _) (rowSize_nonneg _))
  rw [vecMul_vecMul,g.mul_inv,vecMul_one,groupSize_inv] at h
  exact (norm_le_rowSize ..).trans h


omit [LocalFld K] in
private lemma through (x : Fin n → K) z i :
    (x ᵥ* (MGL.diag z).val) i = x i * (z i).val := by
  exact vecMul_diagonal ..

lemma holdsLine_fixed (g : MGL n K) (z)
    (h : g * MGL.diag z = MGL.diag z * g) :
    HoldsLine g z := by
  intro i x _ _
  rw [h,Units.val_mul,← vecMul_vecMul,← norm_mul,← through]
  exact tilt ..

variable [IsUltrametricDist K]

private lemma sturdy (g u : MGL n K)
    (hu : opSize (u⁻¹.val - 1) < 1)
    (hd : g * u⁻¹ ∈ MGL.diag.range)
    {x} {i} (ne : x i ≠ 0) (hx : ∀ j < i, x j = 0) :
    ∃ j ≥ i, rowSize (x ᵥ* g.val) ≤ ‖(x ᵥ* g.val) j‖ := by
  let y := x ᵥ* g.val
  have ⟨j,_,bj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖y i‖)
    ⟨i,Finset.mem_univ _⟩
  have lead : rowSize y ≤ ‖y j‖ :=
    (rowSize_eq_norm y).trans_le <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun _ => bj _ (Finset.mem_univ _))
  refine ⟨j, le_of_not_gt fun bad => ?_, lead⟩
  have low : (y ᵥ* u⁻¹.val) j = 0 := by
    obtain ⟨a,e⟩ := hd
    unfold y
    rw [vecMul_vecMul,← Units.val_mul,← e,through,hx j bad,zero_mul]
  have pos : 0 < rowSize y :=
    pos_of_mul_pos_left ((norm_pos_iff.mpr ne).trans_le (tilt g x i)) (groupSize_pos g).le
  have small := ((norm_le_rowSize _ j).trans
    (rowSize_vecMul_le _ _)).trans_lt (mul_lt_of_lt_one_right pos hu)
  rw [vecMul_sub,vecMul_one,Pi.sub_apply,low,zero_sub,norm_neg] at small
  exact small.not_ge lead

lemma holdsLine_bend (g u : MGL n K)
    (hu : opSize (u⁻¹.val - 1) < 1)
    (hd : g * u⁻¹ ∈ MGL.diag.range)
    (z) (inc : Monotone fun i => ‖(z i : Kˣ).val‖) : HoldsLine g z := by
  intro i x hx ne
  obtain ⟨j,hj,k⟩ := sturdy g u hu hd ne hx
  refine (mul_le_mul_of_nonneg_right (tilt g x i) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (groupSize_pos _).le
  refine (mul_le_mul k (inc hj) (norm_nonneg _) (norm_nonneg _)).trans ?_
  rw [Units.val_mul,← vecMul_vecMul,← norm_mul,← through]
  exact norm_le_rowSize ..


open Filter Topology

omit [IsUltrametricDist K] in
lemma opNoise :
    ∀ᶠ u : MGL n K in 𝓝 1, opSize (u⁻¹.val - 1) < 1 := by
  have c : Continuous (fun u : MGL n K => opSize (u⁻¹.val - 1)) :=
    continuous_opSize.comp ((Units.continuous_val.comp continuous_inv).sub continuous_const)
  refine c.continuousAt.eventually (gt_mem_nhds ?_)
  simp only [inv_one,Units.val_one,sub_self]
  refine lt_of_le_of_lt (opSize_le _ (c:=0) le_rfl ?_) zero_lt_one
  simp [rowSize_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
