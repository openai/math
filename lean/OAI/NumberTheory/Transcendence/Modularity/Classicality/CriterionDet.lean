module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
import OAI.NumberTheory.Transcendence.Modularity.Volume.Det
public import OAI.NumberTheory.Transcendence.Shared.Rank
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Rank bound by near low p-adic rank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open Matrix

private theorem detBound {K I : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype I] [DecidableEq I] {A B : Matrix I I K} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (ha : ∀ i j, ‖A i j‖ ≤ 1) (hd : ∀ i j, ‖A i j - B i j‖ ≤ ε) :
    ‖A.det‖ ≤ ε ^ (Fintype.card I - B.rank) := by
  let E := A - B
  let M (s : Finset I) := of (s.piecewise B.row E.row)
  have hb (i j) : ‖B i j‖ ≤ 1 := by
    rw [← sub_sub_cancel (A i j) (B i j)]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ha i j) ?_)
    rw [norm_neg]
    exact (hd i j).trans h1
  have : A.det = ∑ s, (M s).det := by
    conv => lhs; rw [show A = B + E by dsimp [E]; abel]
    exact detRowAlternating.toMultilinearMap.map_add_univ B.row E.row
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s _ => ?_
  by_cases h : (M s).det = 0
  · rw [h, norm_zero]
    positivity
  have li : LinearIndependent K (B.submatrix ((↑) : s → I) id).row := by
    convert! (linearIndependent_rows_of_det_ne_zero h).comp _
      (Subtype.val_injective (p := fun i => i ∈ s)) using 1
    ext i
    change _ = s.piecewise B.row E.row i.val _
    rw [Finset.piecewise_eq_of_mem _ _ _ i.property]
    rfl
  have hr : s.card ≤ B.rank := by
    rw [← Fintype.card_coe, linearIndependent_iff_card_eq_finrank_span.mp li, Set.finrank,
      ← rank_eq_finrank_span_row]
    exact rank_submatrix_le ..
  rw [← det_transpose, det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (IsUltrametricDist.norm_intCast_le_one ..)).trans ?_
  calc
    _ ≤ ∏ i, if i ∈ sᶜ then ε else 1 := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      change ‖s.piecewise B.row E.row i (σ i)‖ ≤ _
      simp only [Finset.mem_compl, ite_not]
      split
      · rw [Finset.piecewise_eq_of_mem _ _ _ ‹_›]
        apply hb
      rw [Finset.piecewise_eq_of_notMem _ _ _ ‹_›]
      apply hd
    _ ≤ _ := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_compl]
      exact pow_le_pow_of_le_one h0 h1 (by omega)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ)

theorem rank_lt_of_close {n : ℕ} (hn : 0 < n)
    {ε H : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hH : 0 ≤ H) (hlt : ε * (n * H)^2 < 1)
    {I J : Type*} [Fintype I] [Fintype J] {A B : Matrix I J ℂ}
    (ha : ∀ i j, ‖A i j‖ ≤ H) (hi : ∀ i j, ∃ z : ℤ, (z : ℂ) = A i j)
    (hd : ∀ i j, ‖ι.symm (A i j - B i j)‖ ≤ ε) (hr : 2 * B.rank ≤ n) :
    A.rank < n := by
  by_contra! h
  obtain ⟨u, v, hnz⟩ := (le_rank_iff_minor ..).mp h
  let a := A.submatrix u v
  let b := B.submatrix u v
  have ha' (i j) : ‖a i j‖ ≤ H := ha _ _
  have hi' (i j) : ∃ z : ℤ, (z : ℂ) = a i j := hi _ _
  have lower : 1 ≤ ‖(a.map ι.symm).det‖ * ‖a.det‖ := by
    rw [show a.map ι.symm = a.map (ιp p).symm by
      ext i j
      obtain ⟨z, hz⟩ := hi' i j
      simp only [map_apply, ← hz, map_intCast]]
    refine Volume.det_lower p a hnz (fun i j => ?_) (fun σ => ⟨1, fun i j => ?_⟩)
    · obtain ⟨z, hz⟩ := hi' i j
      rw [← hz]
      exact isIntegral_intCast z
    · obtain ⟨z, hz⟩ := hi' i j
      rw [Equiv.Perm.one_apply, ← hz, map_intCast]
  have arch : ‖a.det‖ ≤ (n * H)^n := by
    refine (Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) ha').trans ?_
    rw [nsmul_eq_mul, Fintype.card_fin, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have pad : ‖(a.map ι.symm).det‖ ≤ ε^(n - b.rank) := by
    rw [← rank_map b ι.symm.toRingHom]
    refine (detBound (B := b.map ι.symm) h0 h1 (fun i j => ?_) (fun i j => ?_)).trans ?_
    · obtain ⟨z, hz⟩ := hi' i j
      rw [map_apply, ← hz, map_intCast]
      exact IsUltrametricDist.norm_intCast_le_one _ _
    · rw [map_apply, map_apply, ← map_sub]
      exact hd _ _
    rw [Fintype.card_fin]
    exact le_rfl
  have rb : b.rank ≤ B.rank := rank_submatrix_le ..
  have h2 : 1 ≤ (ε^(n - b.rank) * (n * H)^n)^2 :=
    one_le_pow₀ (lower.trans (mul_le_mul pad arch (norm_nonneg _) (by positivity)))
  rw [mul_pow, ← pow_mul, pow_right_comm _ n 2] at h2
  apply (pow_lt_one₀ (by positivity) hlt hn.ne').not_ge
  rw [mul_pow]
  exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1 (by omega)) (by positivity))

/-- Cost comparison for `rank_lt_of_close`. -/
theorem saving (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, (p.val : ℝ)⁻¹ ^ (m^20) *
      ((m^64 : ℕ) * (m : ℝ) ^ (K * m^19))^2 < 1 := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) ((64+K)*2) hp).bound
      (by norm_num : (0 : ℝ) < 1/2), eventually_ge_atTop 1] with m h hm
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  have h' : (m : ℝ) ^ ((64+K)*2) < (p.val : ℝ)^m :=
    h.trans_lt (mul_lt_of_lt_one_left (by positivity) (by norm_num))
  rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one, Nat.cast_pow, ← pow_add, ← pow_mul,
    show m^20 = m * m^19 by ring, pow_mul (p.val : ℝ)]
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ h' (by positivity) (by positivity))
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by exact_mod_cast hm)
  rw [mul_right_comm (64+K), add_mul 64 K]
  gcongr
  exact Nat.le_mul_of_pos_right _ (by positivity)

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
