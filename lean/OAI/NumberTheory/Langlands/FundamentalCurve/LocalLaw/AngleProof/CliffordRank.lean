module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Scale

/-!
# Angular Clifford rank bound
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Module
open scoped RingTheory

variable {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)}
  (h : Angular J) (hc : Clifford J)

local notation "Op" => (V →L[ℝ] V)

private theorem scalar_sq (hc : Clifford J) {A} (ha : A ∈ LinearMap.range J) :
    ∃ t : ℝ, A * A = t • 1 := by
  obtain ⟨x,rfl⟩ := ha
  exact hc x

private theorem polar (hc : Clifford J) {A B}
    (ha : A ∈ LinearMap.range J) (hb : B ∈ LinearMap.range J) :
    ∃ t : ℝ, A * B + B * A = t • 1 := by
  obtain ⟨s,hs⟩ := scalar_sq hc ha
  obtain ⟨t,ht⟩ := scalar_sq hc hb
  obtain ⟨u,hu⟩ := scalar_sq hc (Submodule.add_mem _ ha hb)
  use u - s - t
  rw [sub_smul, sub_smul, ← hs, ← ht, ← hu, add_mul, mul_add, mul_add]
  abel

private def delta (A : Op) : Op →ₗ[ℝ] Op :=
  LinearMap.mulLeft ℝ A - LinearMap.mulRight ℝ A

private theorem delta_mul_mem (hc : Clifford J) {A B C} (ha : A ∈ LinearMap.range J)
    (hb : B ∈ LinearMap.range J) (hc' : C ∈ LinearMap.range J) :
    delta A (B * C) ∈ LinearMap.range J := by
  obtain ⟨s,hs⟩ := polar hc ha hb
  obtain ⟨t,ht⟩ := polar hc ha hc'

  change A * (B * C) - B*C*A ∈ _
  rw [show A * (B*C) - B*C*A = (A*B+B*A)*C - B*(A*C+C*A) by noncomm_ring,
    hs, ht, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hc') (Submodule.smul_mem _ _ hb)

private theorem delta_mem (h : Angular J) (hc : Clifford J) {A B}
    (ha : A ∈ LinearMap.range J) (hb : B ∈ LinearMap.range J) :
    delta A B ∈ LinearMap.range J := by
  obtain ⟨y,rfl⟩ := hb
  have hz : (2:ℝ) ≠ 0 := by norm_num
  rw [← Submodule.smul_mem_iff _ hz, ← map_smul, h.bracket (stdOrthonormalBasis ℝ _) y, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  exact delta_mul_mem hc ha ⟨_,rfl⟩ ⟨_,rfl⟩

include h hc in
private theorem regular {A} (ha : A ∈ LinearMap.range J) (hne : A ≠ 0)
    (D : Op) (hd : A * D = 0) : D = 0 := by
  obtain ⟨t,ht⟩ := scalar_sq hc ha
  have tn : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    apply hne
    obtain ⟨x,rfl⟩ := ha
    apply ContinuousLinearMap.ext
    intro v
    change J x v = 0
    rw [← inner_self_eq_zero (𝕜 := ℝ), h.skew]
    change -⟪v,(J x * J x) v⟫ = 0
    simp [ht]
  have : A * A * D = 0 := by rw [mul_assoc, hd, mul_zero]
  rw [ht, smul_mul_assoc, one_mul] at this
  exact (smul_eq_zero.mp this).resolve_left tn

variable [Nontrivial V]

/-- In dimension greater than three we can anticommute with three given operators. -/
private theorem anti (hc : Clifford J) (hd : 3 < finrank ℝ (LinearMap.range J))
    (P : Fin 3 → Op) (hp : ∀ i, P i ∈ LinearMap.range J) :
    ∃ D ∈ LinearMap.range J, D ≠ 0 ∧ ∀ i, P i * D = -(D * P i) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let g : Op →ₗ[ℝ] ℝ :=
    { toFun := fun A => ⟪v,A v⟫
      map_add' := fun A B => inner_add_right v (A v) (B v)
      map_smul' := fun t A => real_inner_smul_right v (A v) t }
  have hg : g 1 ≠ 0 := fun e => hv (inner_self_eq_zero.mp e)
  let f : LinearMap.range J →ₗ[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.pi fun i => g.comp (LinearMap.mulLeft ℝ (P i) + LinearMap.mulRight ℝ (P i)))
      |>.comp (LinearMap.range J).subtype
  have hf : ¬ Function.Injective f := by
    intro h
    apply hd.not_ge
    simpa using LinearMap.finrank_le_finrank_of_injective h
  rw [injective_iff_map_eq_zero] at hf
  push Not at hf
  obtain ⟨D,hD,hne⟩ := hf
  refine ⟨D,D.2, fun e => hne (Subtype.ext e), fun i => ?_⟩
  obtain ⟨t,ht⟩ := polar hc (hp i) D.2
  have e : g (P i * D + D * P i) = 0 := congrFun hD i
  rw [ht, map_smul, smul_eq_zero] at e
  rw [e.resolve_right hg, zero_smul] at ht
  exact eq_neg_of_add_eq_zero_left ht

include h hc

theorem rank_le : finrank ℝ (LinearMap.range J) ≤ 3 := by
  by_contra! hd
  obtain ⟨A,ha,na,_⟩ := anti hc hd (fun _ => 0) (fun _ => Submodule.zero_mem _)
  obtain ⟨B,hb,nb,hb'⟩ := anti hc hd (fun _ => A) (fun _ => ha)
  have hab : A * B ∈ LinearMap.range J := by
    have h2 : A * B - B * A ∈ _ := delta_mem h hc ha hb
    rw [← neg_eq_iff_eq_neg.mpr (hb' 0), sub_neg_eq_add, ← two_smul ℝ] at h2
    exact (Submodule.smul_mem_iff _ (show (2:ℝ) ≠ 0 by norm_num)).mp h2
  obtain ⟨D,_,nd,eq⟩ := anti hc hd ![A,B,A*B] (by
    intro i; fin_cases i
    · exact ha
    · exact hb
    · exact hab)
  have ad : A * D = -(D * A) := eq 0
  have bd : B * D = -(D * B) := eq 1
  have c : A * B * D = D * (A * B) := by
    rw [mul_assoc, bd, mul_neg, ← mul_assoc, ad, neg_mul, neg_neg, mul_assoc]
  have z : (2:ℝ) • (A * (B * D)) = 0 := by
    rw [two_smul, ← mul_assoc]
    nth_rw 2 [c]
    exact add_eq_zero_iff_eq_neg.mpr (eq 2)
  exact nd (regular h hc hb nb D (regular h hc ha na _ ((smul_eq_zero.mp z).resolve_left
    (by norm_num))))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof
