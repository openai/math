module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Ember
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Stage
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Torque
import OAI.NumberTheory.Langlands.URep.UDiffBasic
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Coupled contraction on square-law types
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}
open scoped Analysis.Langlands.Frobenius

variable {X : UDual G} {d : ℝ}
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable [IsCompactLie G] (g : G)

private def swing : LieAlg G ≃ₗᵢ[ℝ] LieAlg G :=
  ⟨(Ad g).toLinearEquiv,norm_Ad g⟩

private lemma yaw_ang (h : Angular J) : Angular (yaw J g) := by
  refine ⟨fun x => h.skew _, ?_⟩
  intro ι _ b x
  refine (h.bracket (b.map (swing g)) (Ad g x)).trans ?_
  simp only [OrthonormalBasis.map_apply]
  have e y : swing g y = Ad g y := rfl
  simp only [e,← LieEquiv.map_lie,inner_Ad_Ad]
  rfl

private lemma yaw_sq (h : SquareLaw J X d) : SquareLaw (yaw J g) X d := by
  intro ι _ b v
  have n : X.ρ g⁻¹ * X.ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  have e x : X.ρ g⁻¹ * X.diff (swing g x) = X.diff x * X.ρ g⁻¹ := by
    have k : X.diff (swing g x) = X.ρ g * X.diff x * X.ρ g⁻¹ := X.urep.diff_Ad g x
    rw [k,← mul_assoc,← mul_assoc,n,one_mul]
  have a := congrArg (fun M => X.ρ g⁻¹ * M * X.ρ g) (h (b.map (swing g)) v)
  simp only [OrthonormalBasis.map_apply,Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc,mul_one,n] at a
  rw [← a]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← mul_assoc (X.ρ _),e,mul_assoc (X.diff (b i)),e,← mul_assoc (X.diff (b i)),
    mul_assoc _ _ (X.ρ g),n,mul_one]
  rfl

end

variable (J X) (v : Vertex → V)

private def pairB (p q : ℝ) (i j : Vertex) :=
  ∑ a, ∑ b, ⟪cord J v a, cord J v b⟫ •
    (baton X p i (axis G a) * baton X q j (axis G b))

private lemma cut_pair (p q : ℝ) (i j : Vertex) :
    pairB J X v p q i j =
    ∑ a, ∑ b, ⟪cord J v (i,a), cord J v (j,b)⟫ •
      (baton X p i (axis G (i,a)) * baton X q j (axis G (j,b))) := by
  rw [pairB,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type,Finset.sum_eq_single j]
    · intro k _ h
      simp [baton,Ne.symm h]
    · simp
  · intro k _ h
    simp [baton,Ne.symm h]
  · simp

private lemma pair_expand (p q : ℝ) (i j : Vertex) :
    pairB J X v p q i j =
      Torque.mixTerm J (axes G) X.diff (v i) (v j)
      + p • X.diff (Torque.drift J (axes G) (v i) (v j))
      + q • X.diff (Torque.drift J (axes G) (v j) (v i))
      + (q*p*⟪v i,v j⟫) • 1 := by
  rw [cut_pair]
  simp [Fintype.sum_option,cord,baton,Torque.mixTerm,Torque.drift,Finset.sum_add_distrib,
    Finset.smul_sum, smul_smul, mul_comm,mul_left_comm,mul_assoc,real_inner_comm]
  abel

private lemma pair_flip (p q : ℝ) (i j : Vertex) :
    (∑ a, ∑ b, ⟪cord J v a, cord J v b⟫ •
      (baton X p i (axis G b) * baton X q j (axis G a))) =
      pairB J X v p q i j := by
  rw [Finset.sum_comm,pairB]
  simp only [real_inner_comm]

private lemma pair_diag (ang : Angular J) (sq : SquareLaw J X d) (p) (i) :
    pairB J X v p p i i = ((p*p - d*(d+1))*‖v i‖^2) • 1 := by
  have s : Torque.Skew J := ang.skew
  have e : Torque.mixTerm J (axes G) X.diff (v i) (v i) = _ := sq (axes G) (v i)
  rw [pair_expand,e,s.zero,map_zero,smul_zero,add_zero,add_zero,real_inner_self_eq_norm_sq]
  module

private lemma pair_off (ang : Angular J) (sq : SquareLaw J X d) (i j) :
    pairB J X v (d+1) d i j = 0 := by
  rw [pair_expand]
  have k := Torque.joint_zero J (axes G) X.diff d ang (sq _) (v i) (v j)
  unfold Torque.joint at k
  rwa [add_comm 1 d] at k

private lemma cancel_jump (ang : Angular J) (sq : SquareLaw J X d) (i j) :
    jump X d i j (drift G v) 1 +
    ∑ a, ∑ b, ⟪cord J v a,cord J v b⟫ •
      jump X d i j (axis G a) (jump X d i j (axis G b) 1) = 0 := by
  simp only [jump,one_mul,mul_one,sub_mul,mul_sub,smul_sub,Finset.sum_sub_distrib]
  rw [pair_flip,pair_flip,← pairB,← pairB,pair_diag _ _ _ ang sq,pair_off _ _ _ ang sq,
    pair_diag _ _ _ ang sq]
  simp only [baton,drift,map_zero,zero_add]
  module

public theorem jumps : Jumps := by
  intro G _ _ _ V _ _ J X d ang sq g v i j
  exact cancel_jump _ _ _ (yaw_ang g ang) (yaw_sq g sq) i j

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
