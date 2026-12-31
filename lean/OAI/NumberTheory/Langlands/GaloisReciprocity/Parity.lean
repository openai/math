module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.Lines
import OAI.NumberTheory.Langlands.Param.Factors

/-!
# Parity reduction

From rational weight-zero inverse to general inverse. We use here the weak
forward theorem (selection) throughout. Instead of taking Tate powers and
one odd-weight auxiliary parameter, we simply take an auxiliary parameter
of any needed weight (via varying the label of the Hecke character).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}


variable (K e) in
/-- Additional formal laws for operations on global parameters:
adjunction and faithfulness for induction; tensor-dual adjunction. -/
class AdjRules : Prop where
  ind {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
    (a : MotionArc K e' e) (P : Param (ZF K e)) (Q : Param (ZF K e')) :
      (P.ind a.map).homDim Q = P.homDim (Q.comp a.map)
  ne {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}
    (a : MotionArc K e' e) {P : Param (ZF K e)} :
      P ≠ 0 → P.ind a.map ≠ 0
  mul (P Q R : Param (ZF K e)) :
    (P * Q).homDim R = P.homDim (R * Q.dual)

variable (K) in
class AdjAPI : Prop where
  rules {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) : AdjRules K e

attribute [instance] AdjAPI.rules

namespace AdjRules

variable [AdjAPI K] {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}


lemma ind_right (a : MotionArc K e' e) (P : Param (ZF K e)) (R : Param (ZF K e')) :
    R.homDim (P.ind a.map) = (R.comp a.map).homDim P := by
  rw [Param.homDim_comm,ind,Param.homDim_comm]

lemma ind_add (a : MotionArc K e' e) (P Q : Param (ZF K e)) :
    (P+Q).ind a.map = P.ind a.map + Q.ind a.map :=
  Param.ext_homDim (fun R _ => by simp [ind_right])

lemma ind_mono (a : MotionArc K e' e) (h : P ≤ Q) : P.ind a.map ≤ Q.ind a.map := by
  obtain ⟨_,rfl⟩ := exists_add_of_le h
  rw [ind_add]
  exact le_self_add

lemma le_res_ind (a : MotionArc K e' e) (P : Param (ZF K e)) :
    P ≤ (P.ind a.map).comp a.map := by
  induction P using Param.simple_induction with
  | zero => exact zero_le
  | simple P hs =>
    rw [hs.le_iff, ← ind, Param.homDim_self_pos_iff]
    exact ne _ hs.ne_zero
  | add _ _ h h' => rw [ind_add, Param.comp_add]; exact add_le_add h h'

lemma le_tensor_dual (h : Q ≠ 0) : P ≤ P * Q * Q.dual := by
  have he : 1 ≤ Q * Q.dual := by
    rw [Param.simple_one.le_iff, ← mul, one_mul,Param.homDim_self_pos_iff]
    exact h
  obtain ⟨R,hR⟩ := exists_add_of_le he
  rw [mul_assoc,hR,mul_add,mul_one]
  exact le_self_add

end AdjRules

variable [HasLoc K] [PeriodRings] [SatakeAPI K] [ArchAPI K] [LiftAPI K]
  [AdjAPI K] [BackwardZero K]

/-- Earlier-stage inverse result, over an imaginary quadratic field for unitary P. -/
lemma backwardZero_imag [WeakBase K] (hF : ImagQuad F) (ι : QpBar p ≃+* ℂ)
    (h : P.LAlg) (hu : P.Unitary) : AutImage ι P := by
  obtain ⟨a,_⟩ := MotionArc.exists_arc K (.id ℚ) e e
  have hu' : (P.ind a.map).Unitary := by
    simpa using ((Param.hasWeight_zero.mpr hu).ind a)
  obtain ⟨X,hX,hs⟩ := (BackwardZero.autImage ι (h.ind a) hu').res a
  refine (WeakBase.imag K e ι hF hX).select ?_
  rw [hs.aut_eq]
  exact AdjRules.le_res_ind a P

variable [Lines K] [Weak K]

/-- Rational step with an imaginary quadratic auxiliary field. -/
lemma parity_rat {d : ClosureHom ℚ ℚ} {T : Param (ZF K d)}
    (hF : ImagQuad F) (e : ClosureHom ℚ F) (ι : QpBar p ≃+* ℂ)
    (h : T.LAlg) : AutImage ι T := by
  induction T using Param.simple_induction with
  | zero => exact AutImage.zero
  | add _ _ h₁ h₂ =>
    obtain ⟨hL,hR⟩ := Param.lAlg_add.mp h
    exact (h₁ hL).add (h₂ hR)
  | simple T hs =>
    obtain ⟨w,hw⟩ := h.exists_hasWeight hs
    obtain ⟨X,P,hP⟩ := Lines.imag (K := K) e ι hF (-w)
    obtain ⟨a,_⟩ := MotionArc.exists_arc K d e e
    have hw' := hP.hasRadial.hasWeight.ind a
    have hne : P ≠ 0 := by
      rw [← Param.dim_pos_iff,hP.satake.dim,hP.dim]; exact Nat.one_pos
    have h0 : AutImage ι (T * (P.ind a.map)) :=
      BackwardZero.autImage ι (h.mul (hP.lAlg.ind a)) (by simpa using hw.mul hw')
    exact (h0.mul (hP.autImage.ind a).dual).of_le
      (AdjRules.le_tensor_dual (AdjRules.ne a hne))

lemma parity (hF : ImagQuad F) (e : ClosureHom ℚ F) : Backward K where
  autImage {E _ _ d _ _} ι {P} h := by
    obtain ⟨a,_⟩ := MotionArc.exists_arc K (.id ℚ) d d
    exact ((parity_rat hF e ι (h.ind a)).res a).of_le (AdjRules.le_res_ind a P)

end OAI.NumberTheory.Langlands.GaloisReciprocity
