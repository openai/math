module
public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
public import OAI.Yamabe.Manifolds.Riemannian.Families
public import OAI.Yamabe.Elliptic.FirstOrderDef
public import OAI.Yamabe.Dirac.LeviCivitaDef
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Dirac.LeviCivita
import OAI.Yamabe.Dirac.DirectSum
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.AntiSelfDual.Operators
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.Bundle.SmoothConfigs
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative

namespace OAI

/-!
# Augmentation identities on smooth sections
-/

public section

noncomputable section

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Gauge

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Dirac Yamabe.Elliptic
open Function

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [RegularModel X ⊤]
variable {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤)
include E hB

/-! ## Smooth intertwiners -/

omit E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤] hB
    in
theorem targetIdentification_vSm :
    ((B.equationTarget.sum B.gaugeAlgebraBundle).hom (B.push fullSymbol.τ)).SmoothSection ⊤ (fun _ => targetIdentification.toContinuousLinearMap) :=
  fun _ => Bundle.smoothSectionWithin_intertwiner (fun _ _ => rfl)

omit E [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤] hB
    in
private theorem targetIdentification_symm_vSm :
    ((B.push fullSymbol.τ).hom (B.equationTarget.sum B.gaugeAlgebraBundle)).SmoothSection ⊤
      (fun _ => targetIdentification.symm.toContinuousLinearMap) :=
  fun _ => Bundle.smoothSectionWithin_intertwiner (fun _ _ => rfl)

omit E [TopologicalSpace X] [Space X] [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [RegularModel X ⊤] hB in
private theorem src_eq :
    B.push fullSymbol.ρ = ((B.push SpinGaugeGroup.rotRep).hom B.gaugeAlgebraBundle).sum B.positiveSpinors :=
  rfl

omit [RegularModel X ⊤] hB in
private theorem domainIdentification_pull
    {Y : Type} [TopologicalSpace Y] [Space Y] (f : Y → X)
    {θ : Y → Solder X E4}
    (hθ : (((tangentBundle X).hom (B.push SpinGaugeGroup.rotRep)).pull f).SmoothSection ⊤ (fun y => θ y (f y)))
    (hi : ∀ y, (θ y (f y)).IsInvertible) :
    ((B.configDifferences.hom (B.push fullSymbol.ρ)).pull f).SmoothSection ⊤ (fun y => domainIdentification (θ y) (f y)) := by
  rw [src_eq (B := B)]
  simp only [Bundle.configDifferences, domainIdentification, ← Bundle.hom_pull, ← Bundle.sum_pull]
  let P := (tangentBundle X).pull f
  let Q := (B.push SpinGaugeGroup.rotRep).pull f
  let R := B.gaugeAlgebraBundle.pull f
  have h : (P.hom Q).SmoothSection ⊤ (fun y => θ y (f y)) := hθ
  exact (((Bundle.smoothSection_compL Q P R).clm_flip).clm_apply (h.clm_inverse hi)).clm_prodMap
    (Bundle.smoothSection_clm_id (P := B.positiveSpinors.pull f))

section
variable {θ : Solder X E4} {A : Connection X AdjointGaugeGroup}
  (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)

include hθ

omit hB [RegularModel X ⊤] in
theorem domainIdentification_vSm :
    (B.configDifferences.hom (B.push fullSymbol.ρ)).SmoothSection ⊤ (domainIdentification θ) :=
  domainIdentification_pull (B := B) id (θ := fun _ => θ) (Solder.Regular.smoothSection hθ) (Solder.Regular.isInvertible hθ)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] hB in
theorem bijective_domainIdentification (x : X) : Bijective (domainIdentification θ x) := by
  have hi := (Solder.Regular.isInvertible hθ) x
  have hL : LeftInverse (inverseDomainIdentification θ x) (domainIdentification θ x) := fun u =>
    Prod.ext (ContinuousLinearMap.ext (fun e =>
      congrArg u.1 (hi.inverse_apply_self e))) rfl
  have hR : RightInverse (inverseDomainIdentification θ x) (domainIdentification θ x) := fun v =>
    Prod.ext (ContinuousLinearMap.ext (fun e =>
      congrArg v.1 (hi.self_apply_inverse e))) rfl
  exact ⟨hL.injective, hR.surjective⟩

omit [RegularModel X ⊤] hB in
theorem bijective_augmentedSymbol (x : X) (ξ : E →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    Bijective (augmentedSymbol θ x ξ) :=
  targetIdentification.symm.bijective.comp
    ((fullSymbol.principalSymbol_bij (P := B) hθ x ξ hξ).comp (bijective_domainIdentification hθ x))

include hA

omit hA in
theorem joinedConnection_isLC :
    Dirac.LeviCivitaCompatible SpinGaugeGroup.rotRep θ B (joinedConnection B θ A) :=
  leviCivitaCompatible_of_push SO4.full SpinGaugeGroup.rot hB hθ (push_rot_joinConn _ _)

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] hB hθ hA in
private theorem push_ga_joinedConnection :
    Connection.push SpinGaugeGroup.adGauge (joinedConnection B θ A) = Connection.ad AdjointGaugeGroup A := by
  unfold joinedConnection SpinGaugeGroup.adGauge
  rw [Connection.push_comp, push_adj_joinConn]
  rfl

/-! ## Identification of differential operators -/

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] hB hθ hA in
/-- Orbit derivative matches the negative-gradient Dirac operator. -/
theorem grad_orbitDerivative {v : X → GaugeAlgebra} {x : X}
    (_hv : B.gaugeAlgebraBundle.SmoothSectionAt 1 v x) :
    gradientSymbol.operator θ B (joinedConnection B θ A) v x = (domainIdentification θ x (orbitDerivative B A v x)).1 := by
  have h := AntiSelfDual.operatorWithin_grad θ SpinGaugeGroup.adGauge B (joinedConnection B θ A) v Set.univ x
  rw [push_ga_joinedConnection (θ := θ)] at h
  exact h

omit hA in
/-- In solder coordinates the augmented principal operator is exactly
the full Dirac operator. Local version for C¹ germs. -/
theorem full_augmentedOperator {u : Configuration X} {x : X}
    (hu : B.configDifferences.SmoothSectionAt 1 u x) :
    fullSymbol.operator θ B (joinedConnection B θ A) (fun y => domainIdentification θ y (u y)) x =
      targetIdentification (augmentedOperator B θ A u x) := by
  have hv : (B.push fullSymbol.ρ).SmoothSectionAt 1 (fun y => domainIdentification θ y (u y)) x :=
    Bundle.SmoothSectionAt.clm_apply ((domainIdentification_vSm hθ x).of_le le_top) hu
  refine (asdSymbol.prod_operatorWithin spinorCliffordPair.toCliffordAction θ (joinedConnection B θ A)
    (Set.mem_univ x) uniqueDiffOnLeaves_univ hv).trans ?_
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · have h := AntiSelfDual.operatorWithin_fst (r := SpinGaugeGroup.rot) (ρ := SpinGaugeGroup.adGauge)
      (θ := θ) (A := joinedConnection B θ A) (a := u.A)
      (Set.mem_univ x) uniqueDiffOnLeaves_univ (hB x) (hθ x)
      (joinedConnection_isLC hB hθ x) hu.A
    rw [push_ga_joinedConnection (θ := θ)] at h
    exact h
  · exact AntiSelfDual.operatorWithin_snd θ SpinGaugeGroup.rot SpinGaugeGroup.adGauge B (joinedConnection B θ A)
      (fun y => (domainIdentification θ y (u y)).1) Set.univ x

end

/-! ## Smooth families of first-order operators -/

section
variable {T : Type} [TopologicalSpace T] [Space T]
  {θ : T → Solder X E4} {A : T → Connection X AdjointGaugeGroup}
  (hθ : B.rotationBundle.SolderFamily ⊤ θ) (hA : B.adjointGaugeBundle.ConnectionFamily ⊤ A)

include hθ

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] hB in
private theorem slice_θ (t : T) : B.rotationBundle.SmoothSolder ⊤ (θ t) :=
  fun x => Solder.RegularFamilyWithin.regularWithin (hθ t x)

omit hB [RegularModel X ⊤] in
private theorem domainIdentification_fam :
    ((B.configDifferences.hom (B.push fullSymbol.ρ)).pull Prod.snd).SmoothSection ⊤
      (fun z : T × X => domainIdentification (θ z.1) z.2) :=
  domainIdentification_pull (B := B) Prod.snd (θ := fun z => θ z.1)
    (fun z => (hθ z.1 z.2).1)
    (fun z => Solder.Regular.isInvertible (slice_θ hθ z.1) z.2)

include hA

theorem joinedConnection_cFamSm :
    B.ConnectionFamily ⊤ (fun t => joinedConnection B (θ t) (A t)) :=
  Bundle.ConnectionFamily.joinConn
    (Solder.RegularFamily.cFam_leviCivita ⊤ hθ SO4.full hB.rotationBundle) hA (hB.of_le le_top)

private theorem isOpFamily_full :
    FirstOrderFamily B.configDifferences (B.push fullSymbol.τ)
      (fun t u => fullSymbol.operator (θ t) B (joinedConnection B (θ t) (A t))
        (fun y => domainIdentification (θ t) y (u y)))
      (fun t x ξ v => fullSymbol.principalSymbol (θ t) x ξ (domainIdentification (θ t) x v)) := by
  have hd := fullSymbol.adj.toEquivariantSymbol.firstOrderFamily hB (θ := θ) hθ (joinedConnection_cFamSm hB hθ hA)
  have hc := domainIdentification_fam hθ
  exact hd.pre (f := fun t => domainIdentification (θ t)) (hB.push _) hc.smoothSectionOn

theorem isOpFamily_augmentedOperator :
    FirstOrderFamily B.configDifferences (B.equationTarget.sum B.gaugeAlgebraBundle)
      (fun t => augmentedOperator B (θ t) (A t))
      (fun t => augmentedSymbol (θ t)) := by
  refine ((isOpFamily_full hB hθ hA).post_const (targetIdentification_symm_vSm (B := B))).of_eq hB.configDifferences ?_
  intro t _ x u hu
  exact (congrArg targetIdentification.symm (full_augmentedOperator (A := A t) hB (slice_θ hθ t) hu)).trans
    (targetIdentification.symm_apply_apply _)

theorem isOpFamily_principal :
    FirstOrderFamily B.configDifferences B.equationTarget
      (fun t => principalOp B (θ t) (A t))
      (fun t => principalSymbol (θ t)) :=
  (isOpFamily_augmentedOperator hB hθ hA).fst

theorem isOpFamily_row :
    FirstOrderFamily B.configDifferences B.gaugeAlgebraBundle
      (fun t => row B (θ t) (A t))
      (fun t => rowSymbol (θ t)) :=
  (isOpFamily_augmentedOperator hB hθ hA).snd

end

section
variable {θ : Solder X E4} {A : Connection X AdjointGaugeGroup}
  (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)

include hθ in
omit [FiniteDimensional ℝ E] [RegularModel X ⊤] hB in
private theorem const_θ : B.rotationBundle.SolderFamily ⊤ (fun _ : ℝ => θ) :=
  fun _ x => Solder.RegularFamilyWithin.const (hθ x)

include hA in
omit [FiniteDimensional ℝ E] [RegularModel X ⊤] hB in
private theorem const_A : B.adjointGaugeBundle.ConnectionFamily ⊤ (fun _ : ℝ => A) :=
  fun _ x => Bundle.ConnectionFamilyWithin.const (hA x)

include hθ hA

theorem joinedConnection_cSm :
    B.SmoothConnection ⊤ (joinedConnection B θ A) :=
  fun x => Bundle.ConnectionFamilyWithin.smoothConnectionWithin (A := fun _ : ℝ => joinedConnection B θ A)
    (joinedConnection_cFamSm hB (const_θ hθ) (const_A hA) 0 x)

theorem isOp_augmentedOperator :
    FirstOrder B.configDifferences (B.equationTarget.sum B.gaugeAlgebraBundle) (augmentedOperator B θ A) (augmentedSymbol θ) :=
  (isOpFamily_augmentedOperator hB (const_θ hθ) (const_A hA)).op (Set.mem_univ 0)

theorem isOp_principal :
    FirstOrder B.configDifferences B.equationTarget (principalOp B θ A) (principalSymbol θ) :=
  (isOp_augmentedOperator hB hθ hA).fst

theorem isOp_row :
    FirstOrder B.configDifferences B.gaugeAlgebraBundle (row B θ A) (rowSymbol θ) :=
  (isOp_augmentedOperator hB hθ hA).snd

omit hθ [FiniteDimensional ℝ E] in
theorem isOp_orbitDerivative :
    FirstOrder B.gaugeAlgebraBundle B.configDifferences (orbitDerivative B A) orbitSymbol := by
  have h : B.gaugeAlgebraBundle.SmoothConnection ⊤ (Connection.ad AdjointGaugeGroup A) := hA.ad (hB.adjointGaugeBundle.of_le le_top)
  have hd : FirstOrder B.gaugeAlgebraBundle ((tangentBundle X).hom B.gaugeAlgebraBundle) (B.gaugeAlgebraBundle.covariantDerivative (Connection.ad AdjointGaugeGroup A))
      (fun _ ξ v => ξ.smulRight v) := by
    constructor
    · exact fun {x _} hv =>
        Bundle.SmoothConnectionWithin.covariantDerivativeWithin (n := ⊤) (h x) (Set.mem_univ x) uniqueDiffOnLeaves_univ (hB.gaugeAlgebraBundle x) hv
    · exact fun hv hw => Bundle.covariantDerivativeWithin_add (Set.mem_univ _) uniqueDiffOnLeaves_univ hv hw
    · exact fun hf hv => Bundle.covariantDerivativeWithin_smul (Set.mem_univ _) uniqueDiffOnLeaves_univ (hB.gaugeAlgebraBundle _).1 hf hv
  exact hd.negative.pair (firstOrder_zero (Q := B.positiveSpinors))

end

end Yamabe.Gauge

end
end
end OAI
