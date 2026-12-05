module

public import OAI.Yamabe.Monopole.Linearization
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
import OAI.Yamabe.Manifolds.Bundle.Projections
import OAI.Yamabe.Manifolds.Bundle.SmoothConfigs
import OAI.Yamabe.Monopole.EquationAlgebra
import OAI.Yamabe.Monopole.DualityComponents
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Dirac.Covariance
import OAI.Yamabe.Dirac.MatterAdjoint
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Manifolds.Alternating.Wedge
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.Bundle.FamilyCurvature
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Regularity of the monopole operator

Work in families first, taking constant parameters as a special case.
Use the parameter regularity of covariant derivatives and curvature,
and fiberwise tensorial contractions from the representation package,
to get regularity of the nonlinear operator. For its linearization we
can exploit the polynomial dependence on the connection: difference
formulas reduce to already-handled cases. Finally, after decomposing off
the principal part, the remainder is smooth as a nonlinear bundle map;
test it on tautological families with extra parameters.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [RegularModel X ⊤] [FiniteDimensional ℝ E]

variable {B : Bundle X SpinGaugeGroup} {s : Set X} {x : X} {n : ℕ∞}

/-! ## Two pointwise identities -/

section
variable {q : Equation X} {A : Connection X AdjointGaugeGroup} {v : X → Spinor}
  {a : X → TangentFiber X →L[ℝ] GaugeAlgebra}

omit [FiniteDimensional ℝ E] in
private theorem dPlus_polarize (q : Equation X)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin 1 A s x)
    (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 a s x) :
    dPlusW B q.solderForm A a s x = (2⁻¹:ℝ) •
      (q.FplusWithin B (A + a) s x - q.FplusWithin B (A + (-a)) s x) := by
  have hn : dPlusW B q.solderForm A (-a) s x = -dPlusW B q.solderForm A a s x := by
    simpa only [neg_one_smul] using
      dPlusW_smul (θ := q.solderForm) (A := A) hx hs hB ha (-1)
  have hc : GaugeAlgebra.curvTerm ((-a) x) = GaugeAlgebra.curvTerm (a x) := by
    unfold GaugeAlgebra.curvTerm
    rw [Pi.neg_apply, Alternating.of1_neg, Alternating.wedge_neg_left, Alternating.wedge_neg_right, neg_neg]
  have hm : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin 1 (-a) s x := ha.neg
  rw [Equation.FplusWithin_add hx hs hB hA ha, Equation.FplusWithin_add hx hs hB hA hm, hn, hc,
    add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem diracTerm_eq_sub :
    Spinor.diracTerm (q.solderForm x) (ContinuousLinearMap.prod 0 (a x)) (v x) =
      q.diracWithin B (A + a) v s x - q.diracWithin B A v s x := by
  have hc : q.conn (A + a) = q.conn A + joinConn 0 a := by
    simpa only [Equation.conn, add_zero] using joinConn_add q.rotationConnection 0 A a
  unfold Spinor.diracTerm Equation.diracWithin Dirac.operatorWithin
  rw [hc, Connection.push_add, Bundle.covariantDerivativeWithin_add_conn, map_add, add_sub_cancel_left,
    ← Dirac.contract_apply]
  rfl

end

section Families

variable {T : Type} [TopologicalSpace T] [Space T]
  {q : T → Equation X} {θ : T → Solder X E4}
  {A : T → Connection X AdjointGaugeGroup} {v : T → X → Spinor} {z dz : T → Configuration X}
  {a : T → X → TangentFiber X →L[ℝ] GaugeAlgebra} {p : T}

/-! ## Operators -/

omit [FiniteDimensional ℝ E] in
theorem Equation.vw_nablaW_fam
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hα : B.rotationBundle.ConnectionFamilyWithin n (fun t => (q t).rotationConnection) s p x)
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin n A s p x)
    (hv : (B.positiveSpinors.pull Prod.snd).SmoothSectionWithin (n+1)
      (fun y => v y.1 y.2) (Prod.snd ⁻¹' s) (p, x)) :
    (((tangentBundle X).hom B.positiveSpinors).pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).nablaW B (A y.1) (v y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  have hc : B.ConnectionFamilyWithin n (fun t => (q t).conn (A t)) s p x :=
    hα.joinConn hA hx hs (hB.of_le le_top)
  exact (hc.push SpinGaugeGroup.pos hx hs (hB.of_le le_top)).covariantDerivativeWithin hx hs hB.positiveSpinors hv

theorem Equation.vw_diracWithin_fam
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SolderFamilyWithin n (fun t => (q t).solderForm) s p x)
    (hα : B.rotationBundle.ConnectionFamilyWithin n (fun t => (q t).rotationConnection) s p x)
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin n A s p x)
    (hv : (B.positiveSpinors.pull Prod.snd).SmoothSectionWithin (n+1)
      (fun y => v y.1 y.2) (Prod.snd ⁻¹' s) (p, x)) :
    (B.negativeSpinors.pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).diracWithin B (A y.1) (v y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  have hc := Dirac.matter_adj.toEquivariantSymbol.vw_contract
    (P := B.pull Prod.snd) (R := (tangentBundle X).pull Prod.snd)
    hθ.smoothSectionWithin hθ.regularWithin.isInvertible
  exact hc.clm_apply (Equation.vw_nablaW_fam hx hs hB hα hA hv)

theorem Equation.vw_FplusWithin_fam
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SolderFamilyWithin n (fun t => (q t).solderForm) s p x)
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin (n+1) A s p x) :
    (B.selfDualForms.pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).FplusWithin B (A y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  have hc := DualityComponents.vw_plusVia (U := (tangentBundle X).pull Prod.snd)
    (P := B.rotationBundle.pull Prod.snd) (Q := B.gaugeAlgebraBundle.pull Prod.snd)
    hθ.smoothSectionWithin hθ.regularWithin.isInvertible
  exact hc.clm_apply (hA.curvatureWithin n hx hs hB.adjointGaugeBundle)

theorem Equation.vw_FminusWithin_fam
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SolderFamilyWithin n (fun t => (q t).solderForm) s p x)
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin (n+1) A s p x) :
    (B.antiSelfDualForms.pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).FminusWithin B (A y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  have hc := DualityComponents.vw_minusVia (U := (tangentBundle X).pull Prod.snd)
    (P := B.rotationBundle.pull Prod.snd) (Q := B.gaugeAlgebraBundle.pull Prod.snd)
    hθ.smoothSectionWithin hθ.regularWithin.isInvertible
  exact hc.clm_apply (hA.curvatureWithin n hx hs hB.adjointGaugeBundle)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem prescription_nw_fam (hq : Equation.RegularFamilyOn B.rotationBundle q s)
    (hx : x ∈ s) :
    (B.positiveSpinors.pull Prod.snd).SmoothFiberMapWithin (B.selfDualForms.pull Prod.snd) ⊤
      (fun y => (q y.1).prescription y.2) (Prod.snd ⁻¹' s) (p, x) :=
  Prescription.SmoothEquivariantOn.smooth_comb (B := B.pull Prod.snd) hq.prescription (p,x) hx

private theorem out_pair {a : T × X → DualityComponents GaugeAlgebra} {b : T × X → Spinor}
    (ha : (B.selfDualForms.pull Prod.snd).SmoothSectionWithin n a (Prod.snd ⁻¹' s) (p, x))
    (hb : (B.negativeSpinors.pull Prod.snd).SmoothSectionWithin n b (Prod.snd ⁻¹' s) (p, x)) :
    (B.equationTarget.pull Prod.snd).SmoothSectionWithin n (fun y => (a y, b y)) (Prod.snd ⁻¹' s) (p, x) := by
  unfold Bundle.equationTarget
  rw [← Bundle.sum_pull]
  exact ha.prodMk hb

theorem Equation.RegularFamilyOn.vw_operatorWithin
    (hq : Equation.RegularFamilyOn B.rotationBundle q s)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hz : B.ConfigFamilyWithin (n+1) z s p x) :
    (B.equationTarget.pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).operatorWithin B (z y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  have hθ := (hq.solder p x hx).of_le (show n ≤ ⊤ from le_top)
  have hplus := Equation.vw_FplusWithin_fam hx hs (hB x hx) hθ hz.A
  have hr := ((prescription_nw_fam hq hx).of_le le_top).apply
    (hz.v.of_le (show n ≤ n+1 from le_self_add))
  have hD := Equation.vw_diracWithin_fam (q := q) (v := fun t => (z t).v)
    hx hs (hB x hx) hθ ((hq.alpha p x hx).of_le le_top)
    (hz.A.of_le le_self_add) hz.v
  unfold Equation.operatorWithin
  exact out_pair (hplus.sub hr) hD

private theorem fam_slice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorBundle X V} {f : T × X → V}
    (h : (P.pull Prod.snd).SmoothSectionWithin n f (Prod.snd ⁻¹' s) (p, x)) :
    P.SmoothSectionWithin n (fun y => f (p,y)) s x :=
  h.pull (p := Prod.mk p) (smoothWithin_const.prodMk smoothWithin_id) (fun _ h => h)

theorem vw_dPlusW_fam
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SolderFamilyWithin n θ s p x)
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin (n+1) A s p x)
    (ha : (((tangentBundle X).hom B.gaugeAlgebraBundle).pull Prod.snd).SmoothSectionWithin (n+1)
      (fun y => a y.1 y.2) (Prod.snd ⁻¹' s) (p, x)) :
    (B.selfDualForms.pull Prod.snd).SmoothSectionWithin n
      (fun y => dPlusW B (θ y.1) (A y.1) (a y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  let q : T → Equation X := fun t => ⟨θ t, 0, 0⟩
  have hp : B.adjointGaugeBundle.ConnectionFamilyWithin (n+1) (fun t => A t + a t) s p x := hA.add ha
  have hm : B.adjointGaugeBundle.ConnectionFamilyWithin (n+1) (fun t => A t + (-a t)) s p x := hA.add ha.neg
  have hvp := Equation.vw_FplusWithin_fam (q := q) hx hs hB hθ hp
  have hvm := Equation.vw_FplusWithin_fam (q := q) hx hs hB hθ hm
  refine ((hvp.sub hvm).const_smul (2⁻¹:ℝ)).congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [eventually_mem_nhdsWithin, hA.eventually hs hB.adjointGaugeBundle, hp.eventually hs hB.adjointGaugeBundle,
      (Bundle.tendsto_snd_famW p).eventually hB.eventually] with y hy hA' hp' hB'
  have ha' := hp'.smoothConnectionWithin.sub hA'.smoothConnectionWithin
  rw [add_sub_cancel_left] at ha'
  exact dPlus_polarize (q y.1) hy hs hB' (hA'.smoothConnectionWithin.of_le le_add_self) (ha'.of_le le_add_self)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem configuration_fst
    (h : (B.configDifferences.pull Prod.snd).SmoothSectionWithin n (fun y => dz y.1 y.2) (Prod.snd ⁻¹' s) (p,x)) :
    (((tangentBundle X).hom B.gaugeAlgebraBundle).pull Prod.snd).SmoothSectionWithin n
      (fun y => (dz y.1).A y.2) (Prod.snd ⁻¹' s) (p, x) :=
  SmoothWithin.fst h

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem configuration_snd
    (h : (B.configDifferences.pull Prod.snd).SmoothSectionWithin n (fun y => dz y.1 y.2) (Prod.snd ⁻¹' s) (p,x)) :
    (B.positiveSpinors.pull Prod.snd).SmoothSectionWithin n (fun y => (dz y.1).v y.2) (Prod.snd ⁻¹' s) (p, x) :=
  SmoothWithin.snd h

theorem Equation.RegularFamilyOn.vw_linearizationWithin
    (hq : Equation.RegularFamilyOn B.rotationBundle q s)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hz : B.ConfigFamilyWithin (n+1) z s p x)
    (hdz : (B.configDifferences.pull Prod.snd).SmoothSectionWithin (n+1)
      (fun y => dz y.1 y.2) (Prod.snd ⁻¹' s) (p, x)) :
    (B.equationTarget.pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).linearizationWithin B (z y.1) (dz y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  have ha := configuration_fst hdz
  have hv := configuration_snd hdz
  have hA : B.adjointGaugeBundle.ConnectionFamilyWithin n (fun t => (z t).A) s p x := hz.A.of_le le_self_add
  have hp : B.adjointGaugeBundle.ConnectionFamilyWithin n (fun t => (z t).A + (dz t).A) s p x :=
    hA.add (ha.of_le le_self_add)
  have hθ := (hq.solder p x hx).of_le (show n ≤ ⊤ from le_top)
  have hα := (hq.alpha p x hx).of_le (show n ≤ ⊤ from le_top)
  have hd := vw_dPlusW_fam (a := fun t => (dz t).A) hx hs (hB x hx) hθ hz.A ha
  have hr := ((prescription_nw_fam hq hx).fiberDeriv_apply (show n+1 ≤ ⊤ from le_top)).apply
    ((hz.v.prodMk hv).of_le le_self_add)
  have hD := Equation.vw_diracWithin_fam (q := q) (v := fun t => (dz t).v) hx hs (hB x hx) hθ hα hA hv
  have ht : (B.negativeSpinors.pull Prod.snd).SmoothSectionWithin n
      (fun y => Spinor.diracTerm ((q y.1).solderForm y.2)
        (ContinuousLinearMap.prod 0 ((dz y.1).A y.2)) ((z y.1).v y.2))
      (Prod.snd ⁻¹' s) (p,x) := by
    have h1 := Equation.vw_diracWithin_fam (q := q) (v := fun t => (z t).v) hx hs (hB x hx) hθ hα hp hz.v
    have h2 := Equation.vw_diracWithin_fam (q := q) (v := fun t => (z t).v) hx hs (hB x hx) hθ hα hA hz.v
    exact (h1.sub h2).congr_of_mem (fun _ _ => diracTerm_eq_sub) hx
  unfold Equation.linearizationWithin
  exact out_pair (hd.sub hr) (hD.add ht)

theorem vw_principalWithin_fam
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SolderFamilyWithin ⊤ θ s p x)
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin (n+1) A s p x)
    (hdz : (B.configDifferences.pull Prod.snd).SmoothSectionWithin (n+1)
      (fun y => dz y.1 y.2) (Prod.snd ⁻¹' s) (p, x)) :
    (B.equationTarget.pull Prod.snd).SmoothSectionWithin n
      (fun y => principalWithin B (θ y.1) (A y.1) (dz y.1) s y.2)
      (Prod.snd ⁻¹' s) (p, x) := by
  let q : T → Equation X := fun t => ⟨θ t, (θ t).leviCivitaWithin B.rotationBundle s, 0⟩
  have hα : B.rotationBundle.ConnectionFamilyWithin n (fun t => (q t).rotationConnection) s p x :=
    Solder.RegularFamilyWithin.cFam_leviCivitaWithin n (hθ.of_le le_top) SO4.full hx hs hB.rotationBundle
  have hθ' := hθ.of_le (show n ≤ ⊤ from le_top)
  have hd := vw_dPlusW_fam (a := fun t => (dz t).A) hx hs hB hθ' hA (configuration_fst hdz)
  have hD := Equation.vw_diracWithin_fam (q := q) (v := fun t => (dz t).v)
    hx hs hB hθ' hα (hA.of_le le_self_add) (configuration_snd hdz)
  exact out_pair hd hD

/-! ## The zeroth-order part as a bundle map -/

/-- The zeroth-order part applied to a varying section. This loses a
derivative here, but testing on smooth enough sections suffices. -/
private theorem zero_eval (hq : Equation.RegularFamilyOn B.rotationBundle q s)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hA : B.adjointGaugeBundle.ConnectionFamilyOn (n+1) A s)
    (hz : (B.configDifferences.pull Prod.snd).SmoothSectionWithin (n+1)
      (fun y => z y.1 y.2) (Prod.snd ⁻¹' s) (p, x)) :
    (B.equationTarget.pull Prod.snd).SmoothSectionWithin n
      (fun y => (q y.1).zeroW B (A y.1) s y.2 (z y.1 y.2))
      (Prod.snd ⁻¹' s) (p, x) := by
  have hc : B.ConfigFamilyWithin (n+1) (fun t => Configuration.pair (A t) 0 + z t) s p x :=
    ⟨(hA p x hx).add (configuration_fst hz), Bundle.smoothSectionWithin_zero.add (configuration_snd hz)⟩
  have hop := hq.vw_operatorWithin hx hs hB hc
  have hp := vw_principalWithin_fam hx hs (hB x hx) (hq.solder p x hx) (hA p x hx) hz
  refine (hop.sub hp).congr_of_eventuallyEq_of_mem ?_ hx
  have hg : (B.configDifferences.pull Prod.snd).RegularWithin (n+1) (Prod.snd ⁻¹' s) (p,x) :=
    ((hB x hx).configDifferences.of_le le_top).pull smoothWithin_snd (fun _ h => h)
  filter_upwards [eventually_mem_nhdsWithin, hz.eventually hg] with y hy hz'
  rw [Equation.operatorWithin_eq_principalWithin_add (z := z y.1) (show y.2 ∈ s from hy) hs (hB y.2 hy)
      ((hA y.1 y.2 hy).smoothConnectionWithin.of_le le_add_self)
      ((fam_slice (p := y.1) (x := y.2) hz').of_le le_add_self),
    add_sub_cancel_left]

/-- Test smoothness of a fiberwise map on families with arbitrary further parameters.
Works even if we lose one derivative in applying the map. -/
private theorem no_of_test
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : VectorBundle X V} {Q : VectorBundle X W} {f : T × X → V → W}
    (hP : P.RegularOn (n+1) s) (hQ : Q.RegularOn n s)
    (test : ∀ (Z : Type) [TopologicalSpace Z] [Space Z] (g : Z → T), Smooth ⊤ g →
      ∀ (u : Z) (x : X), x ∈ s → ∀ (z : Z → X → V),
      (P.pull Prod.snd).SmoothSectionWithin (n+1)
        (fun y => z y.1 y.2) (Prod.snd ⁻¹' s) (u,x) →
      (Q.pull Prod.snd).SmoothSectionWithin n
        (fun y => f (g y.1,y.2) (z y.1 y.2)) (Prod.snd ⁻¹' s) (u,x)) :
    (P.pull Prod.snd).SmoothFiberMapOn (Q.pull Prod.snd) n f (Prod.snd ⁻¹' s) := by
  rintro ⟨p,b⟩ hb
  rw [Bundle.SmoothFiberMapWithin, insert_eq_of_mem hb]
  have ht := Bundle.tendsto_snd_famW p (s := s) (x := b)
  filter_upwards [eventually_mem_nhdsWithin,
      ht.eventually (hP b hb).eventually_frame,
      ht.eventually (hQ b hb).eventually_frame] with y hy hf hg w
  -- Test on the local tautological family.
  let z : T × V → X → V := fun u x => P.frame b x u.2
  have hz : (P.pull Prod.snd).SmoothSectionWithin (n+1)
      (fun k => z k.1 k.2) (Prod.snd ⁻¹' s) ((y.1,w), y.2) :=
    (hf.pull (y := ((y.1,w),y.2)) smoothWithin_snd (fun _ h => h)).cle_apply smoothWithin_fst.snd
  have h := (test _ Prod.fst smooth_fst _ y.2 hy z hz).coord
    (hg.pull (y := ((y.1,w),y.2)) smoothWithin_snd (fun _ h => h))
  exact h.comp (f := fun k : (T × X) × V => ((k.1.1,k.2), k.1.2)) (x := (y,w))
    ((smoothWithin_fst.fst.prodMk smoothWithin_snd).prodMk smoothWithin_fst.snd) (fun _ h => h)

theorem Equation.RegularFamilyOn.no_zeroW (hq : Equation.RegularFamilyOn B.rotationBundle q s)
    (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hA : B.adjointGaugeBundle.ConnectionFamilyOn (n+1) A s) :
    (B.configDifferences.pull Prod.snd).SmoothFiberMapOn (B.equationTarget.pull Prod.snd) n
      (fun y => (q y.1).zeroW B (A y.1) s y.2)
      (Prod.snd ⁻¹' s) := by
  apply no_of_test
  · exact fun x hx => (hB x hx).configDifferences.of_le le_top
  · exact fun x hx => (hB x hx).equationTarget.of_le le_top
  intro Z _ _ g hg u x hx z hz
  have hr : B.rotationBundle.RegularOn ⊤ s := fun _ hy => (hB _ hy).rotationBundle
  have hev := zero_eval (q := fun u => q (g u)) (A := fun u => A (g u)) (z := z)
    (hq.comp hg hr hs) hx hs hB
    (fun u y hy => (hA (g u) y hy).comp ((hg u).of_le le_top)) hz
  exact hev

end Families

/-! ## Single equations -/

variable {q : Equation X} {θ : Solder X E4}
  {A : Connection X AdjointGaugeGroup} {v : X → Spinor} {z dz : Configuration X}
  {a : X → TangentFiber X →L[ℝ] GaugeAlgebra}

private theorem fam_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorBundle X V} {f : X → V} (h : P.SmoothSectionWithin n f s x) :
    (P.pull Prod.snd).SmoothSectionWithin n (fun y => f y.2) (Prod.snd ⁻¹' s) ((0:ℝ), x) :=
  h.pull smoothWithin_snd (fun _ h => h)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem config_const (h : B.SmoothConfigWithin n z s x) :
    B.ConfigFamilyWithin n (fun _ : ℝ => z) s 0 x :=
  ⟨h.A.connectionFamilyWithin, fam_const h.v⟩

omit [FiniteDimensional ℝ E] in
theorem Equation.vw_nablaW
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hα : B.rotationBundle.SmoothConnectionWithin n q.rotationConnection s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin n A s x)
    (hv : B.positiveSpinors.SmoothSectionWithin (n+1) v s x) :
    ((tangentBundle X).hom B.positiveSpinors).SmoothSectionWithin n (q.nablaW B A v s) s x :=
  fam_slice (Equation.vw_nablaW_fam (q := fun _ : ℝ => q) (v := fun _ => v)
    hx hs hB hα.connectionFamilyWithin hA.connectionFamilyWithin (fam_const hv))

theorem Equation.vw_diracWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SmoothSolderWithin n q.solderForm s x)
    (hα : B.rotationBundle.SmoothConnectionWithin n q.rotationConnection s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin n A s x)
    (hv : B.positiveSpinors.SmoothSectionWithin (n+1) v s x) :
    B.negativeSpinors.SmoothSectionWithin n (q.diracWithin B A v s) s x :=
  fam_slice (Equation.vw_diracWithin_fam (q := fun _ : ℝ => q) (v := fun _ => v)
    hx hs hB (.const hθ) hα.connectionFamilyWithin hA.connectionFamilyWithin (fam_const hv))

theorem Equation.vw_FplusWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SmoothSolderWithin n q.solderForm s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin (n+1) A s x) :
    B.selfDualForms.SmoothSectionWithin n (q.FplusWithin B A s) s x :=
  fam_slice (Equation.vw_FplusWithin_fam (q := fun _ : ℝ => q) (p := 0)
    hx hs hB (.const hθ) hA.connectionFamilyWithin)

theorem Equation.vw_FminusWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SmoothSolderWithin n q.solderForm s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin (n+1) A s x) :
    B.antiSelfDualForms.SmoothSectionWithin n (q.FminusWithin B A s) s x :=
  fam_slice (Equation.vw_FminusWithin_fam (q := fun _ : ℝ => q) (p := 0)
    hx hs hB (.const hθ) hA.connectionFamilyWithin)

theorem vw_dPlusW
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SmoothSolderWithin n θ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin (n+1) A s x)
    (ha : ((tangentBundle X).hom B.gaugeAlgebraBundle).SmoothSectionWithin (n+1) a s x) :
    B.selfDualForms.SmoothSectionWithin n (dPlusW B θ A a s) s x :=
  fam_slice (vw_dPlusW_fam (a := fun _ : ℝ => a)
    hx hs hB (.const hθ) hA.connectionFamilyWithin (fam_const ha))

theorem vw_principalWithin
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularWithin ⊤ s x)
    (hθ : B.rotationBundle.SmoothSolderWithin ⊤ θ s x)
    (hA : B.adjointGaugeBundle.SmoothConnectionWithin (n+1) A s x)
    (hdz : B.configDifferences.SmoothSectionWithin (n+1) dz s x) :
    B.equationTarget.SmoothSectionWithin n (principalWithin B θ A dz s) s x :=
  fam_slice (vw_principalWithin_fam (dz := fun _ : ℝ => dz)
    hx hs hB (.const hθ) hA.connectionFamilyWithin (fam_const hdz))

theorem Equation.RegularBackgroundOn.vw_operatorWithin
    (hq : q.RegularBackgroundOn B.rotationBundle s)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hz : B.SmoothConfigWithin (n+1) z s x) :
    B.equationTarget.SmoothSectionWithin n (q.operatorWithin B z s) s x :=
  fam_slice ((hq.regularFamilyOn_aux (fun y hy => (hB y hy).rotationBundle) hs).vw_operatorWithin
    hx hs hB (config_const hz))

theorem Equation.RegularBackgroundOn.vw_linearizationWithin
    (hq : q.RegularBackgroundOn B.rotationBundle s)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hz : B.SmoothConfigWithin (n+1) z s x)
    (hdz : B.configDifferences.SmoothSectionWithin (n+1) dz s x) :
    B.equationTarget.SmoothSectionWithin n (q.linearizationWithin B z dz s) s x :=
  fam_slice ((hq.regularFamilyOn_aux (fun y hy => (hB y hy).rotationBundle) hs).vw_linearizationWithin
    (dz := fun _ : ℝ => dz) hx hs hB (config_const hz) (fam_const hdz))

theorem Equation.RegularBackgroundOn.no_zeroW (hq : q.RegularBackgroundOn B.rotationBundle s)
    (hs : UniqueDiffOnLeaves s) (hB : B.RegularOn ⊤ s)
    (hA : B.adjointGaugeBundle.SmoothConnectionOn (n+1) A s) :
    B.configDifferences.SmoothFiberMapOn B.equationTarget n (q.zeroW B A s) s := by
  have hA' : B.adjointGaugeBundle.ConnectionFamilyOn (n+1) (fun _ : ℝ => A) s :=
    fun _ x hx => (hA x hx).connectionFamilyWithin
  have h := (hq.regularFamilyOn_aux (fun y hy => (hB y hy).rotationBundle) hs).no_zeroW hs hB hA'
  exact h.pull (u := Prod.mk (0:ℝ)) (smooth_const.prodMk smooth_id).smoothOn (fun _ h => h)

theorem Equation.RegularBackground.vSm_operator (hq : q.RegularBackground B.rotationBundle)
    (hB : B.Regular ⊤) (hz : B.SmoothConfig (n+1) z) :
    B.equationTarget.SmoothSection n (q.operator B z) :=
  fun x => hq.vw_operatorWithin (mem_univ x) uniqueDiffOnLeaves_univ hB.regularOn (hz x)

theorem Equation.RegularBackground.vSm_linearization (hq : q.RegularBackground B.rotationBundle)
    (hB : B.Regular ⊤) (hz : B.SmoothConfig (n+1) z) (hdz : B.configDifferences.SmoothSection (n+1) dz) :
    B.equationTarget.SmoothSection n (q.linearization B z dz) :=
  fun x => hq.vw_linearizationWithin (mem_univ x) uniqueDiffOnLeaves_univ hB.regularOn (hz x) (hdz x)

end Yamabe.Monopole

end

end OAI
