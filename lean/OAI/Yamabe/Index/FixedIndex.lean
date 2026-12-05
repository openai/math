module

public import OAI.Yamabe.Continuation.FixedDegree
public import OAI.Yamabe.Continuation.MatterSign
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Degree.GaugeDegree
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Continuation.FixedEquations
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Dirac.CliffordIndex
import OAI.Yamabe.Index.SymbolCharges
import OAI.Yamabe.Index.CompressedPair

namespace OAI

/-! Index formula on the circle-fixed block, for a manifold diffeomorphic to the 4-sphere.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.ChargeFormula

open scoped Yamabe.NormedInstances
open RoundSphere Clutching Manifolds Monopole Gauge Continuation.PerturbedEquations

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

private lemma average_tri {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (v : D × Spinor) :
    (2⁻¹ : ℝ) • (v + (v.1, Spinor.tri v.2 - Spinor.charged v.2)) =
      (v.1, Spinor.tri v.2) := by
  have dbl : v + (v.1, Spinor.tri v.2 - Spinor.charged v.2) =
      (2 : ℝ) • (v.1, Spinor.tri v.2) := by
    rw [two_smul]
    refine Prod.ext rfl ?_
    change v.2 + _ = _ + _
    nth_rw 1 [← Spinor.tri_add_charged v.2]
    rw [add_assoc, add_sub_cancel]
  rw [dbl, inv_smul_smul₀ (by simp : (2 : ℝ) ≠ 0)]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private lemma cfgProj [Fact (B.Regular ⊤)] (m : ℕ) [Sobolev.HighOrder m]
    (z : ConfigurationSpace B m) (x : X) :
    (proj (cfgSign B m) z : ConfigurationSpace B m) x = ((z x).1, Spinor.tri (z x).2) := by
  rw [coe_proj (cfgSign_involutive B m)]
  show (2⁻¹ : ℝ) • (z x + cfgSign B m z x) = _
  rw [cfgSign_apply]
  exact average_tri (z x)

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private lemma eqProj [Fact (B.Regular ⊤)] (m : ℕ) [Sobolev.HighOrder m]
    (z : OutputSpace B m) (x : X) :
    (proj (eqSign B m) z : OutputSpace B m) x = ((z x).1, Spinor.tri (z x).2) := by
  rw [coe_proj (eqSign_involutive B m)]
  show (2⁻¹ : ℝ) • (z x + eqSign B m z x) = _
  rw [eqSign_apply]
  exact average_tri (z x)

section Projection

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]

private noncomputable def toTrilinear : D × Spinor →L[ℝ] D × TrilinearSummand :=
  (ContinuousLinearMap.id ℝ D).prodMap TrilinearSummand.pr

private noncomputable def includeTrilinear : D × TrilinearSummand →L[ℝ] D × Spinor :=
  (ContinuousLinearMap.id ℝ D).prodMap TrilinearSummand.incl

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- The maps to and from the trilinear summand give a smooth splitting,
which acts also at each high Sobolev level. -/
private lemma toTri_smooth
    {ρ : SpinGaugeGroup →G ((D × Spinor) ≃L[ℝ] (D × Spinor))}
    {τ : SpinGaugeGroup →G ((D × TrilinearSummand) ≃L[ℝ] (D × TrilinearSummand))}
    (m : ℕ) [Sobolev.HighOrder m]
    (hB : B.Regular ⊤)
    (ep : ∀ g x, toTrilinear (ρ g x) = τ g (toTrilinear x))
    (ei : ∀ g y, includeTrilinear (τ g y) = ρ g (includeTrilinear y)) :
    let V := B.push ρ
    let W := B.push τ
    let s := V.mapSobolev W m (fun _ => toTrilinear)
    let i := W.mapSobolev V m (fun _ => includeTrilinear)
    (V.hom W).SmoothSection ⊤ (fun _ => toTrilinear) ∧
      Function.LeftInverse s i ∧
      ∀ z x, i (s z) x = ((z x).1, Spinor.tri (z x).2) := by
  intro V W s i
  have hV : V.Regular ⊤ := hB.push ρ
  have hW : W.Regular ⊤ := hB.push τ
  have hp : (V.hom W).SmoothSection ⊤ (fun _ => toTrilinear) := Bundle.smoothSection_intertwiner_push ep
  have hi : (W.hom V).SmoothSection ⊤ (fun _ => includeTrilinear) := Bundle.smoothSection_intertwiner_push ei
  have s_apply (z : V.SobolevSections m) (x : X) : s z x = toTrilinear (z x) :=
    Bundle.mapSobolev_apply hV hW (hp.sob (hV.hom hW)) z x
  have i_apply (z : W.SobolevSections m) (x : X) : i z x = includeTrilinear (z x) :=
    Bundle.mapSobolev_apply hW hV (hi.sob (hW.hom hV)) z x

  refine ⟨hp, fun z => ?_, fun z x => ?_⟩
  · refine Sobolev.HilbertSections.ext fun x => ?_
    rw [s_apply, i_apply]
    exact Prod.ext rfl (TrilinearSummand.pr_incl _)
  · rw [i_apply, s_apply]
    exact Prod.ext rfl (TrilinearSummand.incl_pr _)

end Projection

omit [MeasurableSpace X] [BorelSpace X] in
/-- Apply the abstract compression lemma `fixed_index_transfer`.
Model the index by the augmentation at the principal pair,
and use the smooth splitting to restrict to fixed part. -/
private lemma fixed_bridge [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    (fixedPair (cfgSign B (m + 1)) (eqSign B m)
        (Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0)).index =
      fixedSymbol.index B q.solderForm := by
  have hB : B.Regular ⊤ := Fact.out
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => hq.solder x (Set.mem_univ x)
  have hadj : B.adjointGaugeBundle.Regular ⊤ := hB.push SpinGaugeGroup.adj
  obtain ⟨A, hA⟩ := hadj.exists_conn
  have hjn := joinedConnection_cSm hB hθ hA
  have hop := fullSymbol.sym.firstOrder hB hθ hjn
  have hop' := fixedSymbol.sym.firstOrder hB hθ hjn
  have he := fullSymbol.ellSym hB hθ
  have he' := fixedSymbol.ellSym hB hθ
  refine Eq.trans ?_ (he'.symbolIndex_eq_index hop' m).symm

  -- Smooth splits through ASD + trilinear.
  obtain ⟨hf, hi, ep⟩ := toTri_smooth (ρ := fullSymbol.ρ) (τ := fixedSymbol.ρ)
    (m + 1) hB (fun g x => Prod.ext rfl (trilinearSymbol_ρ_pr g x.2))
      (fun g y => Prod.ext rfl (trilinearSymbol_ρ g y.2))
  obtain ⟨hg, hj, eq⟩ := toTri_smooth (ρ := fullSymbol.τ) (τ := fixedSymbol.τ)
    m hB (fun g x => Prod.ext rfl (trilinearSymbol_τ_pr g x.2))
      (fun g y => Prod.ext rfl (trilinearSymbol_τ g y.2))

  refine fixed_index_transfer _ (principalPair B q.solderForm A m) _ _
    (Row B q.solderForm A m)
    (sobolevDomainIdentification B q.solderForm (m + 1)) (sobolevTargetIdentification B m)
    (fullDirac B q.solderForm A m) _ _ _ _ _
    (near_principalPair hA hq 0) (principalPair_good hθ hA)
    (cfgSign_involutive B (m + 1)) (eqSign_involutive B m)
    ?_ (fredholm_row_sobolevOrbitDerivative hθ hA) (index_row_sobolevOrbitDerivative hθ hA)
    (bijective_sobolevDomainIdentification hB hθ) (bijective_sobolevTargetIdentification hB)
    ?_ (fixedSymbol.fredholm m hB hθ hjn)
    hi hj ?_ ?_ ?_
  · -- Orbit directions lie in fixed summand.
    intro g
    apply (cfgSign_fixed_iff ..).mpr
    intro x
    change Spinor.charged (sobolevOrbitDerivative B A (m + 1) g x).2 = 0
    rw [sobolevOrbitDerivative_apply hB hA]
    exact map_zero _
  · -- Boundaryless square commutes.
    intro z
    exact DFunLike.congr_fun (full_aug hB hθ hA) z
  · -- Splitting corresponds to averaging (source).
    intro z
    refine Sobolev.HilbertSections.ext fun x => ?_
    rw [ep, sobolevDomainIdentification_apply hB hθ, sobolevDomainIdentification_apply hB hθ, cfgProj]
    rfl
  · -- ... and target.
    intro z a
    refine Sobolev.HilbertSections.ext fun x => ?_
    rw [eq, sobolevTargetIdentification_apply hB, sobolevTargetIdentification_apply hB]
    dsimp only
    rw [eqProj]
    rfl
  · -- Symbols intertwine by construction.
    apply compact_comm he.domainBundle_regular he.rangeBundle_regular he'.domainBundle_regular he'.rangeBundle_regular hop hop' hf hg
    exact fun x ξ v => Prod.ext rfl (trilinearSymbol_σ_pr _ v.2).symm

theorem sphere_fixed_index (hs : DiffeomorphicSphere X)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((fixedPair (cfgSign B (m + 1)) (eqSign B m)
        (Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0)).index : ℝ) =
      -10 + 4 * (k (some 0) + k (some 1) + k (some 2)) := by
  have hB : B.Regular ⊤ := Fact.out
  rw [fixed_bridge hq m]
  exact (formula hs hB (fun x => hq.solder x (Set.mem_univ x))).2

end Yamabe.Index.ChargeFormula

end
end OAI

namespace OAI

/-! Index formula on the circle-fixed block, for a manifold diffeomorphic to the 4-sphere.
-/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index

open scoped Yamabe.NormedInstances
open RoundSphere Clutching Manifolds Monopole Gauge Continuation.PerturbedEquations

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]
  {B : Bundle X SpinGaugeGroup} {q : Equation X}

theorem sphere_fixed_index (hs : DiffeomorphicSphere X)
    [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (m : ℕ) [Sobolev.HighOrder m] :
    let k := charge q.solderForm.orient B.adjointGaugeBundle
    ((fixedPair (cfgSign B (m + 1)) (eqSign B m)
        (Degree.linearization (configurationAction B (m + 1)) (monopoleMap B q m) 0)).index : ℝ) =
      -10 + 4 * (k (some 0) + k (some 1) + k (some 2)) :=
  ChargeFormula.sphere_fixed_index (B := B) hs hq m

end Yamabe.Index

end

end OAI
