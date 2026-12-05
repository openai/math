module

public import OAI.Yamabe.TorusCap.CigarAreaGeometry
public import OAI.Yamabe.Localization.TorusDivergence
import OAI.Yamabe.Dirac.CurvatureKernel
import OAI.Yamabe.TorusCap.DiskBundleGeometry.CoframeIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.RadialIdentities
import OAI.Yamabe.TorusCap.DiskBundleGeometry.TubeIdentities
import OAI.Yamabe.Dirac.DirectSum
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.Manifolds.Bundle.TensorConnection
import OAI.Yamabe.Manifolds.Bundle.ConnectionUniqueness
public import OAI.Yamabe.AntiSelfDual.Plane
import OAI.Yamabe.Dirac.MatterCurvature
public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.TorusCap.DiskBundle.Coframe
public import OAI.Yamabe.TorusCap.DiskBundle.Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi

namespace OAI

/-!
# Bochner argument for cigar

Use the flux sign and the curvature correction to force a solution to
be parallel and to vanish in a subspace, propagating the latter off the
curved locus by parallelism of the corresponding projection.

Here we formulate an abstract criterion in terms of the required
positivity and commutation properties, including a version for a sum
of two Dirac blocks.
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.TorusCap.CigarArea
open Monopole Manifolds Gauge Dirac DiskBundle
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open MeasureTheory

variable (p : Slope) (A : Connection DiskBundle AdjointGaugeGroup)
variable {S T : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

section Single

variable (r : CliffordAction SpinGaugeGroup.rotRep S T)

abbrev grad (u : DiskBundle → S) :=
  (base.push r.ρ).covariantDerivative (Connection.push r.ρ (connection p A)) u

abbrev flux (u : DiskBundle → S) :=
  let t := tube p
  ∫ y, r.g (u (t.centralSlice y)) (grad p A r u (t.centralSlice y) (diffWithin t t.domain (0,y) (1,0)))

private abbrev cost (x : DiskBundle) (v : S) :=
  r.g v (r.curvatureTerm (curvature p A x) v)

variable {u : DiskBundle → S}
local notation "gD" => Solder.metric (frame p)
local notation "sqU" => (fun x => r.g (u x) (u x))

omit [FiniteDimensional ℝ T] in
private theorem lap_eq_flux (hu : (base.push r.ρ).SmoothSection 2 u) :
    (∫ x, laplacian gD sqU x ∂(gD).volumeMeasure) = -(2 * flux p A r u) := by
  have hd : ((tangentBundle DiskBundle).hom (1 : VectorBundle DiskBundle ℝ)).SmoothSection 1 (Manifolds.diff sqU) :=
    (CliffordAction.Kernel.sm_sq r hu).smoothSection_dual_diff
  have hg : (gD).SmoothMetric ⊤ := coframe_identities.metric p
  have ht : (tube p).side.boundarySign = -1 := rfl
  rw [laplacian_eq_covariantDivergence, Localization.Seam.ChernWeil.integral_codiv
    radial_identities.regular_orientation (tube_identities.good p) (tube_identities.covers p)
    (coframe_identities.tube_pos p) hg (fun _ hz => coframe_identities.metric_tube hz) hd,
    ht, neg_one_mul]
  simp only [CliffordAction.Kernel.diff_sq r (A := connection p A) good_base hu, smul_apply,
    smul_eq_mul, ContinuousLinearMap.comp_apply, integral_const_mul]

omit [FiniteDimensional ℝ T] in
private theorem par_zero (hA : base.adjointGaugeBundle.SmoothConnection ⊤ A)
    (hu : (base.push r.ρ).SmoothSection 1 u)
    (hdu : grad p A r u = 0) (x : DiskBundle) (hx : u x = 0) : u = 0 :=
  (good_base.push r.ρ).parallel_zero
    (((smooth_connection p hA).of_le le_top).push r.ρ good_base)
    hu hdu hx

private theorem vanish
    (hA : base.adjointGaugeBundle.SmoothConnection ⊤ A)
    (L : S →L[ℝ] S)
    (comm : ∀ x z v, r.ρ.dLie (connection p A x z) (L v) = L (r.ρ.dLie (connection p A x z) v))
    (nonneg : ∀ x v, 0 ≤ cost p A r x v)
    (strict : ∀ x, 0 < kappa p x → ∀ v, cost p A r x v = 0 → L v = 0)
    (hu : (base.push r.ρ).SmoothSection 2 u)
    (hD : r.operator (frame p) base (connection p A) u = 0)
    (hflux : 0 ≤ flux p A r u) :
    grad p A r u = 0 ∧
    (∀ x, L (u x) = 0) ∧
    (∀ x, u x = 0 → u = 0) := by
  obtain ⟨hdu, hz⟩ := CliffordAction.Kernel.bochner_lap r good_base
    (good_frame p) (smooth_connection p hA) (lc_connection p A) hu hD (fun x => nonneg x (u x))
    ((lap_eq_flux p A r hu).le.trans (neg_nonpos.mpr (mul_nonneg zero_le_two hflux)))
  have hu₁ := hu.of_le (show (1 : ℕ∞) ≤ 2 by decide)
  refine ⟨hdu, ?_, par_zero p A r hA hu₁ hdu⟩
  -- L ∘ u parallel because the connection matrices commute with L.
  have triv : base.push r.ρ = 1 := Bundle.push_one r.ρ
  have hL : (base.push r.ρ).SmoothSection 1 (fun y => L (u y)) := by
    rw [triv, Bundle.smoothSection_one] at hu₁ ⊢
    exact hu₁.clm L
  have hdL : grad p A r (fun y => L (u y)) = 0 := by
    funext x
    refine ContinuousLinearMap.ext fun z => ?_
    have he :
        grad p A r (fun y => L (u y)) x z =
          L ((base.push r.ρ).covariantDerivative (Connection.push r.ρ (connection p A)) u x z) :=
      Bundle.covariantDerivativeWithin_intertwiner (Set.mem_univ x) uniqueDiffOnLeaves_univ L (hu₁ x)
        (by intros; rw [triv]; rfl)
        (fun w v => (comm x w v).symm) z
    rw [he, hdu]
    exact L.map_zero
  obtain ⟨x, hx⟩ := kappa_pos p
  exact congrFun (par_zero p A r hA hL hdL x (strict x hx _ (hz x)))

end Single

/-- Two-block criterion: on the first block, curvature correction is
`kappa` times a parallel orthogonal projection; on the matter block it
is scalar, half of `kappa`. -/
theorem vanish_prod
    (hA : base.adjointGaugeBundle.SmoothConnection ⊤ A)
    (a : CliffordAction SpinGaugeGroup.rotRep S T)
    (b : CliffordAction SpinGaugeGroup.rotRep Spinor Spinor)
    (L : S →L[ℝ] S)
    (comm : ∀ x z v, a.ρ.dLie (connection p A x z) (L v) = L (a.ρ.dLie (connection p A x z) v))
    (sq : ∀ v, a.g v (L v) = a.g (L v) (L v))
    (ha : ∀ x v, a.curvatureTerm (curvature p A x) v = kappa p x • L v)
    (hb : ∀ x v, b.curvatureTerm (curvature p A x) v = (kappa p x / 2) • v)
    {u : DiskBundle → S × Spinor}
    (hu : (base.push (a.prod b).ρ).SmoothSection 2 u)
    (hD : (a.prod b).operator (frame p) base (connection p A) u = 0)
    (hflux : 0 ≤ flux p A (a.prod b) u) :
    grad p A (a.prod b) u = 0 ∧
    (∀ x, L (u x).1 = 0 ∧ (u x).2 = 0) ∧
    (∀ x, u x = 0 → u = 0) := by
  let M := L.prodMap (ContinuousLinearMap.id ℝ Spinor)
  have hcomm (x z v) :
      (a.prod b).ρ.dLie (connection p A x z) (M v) =
        M ((a.prod b).ρ.dLie (connection p A x z) v) := by
    rw [CliffordAction.prod_ρ, SmoothGroupHom.dLie_prodGL, SmoothGroupHom.dLie_prodGL]
    exact Prod.ext (comm x z v.1) rfl
  have formula (x v) :
      cost p A (a.prod b) x v = kappa p x * a.g (L v.1) (L v.1) +
        (kappa p x / 2) * b.g v.2 v.2 := by
    rw [cost, CliffordAction.prod_g, CliffordAction.prod_curvatureTerm a b (curvature p A x) v, ha, hb, Gram.cross_apply, map_smul, map_smul, sq]
    rfl
  have nn₁ x y := mul_nonneg (kappa_nonneg p x) (a.adj.gram.nonneg y)
  have nn₂ x y := mul_nonneg (div_nonneg (kappa_nonneg p x) zero_le_two) (b.adj.gram.nonneg y)
  have nn (x v) : 0 ≤ cost p A (a.prod b) x v := by
    rw [formula]
    exact add_nonneg (nn₁ x _) (nn₂ x _)
  have strict (x) (hx : 0 < kappa p x) (v) (h : cost p A (a.prod b) x v = 0) :
      M v = 0 := by
    rw [formula, add_eq_zero_iff_of_nonneg (nn₁ x _) (nn₂ x _),
      mul_eq_zero, mul_eq_zero, or_iff_right hx.ne', or_iff_right (half_pos hx).ne',
      a.adj.gram.self_eq_zero, b.adj.gram.self_eq_zero] at h
    exact Prod.ext h.1 h.2
  obtain ⟨hd, hM, hz⟩ :=
    vanish p A (a.prod b) hA M hcomm nn strict hu hD hflux
  exact ⟨hd, fun x => ⟨congrArg Prod.fst (hM x), congrArg Prod.snd (hM x)⟩, hz⟩

end Yamabe.TorusCap.CigarArea

end
end OAI

namespace OAI

/-!
# Curvature correction on the two blocks

On the anti-self-dual block it is the Gauss curvature times an orthogonal
projection (one for each chirality), and on the matter block it
is half the Gauss curvature times the identity.

We also record the algebraic part of parallelism of the projections:
they commute with the connection coefficients in this frame.
-/

set_option autoImplicit false
public noncomputable section
namespace Yamabe.TorusCap.CigarArea
open Monopole Manifolds Gauge Dirac DiskBundle
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open AntiSelfDual.Curvature

local notation "e" => E4.basis

private theorem J_eq (z : E4) :
    firstPlaneGenerator z = -(z 1 • e 0 - z 0 • e 1) := by
  ext i
  fin_cases i <;> simp [firstPlaneGenerator_apply]

private theorem plane_action (κ : ℝ) (z : E4) (i j : Fin 4) :
    (-κ * area01 (e i) (e j)) • firstPlaneGenerator z =
      cigarK κ i j • (z j • e i - z i • e j) := by
  rw [J_eq]
  fin_cases i <;> fin_cases j <;> simp [area01, cigarK]
  rw [← smul_neg, neg_sub]

variable (p : Slope) (A : Connection DiskBundle AdjointGaugeGroup)

private theorem coeff (x : DiskBundle) (v : Vec) :
    let X := connection p A x v
    Plane 0 1 (-(omega01 p (val x) v)) (SpinGaugeGroup.adGauge.dLie X)
      (asdSymbol.ρ.dLie X) (asdSymbol.τ.dLie X) := by
  refine plane SpinGaugeGroup.rot SpinGaugeGroup.adGauge (connection p A x v) 0 1 _ (by simp) ?_
  intro z
  change SpinGaugeGroup.rotRep.dLie _ z = _
  rw [connection_rot, smul_apply, J_eq, smul_neg, neg_smul]

theorem source_comm (x : DiskBundle) (v : Vec) (a : AntiSelfDual.Source GaugeAlgebra) :
    asdSymbol.ρ.dLie (connection p A x v) (sourceP a) =
      sourceP (asdSymbol.ρ.dLie (connection p A x v) a) :=
  (coeff p A x v).comm_sourceP a

theorem target_comm (x : DiskBundle) (v : Vec) (b : AntiSelfDual.Target GaugeAlgebra) :
    asdSymbol.τ.dLie (connection p A x v) (targetP b) =
      targetP (asdSymbol.τ.dLie (connection p A x v) b) :=
  (coeff p A x v).comm_targetP b

variable {A} (hA : base.adjointGaugeBundle.SmoothConnection ⊤ A) (hF : base.adjointGaugeBundle.curvature A = 0)
include hA hF

private theorem action_curvature (x : DiskBundle) (i j : Fin 4) :
    Plane i j (cigarK (kappa p x) i j) 0
      (asdSymbol.ρ.dLie (curvature p A x ![e i, e j]))
      (asdSymbol.τ.dLie (curvature p A x ![e i, e j])) := by
  refine plane_flat SpinGaugeGroup.rot SpinGaugeGroup.adGauge _ i j _ ?_ ?_ (curvature_gauge p hA hF x _ _)
  · rintro rfl; fin_cases i <;> simp [cigarK]
  · intro z
    change SpinGaugeGroup.rotRep.dLie _ z = _
    rw [curvature_rot p hA, smul_apply, plane_action]

theorem source_curvature (x : DiskBundle) (a : AntiSelfDual.Source GaugeAlgebra) :
    asdSymbol.curvatureTerm (curvature p A x) a = kappa p x • sourceP a := by
  rw [CliffordAction.curvatureTerm, curvatureTerm_apply e, ← one_div]
  exact cigar_source (action_curvature p hA hF x) a

theorem target_curvature (x : DiskBundle) (b : AntiSelfDual.Target GaugeAlgebra) :
    asdSymbol.flip.curvatureTerm (curvature p A x) b = kappa p x • targetP b := by
  rw [CliffordAction.curvatureTerm, curvatureTerm_apply e, ← one_div]
  exact cigar_target (action_curvature p hA hF x) b

theorem matter_curvature (x : DiskBundle) (v : Spinor) :
    spinorCliffordPair.curvatureTerm (curvature p A x) v = (kappa p x / 2) • v ∧
    spinorCliffordPair.flip.curvatureTerm (curvature p A x) v = (kappa p x / 2) • v := by
  have hs : (frame p).metric.scalar x / 4 = kappa p x / 2 := by
    rw [frame, curvature_identities.scalar, kappa]
    ring
  rw [← hs]
  refine matter_lichnerowicz good_base (good_frame p) (smooth_connection p hA) (lc_connection p A) x ?_ v
  rw [push_adj]
  exact congrFun hF x

end Yamabe.TorusCap.CigarArea

end
end OAI

namespace OAI

/-!
# Vanishing of the meridian-cost components

Apply the same product criterion with the Dirac representation (`cc`)
and with its flipped version for the adjoint (`dd`).
-/

set_option autoImplicit false
public section
namespace Yamabe.TorusCap
open CigarArea
open Dirac AntiSelfDual.Curvature
open Monopole Manifolds Gauge MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable (p : Slope) {A : Connection DiskBundle AdjointGaugeGroup}
variable (hA : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.SmoothConnection ⊤ A) (hF : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.curvature A = 0)
include hA hF

theorem area_cc {u : DiskBundle → AugmentedDomain} :
    let P : Bundle DiskBundle SpinGaugeGroup := 1
    let θ := DiskBundle.coframe p
    let K := joinedConnection P θ A
    let t := DiskBundle.tube p
    let du := (P.push fullSymbol.ρ).covariantDerivative (Connection.push fullSymbol.ρ K) u
    (P.push fullSymbol.ρ).SmoothSection 2 u →
    fullSymbol.operator θ P K u = 0 →
    (0 ≤ ∫ y, fullSymbol.g (u (t.centralSlice y))
      (du (t.centralSlice y) (diffWithin t t.domain (0,y) (1,0)))) →
    du = 0 ∧
    (∀ x, (u x).1 E4.e0 = 0 ∧ (u x).1 E4.e1 = 0 ∧ (u x).2 = 0) ∧
    (∀ x, u x = 0 → u = 0) := by
  intro P θ K t du hu hD hflux
  obtain ⟨hd, h, hz⟩ :=
    vanish_prod p A hA asdSymbol.toCliffordAction spinorCliffordPair.toCliffordAction sourceP
      (source_comm p A) (sourceP_sq (Gram.std GaugeAlgebra))
      (source_curvature p hA hF) (fun x v => (matter_curvature p hA hF x v).1)
      (u := u) hu hD hflux
  refine ⟨hd, fun x => ⟨?_, ?_, (h x).2⟩, hz⟩
  · simpa [sourceP_apply] using DFunLike.congr_fun (h x).1 E4.e0
  · simpa [sourceP_apply] using DFunLike.congr_fun (h x).1 E4.e1

theorem area_dd {u : DiskBundle → AugmentedTarget} :
    let P : Bundle DiskBundle SpinGaugeGroup := 1
    let θ := DiskBundle.coframe p
    let K := joinedConnection P θ A
    let t := DiskBundle.tube p
    let du := (P.push fullSymbol.τ).covariantDerivative (Connection.push fullSymbol.τ K) u
    (P.push fullSymbol.τ).SmoothSection 2 u →
    fullSymbol.neg θ P K u = 0 →
    (0 ≤ ∫ y, fullSymbol.h (u (t.centralSlice y))
      (du (t.centralSlice y) (diffWithin t t.domain (0,y) (1,0)))) →
    du = 0 ∧
    (∀ x, (u x).1.1 1 = 0 ∧ (u x).1.1 2 = 0 ∧ (u x).2 = 0) ∧
    (∀ x, u x = 0 → u = 0) := by
  intro P θ K t du hu hD hflux
  obtain ⟨hd, h, hz⟩ :=
    vanish_prod p A hA asdSymbol.flip.toCliffordAction spinorCliffordPair.flip.toCliffordAction targetP
      (target_comm p A) (targetP_sq (Gram.std GaugeAlgebra))
      (target_curvature p hA hF) (fun x v => (matter_curvature p hA hF x v).2)
      (u := u) hu hD hflux
  refine ⟨hd, ?_, hz⟩
  intro x
  have van (i : Fin 3) (hi : i ≠ 0) : (u x).1.1 i = 0 := by
    have hh := targetP_fst (u x).1 i
    rw [ite_eq_right hi, (h x).1] at hh
    exact hh.symm
  exact ⟨van 1 (by decide), van 2 (by decide), (h x).2⟩

end Yamabe.TorusCap

end
end OAI
