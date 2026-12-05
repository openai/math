module

public import OAI.Yamabe.TorusCap.Bochner.ExteriorVanishing
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.TorusCap.DiskBundle.SpinCollar
public import OAI.Yamabe.TorusCap.DiskBundle.SpinEquation
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference
public import OAI.Yamabe.TorusCap.FourierCigarData
import OAI.Yamabe.TorusCap.Bochner.Cylinder
import OAI.Yamabe.TorusCap.Cigar.TransmissionRank
import OAI.Yamabe.TorusCap.CigarArea
import OAI.Yamabe.TorusCap.DiskBundleGeometry.Algebra
import OAI.Yamabe.TorusCap.DiskBundle.SpinSolution
import OAI.Yamabe.TorusCap.FourierCigar
import OAI.Yamabe.TorusCap.BoundaryFieldSliceCalculus
import OAI.Yamabe.Monopole.SpinGaugeLie
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.Tube.Domains
import OAI.Yamabe.Manifolds.Bundle.VectorSections
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.TorusCap.Bochner.Definitions
public import OAI.Yamabe.Dirac.SobolevOperators
public import OAI.Yamabe.Gauge.AugmentedEquation
public import OAI.Yamabe.Manifolds.FramedBundle.NormalJets
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations

namespace OAI

/-!
# Cigar kernels

We identify the boundary flux by using the cylinder decomposition,
for primal and dual simultaneously. This lets us plug into the Bochner
lemma. The remaining parallel values are eliminated by the intertwining
of world and collar frames.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.TorusCap.Bochner.KernelIdentity
open Manifolds Monopole Gauge _root_.OAI.Yamabe.TorusCap.Boundary Sobolev Dirac MeasureTheory
open scoped RealInnerProductSpace Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {p : Slope} {t : TorusAngles}

local notation "P" => (1 : Bundle DiskBundle SpinGaugeGroup)
local notation "I" => DiskBundle.tube p
local notation "F" => DiskBundle.framedSpinBundle p t
local notation "θ" => Equation.solderForm (DiskBundle.equation p)
local notation "K" => joinedConnection P θ (DiskBundle.referenceConnection t)
local notation "bt" => BoundaryFiber.boundaryHessian t

private theorem pot_eq (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z) (y : Tor3)
    (i : Fin 3) :
    ((F).bundle.pull (I).embedding).potentialWithin (F).frame (Connection.pullWithin (I).embedding (I).domain K)
      (I).domain (0,y) (Hexagonal.col i.succ) =
        (0, (flatReference t).connection i) := by
  have he : K = (DiskBundle.equation p).conn (DiskBundle.referenceConfiguration t).A := by
    unfold joinedConnection Equation.conn
    rw [Bundle.rotationBundle_one, DiskBundle.equation_alpha]
    rfl
  rw [he, DiskBundle.pot_omega ht ((I).centralSlice_domain y), SpinGaugeGroup.dLie_gauge]
  rfl

section
variable {S T : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ S] in
/-- Torus derivative in a fixed-time slice. -/
private theorem slice_eq (f : Boundary.Collar.Cyl → S)
    (hf : ∀ y : Tor3, SmoothWithin 1 f (I).domain (0,y))
    (e : S ≃L[ℝ] BoundaryFiber) (y : Tor3) (i : Fin 3) :
    sliceDerivative i (fun y => e (f (0,y))) y =
      e (diffWithin f (I).domain (0,y) (Hexagonal.col i.succ)) := by
  have him : Set.MapsTo (Prod.mk (0 : ℝ)) Set.univ (I).domain := fun z _ => (I).centralSlice_domain z
  have hi (z : Tor3) : SmoothAt 1 (Prod.mk (0 : ℝ)) z := smoothWithin_const.prodMk smoothWithin_id
  have hs : Smooth 1 (f ∘ Prod.mk 0) := fun z => (hf z).comp (hi z) him
  refine (sliceDerivative_clm hs e.toContinuousLinearMap i y).trans (congrArg e ?_)
  unfold sliceDerivative diff
  rw [diffWithin_comp (Set.mem_univ _) uniqueDiffOnLeaves_univ (hf y) (hi y) him,
    diffWithin_inr (Set.mem_univ _) uniqueDiffOnLeaves_univ, Hexagonal.col_succ]
  rfl

private theorem tan_eq (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z)
    (ρ : SpinGaugeGroup →G (S ≃L[ℝ] S))
    (e : S ≃L[ℝ] BoundaryFiber)
    (hg : ∀ a x, e (ρ.dLie (0,a) x) = BoundaryFiber.ad a (e x))
    {u : DiskBundle → S} (hu : ((F).bundle.push ρ).SmoothSection 1 u)
    {v : Tor3 → BoundaryFiber} (hv : ∀ y, v y = e (((F).push ρ).inTubeFrame I u (0,y)))
    (y : Tor3) (i : Fin 3) :
    e (colD I F ρ K u (0,y) i.succ) = BoundaryFiber.nabla t i v y := by
  have h := DiskBundle.collar_compatible ht
  rw [colD_eq h hu K _ ((I).centralSlice_domain y), map_add, pot_eq ht, hg]
  unfold BoundaryFiber.nabla
  rw [funext hv, slice_eq (p := p) _ (fun z => smoothWithinAt_rep h hu _ ((I).centralSlice_domain z))]

omit [FiniteDimensional ℝ T] in
/-- Integration-by-parts sign needed for the Bochner argument. We
also record that if the bulk solution is parallel then its trace is
in the kernel of B. -/
private theorem flux (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z)
    (r : CliffordAction SpinGaugeGroup.rotRep S T)
    (e : S ≃L[ℝ] BoundaryFiber) (f : T ≃L[ℝ] BoundaryFiber)
    (s : ℝ) (hs : s ≠ 0)
    (h0 : ∀ x, s • f (r.σ (E4.basis 0) x) = e x)
    (hi : ∀ (i : Fin 3) x, f (r.σ (E4.basis i.succ) x) = BoundaryFiber.sym i (e x))
    (he : ∀ x y, ⟪e x, e y⟫ = r.g x y)
    (hg : ∀ a x, e (r.ρ.dLie (0,a) x) = BoundaryFiber.ad a (e x))
    {u : DiskBundle → S} (hu : ((F).bundle.push r.ρ).SmoothSection 2 u)
    (hop : r.operator θ (F).bundle K u = 0)
    {v : Tor3 → BoundaryFiber} (hv : ∀ y, v y = e (((F).push r.ρ).inTubeFrame I u (0,y)))
    (hB : s * (∫ y, ⟪v y, bt v y⟫) ≤ 0) :
    let du := ((F).bundle.push r.ρ).covariantDerivative (Connection.push r.ρ K) u
    (0 ≤ ∫ y, r.g (u ((I).centralSlice y))
      (du ((I).centralSlice y) (diffWithin I (I).domain (0,y) (1,0)))) ∧
    (du = 0 → ∀ y, bt v y = 0) := by
  intro du
  let dn (y : Tor3) := du ((I).centralSlice y) (diffWithin I (I).domain (0,y) (1,0))
  let k (y : Tor3) := (F).frame (0,y)
  have hn (y : Tor3) : e ((r.ρ (k y)).symm (dn y)) = -(s • bt v y) := by
    -- r.op u = σ₀∇ₙu + B under the frame identifications.
    have hz : ((F).push r.τ).inTubeFrame I (r.operator θ (F).bundle K u) (0,y) = 0 := by
      rw [hop]
      exact map_zero (r.τ (k y)).symm
    rw [rep_op r.sym (DiskBundle.collar_compatible ht) K u _ ((I).centralSlice_domain y), Fin.sum_univ_succ] at hz
    have h := congrArg f hz
    rw [map_add, map_sum, map_zero f] at h
    simp_rw [hi, tan_eq ht r.ρ e hg (hu.of_le (by decide)) hv] at h
    rw [← h0]
    rw [← smul_neg]
    exact congrArg (s • ·) (eq_neg_of_add_eq_zero_left h)
  have inv (g : SpinGaugeGroup) (x y : S) :
      r.g x y = ⟪e ((r.ρ g).symm x), e ((r.ρ g).symm y)⟫ := by
    rw [he]
    exact (by simpa using r.adj.iso g ((r.ρ g).symm x) ((r.ρ g).symm y))
  constructor
  · have pair (y : Tor3) : r.g (u ((I).centralSlice y)) (dn y) = -s * ⟪v y, bt v y⟫ := by
      rw [inv (k y), hn, inner_neg_right, real_inner_smul_right, neg_mul, hv y]
      rfl
    change 0 ≤ ∫ y, r.g (u ((I).centralSlice y)) (dn y)
    simp_rw [pair]
    rw [integral_const_mul, neg_mul]
    exact neg_nonneg.mpr hB
  · intro hd y
    have hd' : dn y = 0 := by
      unfold dn
      rw [hd]
      rfl
    have hz := hn y
    rw [hd', map_zero, map_zero] at hz
    exact (smul_eq_zero.mp (neg_eq_zero.mp hz.symm)).resolve_left hs

end

private theorem tilt_DiskBundle (p : Slope) (t : TorusAngles) :
    let k := (DiskBundle.framedSpinBundle p t).frame (0,0)
    SpinGaugeGroup.rotRep k E4.e0 = E4.e0 ∧ SpinGaugeGroup.rotRep k E4.e1 1 ≠ 0 := by
  intro k
  have hk (x : E4) : SpinGaugeGroup.rotRep k x = rot12 (DiskBundle.delta p) x := by
    change SO4.val (SpinGaugeGroup.rot (DiskBundle.collar p t 0)) x = _
    rw [DiskBundle.rot_collar, DiskBundle.shift, coordinate_identities.rot01SO_zero, one_mul,
      DiskBundle.rot, coordinate_identities.val_rot12SO]
  have hpos : rotCos (DiskBundle.delta p) ≠ 0 := by
    rw [coordinate_identities.rotCos_coe]
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    cases p <;> constructor <;> simp only [DiskBundle.delta] <;> linarith [Real.pi_pos]
  rw [hk, hk, rot12_apply, rot12_apply]
  constructor
  · ext i; fin_cases i <;> simp
  · simpa using hpos

public theorem capKer_packConfiguration (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z)
    (hr : t.res = ∅)
    (x : ((P).push fullSymbol.ρ).SobolevSections (gaugeOrder+1))
    (hx : fullSymbol.sobolevOperator gaugeOrder θ P K x = 0)
    (hb :
      let u := configurationTrace _ (((F).push fullSymbol.ρ).boundaryTrace I _ x)
      TangentialTrace.positiveProjection t (FullTrace.tan u) = 0 ∧ TangentialTrace.longitudinalProjection t (FullTrace.tan u) = 0 ∧ TangentialTrace.transverseProjection t (FullTrace.tan u) = 0) :
    x = 0 := by
  have h := DiskBundle.collar_compatible ht
  have ha := (DiskBundle.xSm_referenceConfiguration t).A
  have hr2 := reg2 h fullSymbol.ρ x
  have hop : fullSymbol.operator θ P K x = 0 :=
    (raw_H h ha fullSymbol.toCliffordAction x).symm.trans (congrArg HilbertSections.val hx)
  let v := configurationTrace _ (((F).push fullSymbol.ρ).boundaryTrace I _ x)
  have hv : ∀ y, v.eval y = packConfiguration (((F).push fullSymbol.ρ).inTubeFrame I x (0,y)) :=
    trace_eval h fullSymbol.ρ packConfiguration x
  obtain ⟨hflux, hz⟩ := flux ht fullSymbol.toCliffordAction packConfiguration packEquation 1 one_ne_zero
    (fun u => (one_smul ℝ _).trans (packEquation_sigma_zero u)) packEquation_sigma_succ
    inner_packConfiguration packConfiguration_dLie hr2 hop hv (by rw [one_mul]; exact FullTrace.primal_flux hb.1 hb.2.1)
  obtain ⟨hd, hc, he⟩ := area_cc p ha (DiskBundle.curvature_referenceConfiguration t) hr2 hop hflux
  obtain ⟨h0, h1⟩ := tilt_DiskBundle p t
  exact HilbertSections.val_injective (he ((I).centralSlice 0) (tilt_packConfiguration _ h0 h1 _
    (hc _).1 (hc _).2.1 _ (hv 0) (FullTrace.primal_axial hr hb.2.2 (hz hd))))

public theorem capKer_packEquation (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z)
    (x : ((P).push fullSymbol.τ).SobolevSections (gaugeOrder+1))
    (hx : fullSymbol.oppositeSobolev gaugeOrder θ P K x = 0)
    (hb :
      let u := equationTrace _ (((F).push fullSymbol.τ).boundaryTrace I _ x)
      FullTrace.plus t u + FullTrace.lowModeZ t u = u) :
    x = 0 := by
  have h := DiskBundle.collar_compatible ht
  have ha := (DiskBundle.xSm_referenceConfiguration t).A
  have hr2 := reg2 h fullSymbol.τ x
  have hop : fullSymbol.neg θ P K x = 0 :=
    (raw_H h ha fullSymbol.flip.toCliffordAction x).symm.trans (congrArg HilbertSections.val hx)
  let v := equationTrace _ (((F).push fullSymbol.τ).boundaryTrace I _ x)
  have hv : ∀ y, v.eval y = packEquation (((F).push fullSymbol.τ).inTubeFrame I x (0,y)) :=
    trace_eval h fullSymbol.τ packEquation x
  have hσ (u) : (-1 : ℝ) • packConfiguration (fullSymbol.ς (E4.basis 0) u) = packEquation u := by
    rw [packConfiguration_neg_zero, neg_one_smul, neg_neg]
  obtain ⟨hflux, hz⟩ := flux ht fullSymbol.flip.toCliffordAction packEquation packConfiguration (-1) (neg_ne_zero.mpr one_ne_zero)
    hσ packConfiguration_neg_succ inner_packEquation packEquation_dLie hr2 hop hv
    (by rw [neg_one_mul]; exact neg_nonpos.mpr (FullTrace.dual_flux hb))
  obtain ⟨hd, hc, he⟩ := area_dd p ha (DiskBundle.curvature_referenceConfiguration t) hr2 hop hflux
  obtain ⟨h0, h1⟩ := tilt_DiskBundle p t
  exact HilbertSections.val_injective (he ((I).centralSlice 0) (tilt_packEquation _ h0 h1 _
    (hc _).1 (hc _).2.1 _ (hv 0) (FullTrace.dual_transverse hb (hz hd))))

end Yamabe.TorusCap.Bochner.KernelIdentity

end
end OAI

namespace OAI

/-!
# Symbols and boundary injectivity
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.TorusCap.Bochner

open Yamabe Manifolds Monopole Gauge OAI.Yamabe.Boundary Sobolev Boundary.Collar
open scoped RealInnerProductSpace Yamabe.NormedInstances

theorem packEquation_sigma_zero (x : ConfigurationFiber) :
    packEquation (fullSymbol.σ (E4.basis 0) x) = packConfiguration x :=
  KernelIdentity.packEquation_sigma_zero x

theorem packConfiguration_neg_zero (x : EquationFiber) :
    packConfiguration (fullSymbol.ς (E4.basis 0) x) = -packEquation x :=
  KernelIdentity.packConfiguration_neg_zero x

theorem packEquation_sigma_succ (i : Fin 3) (x : ConfigurationFiber) :
    packEquation (fullSymbol.σ (E4.basis i.succ) x) = BoundaryFiber.sym i (packConfiguration x) :=
  KernelIdentity.packEquation_sigma_succ i x

theorem packConfiguration_neg_succ (i : Fin 3) (x : EquationFiber) :
    packConfiguration (fullSymbol.ς (E4.basis i.succ) x) = BoundaryFiber.sym i (packEquation x) :=
  KernelIdentity.packConfiguration_neg_succ i x

section

venues X E
include E
variable [CompactSpace X] [DimensionLEFour E]

/-- Massive kernel on the exterior vanishes, provided primal
and dual boundary traces are L²-orthogonal. -/
theorem ker_left {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
    {A : Connection X AdjointGaugeGroup}
    (h : CollarCompatible t B q) (hc : t.Covers) (hs : t.side = .neg) (ha : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A)
    (m : ℕ) [HighOrder m]
    (x : (B.bundle.push fullSymbol.ρ).SobolevSections (m+1))
    (y : (B.bundle.push fullSymbol.τ).SobolevSections (m+1))
    (hx : fullSymbol.sobolevOperator m q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) x = (B.bundle.push fullSymbol.τ).lower _ _ y)
    (hy : fullSymbol.oppositeSobolev m q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A) y = -(B.bundle.push fullSymbol.ρ).lower _ _ x)
    (ht :
      let u := configurationTrace _ ((B.push fullSymbol.ρ).boundaryTrace t _ x)
      let v := equationTrace _ ((B.push fullSymbol.τ).boundaryTrace t _ y)
      (∫ z, ⟪u.eval z, v.eval z⟫) = 0) :
    x = 0 ∧ y = 0 :=
  KernelIdentity.ker_left h hc hs ha m x y hx hy ht

end

variable {p : Slope} {t : TorusAngles}

local notation "P" => (1 : Bundle DiskBundle SpinGaugeGroup)

/-- Cigar primal kernel vanishing. -/
theorem capKer_packConfiguration (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z)
    (hr : t.res = ∅)
    (x : ((P).push fullSymbol.ρ).SobolevSections (gaugeOrder+1))
    (hx :
      let θ := (DiskBundle.equation p).solderForm
      fullSymbol.sobolevOperator gaugeOrder θ P (joinedConnection P θ (DiskBundle.referenceConnection t)) x = 0)
    (hb :
      let u := configurationTrace _ (((DiskBundle.framedSpinBundle p t).push fullSymbol.ρ).boundaryTrace (DiskBundle.tube p) _ x)
      TangentialTrace.positiveProjection t (FullTrace.tan u) = 0 ∧ TangentialTrace.longitudinalProjection t (FullTrace.tan u) = 0 ∧ TangentialTrace.transverseProjection t (FullTrace.tan u) = 0) :
    x = 0 :=
  KernelIdentity.capKer_packConfiguration ht hr x hx hb

/-- Cigar dual kernel vanishing. -/
theorem capKer_packEquation (ht : DiagonalTorus.gauge t.diag ^ p.nat = GaugeGroup.z)
    (y : ((P).push fullSymbol.τ).SobolevSections (gaugeOrder+1))
    (hy :
      let θ := (DiskBundle.equation p).solderForm
      fullSymbol.oppositeSobolev gaugeOrder θ P (joinedConnection P θ (DiskBundle.referenceConnection t)) y = 0)
    (hb :
      let v := equationTrace _ (((DiskBundle.framedSpinBundle p t).push fullSymbol.τ).boundaryTrace (DiskBundle.tube p) _ y)
      FullTrace.plus t v + FullTrace.lowModeZ t v = v) :
    y = 0 :=
  KernelIdentity.capKer_packEquation ht y hy hb

end Yamabe.TorusCap.Bochner

end

end OAI
