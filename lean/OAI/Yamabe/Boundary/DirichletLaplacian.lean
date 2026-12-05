module

public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.Boundary.CollarTraceDefinitions
public import OAI.Yamabe.Gauge.SobolevOperator
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.Gauge.SobolevAugmentation
import OAI.Yamabe.Boundary.TransmissionIndex
import OAI.Yamabe.Manifolds.FramedBundle.BoundaryTrace
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.Bundle.ConnectionUniqueness
import OAI.Analysis.Fredholm.IndexAlgebra
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.Elliptic.Adjoint
import OAI.Yamabe.Dirac.FirstOrder
import OAI.Yamabe.Dirac.Fredholm
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
# Dirichlet connection Laplacian
-/

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Boundary.Dirichlet.Laplacian

open Function
open Manifolds Monopole Gauge Sobolev TorusCap.Boundary.Collar

/-! ## Separating the two sides -/

private theorem separate
    {E F E' F' T : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {L : E →L[ℝ] F} {R : E' →L[ℝ] F'} {p : E →L[ℝ] T} {q : E' →L[ℝ] T}
    (H : ((L.prodMap R).prod (p.prodMap q)).IsFredholm)
    (hi : ((L.prodMap R).prod (p.prodMap q)).index = 0)
    (left : Injective (L.prod p)) (right : Injective (R.prod q)) :
    Bijective (L.prod p) ∧ Bijective (R.prod q) := by
  have hinj : Injective ((L.prodMap R).prod (p.prodMap q)) :=
    fun _ _ h => Prod.ext
      (left (congrArg (fun z : (F × F') × T × T => (z.1.1, z.2.1)) h))
      (right (congrArg (fun z : (F × F') × T × T => (z.1.2, z.2.2)) h))
  have hs := (H.injective_iff_surjective hi).mp hinj
  refine ⟨⟨left, fun y => ?_⟩, ⟨right, fun y => ?_⟩⟩
  · obtain ⟨x, hx⟩ := hs ((y.1, 0), y.2, 0)
    exact ⟨x.1, congrArg (fun z : (F × F') × T × T => (z.1.1, z.2.1)) hx⟩
  · obtain ⟨x, hx⟩ := hs ((0, y.1), 0, y.2)
    exact ⟨x.2, congrArg (fun z : (F × F') × T × T => (z.1.2, z.2.2)) hx⟩

section
venues X E
variable [DimensionLEFour E] [CompactSpace X]
include E

/-! ## Positivity for Dirac Laplacians -/

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

-- Convenience: we always work at high regularity.
omit [MeasurableSpace X] [BorelSpace X] in
private theorem regular
    {P : VectorBundle X S} (hP : P.Regular ⊤)
    {m : ℕ} [HighOrder m] (u : P.SobolevSections m) :
    P.SmoothSection 0 u ∧ P.SmoothSection 1 u := by
  have hl : (16 : ℕ∞) ≤ m := by exact_mod_cast high_order m
  exact ⟨u.property.smoothSection hP (le_trans (by decide) hl),
    u.property.smoothSection hP (le_trans (by decide) hl)⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem zero_seam
    {P : FramedVectorBundle X Tor3 S} {t : Tube X Tor3} (ht : t.Regular) (hP : P.Compatible t)
    {m : ℕ} [HighOrder m] {u : P.bundle.SobolevSections m}
    (hz : P.boundaryTrace t m u = 0) :
    ∀ x ∈ t.seam, u x = 0 := by
  rintro _ ⟨y,rfl⟩
  apply (P.frame (0,y)).symm.injective
  change P.inTubeFrame t u (0,y) = P.inTubeFrame t (0 : P.bundle.SobolevSections m) (0,y)
  rw [← FramedBundle.eval_boundaryTrace ht hP u, ← FramedBundle.eval_boundaryTrace ht hP (m:=m) 0, hz, map_zero]

/-- Dirichlet Laplacian kernel lies in the kernel of the Dirac operator. -/
private theorem positive
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (r : Dirac.CliffordAction SpinGaugeGroup.rotRep S T)
    {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {A : Connection X SpinGaugeGroup}
    (hB : B.Regular ⊤) (hθ : θ.Regular (B.push SpinGaugeGroup.rotRep) ⊤)
    (hA : B.SmoothConnection ⊤ A) (hlc : Dirac.LeviCivitaCompatible SpinGaugeGroup.rotRep θ B A)
    (m : ℕ) [HighOrder m] (u : (B.push r.ρ).SobolevSections (m+2))
    (hlap : r.sobolevLaplacian m θ B A u = 0)
    (hz : ∀ x, ¬ Inside x → u x = 0) :
    r.operator θ B A u = 0 := by
  let v := r.sobolevOperator (m+1) θ B A u
  have hop : r.operator θ B A u = v.val := (r.H_apply (m+1) hB hθ hA u).symm
  have hneg : r.neg θ B A v = 0 := (r.oppositeSobolev_apply m hB hθ hA v).symm.trans
    (congrArg HilbertSections.val hlap)
  rw [hop]
  have hadj := r.adj.adjoint hB hθ hA hlc
  have hself : Elliptic.l2Pairing θ.metric (fun _ => r.h) v v = 0 := calc
    _ = Elliptic.l2Pairing θ.metric (fun _ => r.h) (r.operator θ B A u) v := by rw [hop]
    _ = Elliptic.l2Pairing θ.metric (fun _ => r.g) u (r.neg θ B A v) :=
      hadj.l2Pairing_eq_of_zero (regular hadj.hP u).2 (regular hadj.hQ v).2
        (fun x hx => Or.inl (hz x hx))
    _ = 0 := by rw [hneg, Elliptic.l2Pairing_zero_right]
  by_contra hn
  exact (Elliptic.l2Pairing_self_pos hadj.hg hadj.hQ hadj.hk (regular hadj.hQ v).1 hn).ne' hself

/-! ## Applying this to gauge derivative -/

variable [ConnectedSpace X]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [DimensionLEFour E] [CompactSpace X] in
/-- The Dirac operator here is the negative gradient. If it vanishes, we have
a parallel section. -/
private theorem parallel
    [HasBoundaryCharts X 1]
    {B : Bundle X SpinGaugeGroup} {θ : Solder X E4} {A : Connection X AdjointGaugeGroup}
    (hB : B.Regular ⊤) (hθ : B.rotationBundle.SmoothSolder ⊤ θ) (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    {v : X → GaugeAlgebra} (hv : B.gaugeAlgebraBundle.SmoothSection 1 v)
    (hop : gradientSymbol.operator θ B (joinedConnection B θ A) v = 0)
    {x : X} (hx : v x = 0) :
    v = 0 := by
  have hb : B.adjointGaugeBundle.Regular 1 := (hB.push SpinGaugeGroup.adj).of_le le_top
  have hga : B.gaugeAlgebraBundle.Regular 1 := hb.ad
  have hreg : B.gaugeAlgebraBundle.SmoothConnection 0 (Connection.ad AdjointGaugeGroup A) := by
    intro y
    exact Bundle.SmoothConnectionWithin.ad (P:=B.adjointGaugeBundle) (A:=A) (Bundle.SmoothConnectionWithin.of_le (hA y) (m:=0) le_top)
      (Set.mem_univ y) uniqueDiffOnLeaves_univ (hb y)
  refine hga.parallel_zero hreg hv ?_ hx
  funext y
  have ho : orbitDerivative B A v y = 0 := by
    apply (bijective_domainIdentification hθ y).1
    rw [map_zero]
    exact Prod.ext
      ((grad_orbitDerivative (A := A) (θ := θ) (hv y)).symm.trans (congrFun hop y))
      rfl
  exact neg_eq_zero.mp (congrArg Prod.fst ho)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [DimensionLEFour E] [CompactSpace X]
    [ConnectedSpace X] in
private theorem solder
    {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X} (h : CollarCompatible t B q) :
    B.bundle.rotationBundle.SmoothSolder ⊤ q.solderForm :=
  fun x => h.validEquation.solder x (Set.mem_univ _)

private theorem injective
    {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
    (h : CollarCompatible t B q) (hc : t.Covers)
    {A : Connection X AdjointGaugeGroup} (hA : B.bundle.adjointGaugeBundle.SmoothConnection ⊤ A)
    (m : ℕ) [HighOrder m] :
    Injective ((gradientSymbol.sobolevLaplacian m q.solderForm B.bundle (joinedConnection B.bundle q.solderForm A)).prod
      ((B.push gradientSymbol.ρ).boundaryTrace t (m+2))) := by
  have hb := h.bundle.regular_bundle
  have hs := solder h
  have hga : (B.push gradientSymbol.ρ).Compatible t := ok_ga h.tube h.bundle
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro u hu
  have hz := zero_seam h.tube hga (u:=u) (congrArg Prod.snd hu)
  have hop := positive gradientSymbol hb hs (joinedConnection_cSm hb hs hA)
    (joinedConnection_isLC (A := A) hb hs) m u (congrArg Prod.fst hu)
    (fun x hx => hz x ((hc x).resolve_left hx))
  have : HasBoundaryCharts X ⊤ := h.tube.half hc
  apply HilbertSections.val_injective
  exact parallel hb hs hA (regular hga.regular_bundle u).2 hop (hz (t.centralSlice 0) ⟨0, rfl⟩)

end

/-! ## Pair and conclusion -/

sobModels L EL
sobModels R ER
sobModels X EX
variable [CompactSpace X] [Boundaryless X]
variable [CompactSpace L] [ConnectedSpace L]
variable [CompactSpace R] [ConnectedSpace R]
include EL ER EX

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X}

private theorem both
    (m : ℕ) [HighOrder m] (h : GluingCompatible g b q)
    {AL : Connection L AdjointGaugeGroup} {AR : Connection R AdjointGaugeGroup}
    (hl : b.left.bundle.adjointGaugeBundle.SmoothConnection ⊤ AL) (hr : b.right.bundle.adjointGaugeBundle.SmoothConnection ⊤ AR) :
    Function.Bijective
      ((Row b.left.bundle (leftEq g b.rotationBundle q).solderForm AL m ∘L
        sobolevOrbitDerivative b.left.bundle AL (m+1)).prod (lieTrace g.leftTube b.left (m+2))) ∧
    Function.Bijective
      ((Row b.right.bundle (rightEq g b.rotationBundle q).solderForm AR m ∘L
        sobolevOrbitDerivative b.right.bundle AR (m+1)).prod (lieTrace g.rightTube b.right (m+2))) := by
  borelize L R X
  have bl := h.left.bundle.regular_bundle
  have br := h.right.bundle.regular_bundle
  have sl := solder h.left
  have sr := solder h.right
  rw [row_sobolevOrbitDerivative bl sl hl, row_sobolevOrbitDerivative br sr hr]
  obtain ⟨hf, hi⟩ := Transmission.laplace gradientSymbol m h
    (joinedConnection_cSm bl sl hl) (joinedConnection_cSm br sr hr)
  have sep := separate hf hi
    (injective h.left h.glue.covers_left hl m)
    (injective h.right h.glue.covers_right hr m)
  exact sep

public theorem row_orb_bijective_left
    (m : ℕ) [HighOrder m] (h : GluingCompatible g b q)
    {A : Connection L AdjointGaugeGroup}
    (hA : b.left.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) :
    Function.Bijective
      ((Row b.left.bundle (leftEq g b.rotationBundle q).solderForm A m ∘L
        sobolevOrbitDerivative b.left.bundle A (m+1)).prod (lieTrace g.leftTube b.left (m+2))) :=
  (both m h hA (h.bundle.right.regular_bundle.push SpinGaugeGroup.adj).smoothConnection_defaultConn).1

public theorem row_orb_bijective_right
    (m : ℕ) [HighOrder m] (h : GluingCompatible g b q)
    {A : Connection R AdjointGaugeGroup}
    (hA : b.right.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) :
    Function.Bijective
      ((Row b.right.bundle (rightEq g b.rotationBundle q).solderForm A m ∘L
        sobolevOrbitDerivative b.right.bundle A (m+1)).prod (lieTrace g.rightTube b.right (m+2))) :=
  (both m h (h.bundle.left.regular_bundle.push SpinGaugeGroup.adj).smoothConnection_defaultConn hA).2

end Yamabe.Boundary.Dirichlet.Laplacian

end OAI

namespace OAI

/-!
# Invertibility of gauge Laplacian with Dirichlet conditions

On either piece of a torus gluing geometry,
compose the gauge orbit derivative at a smooth reference connection
with the corresponding gauge-fixing row.
This is a connection Laplacian, and is bijective with Dirichlet conditions
by the BVP theorem (index zero on the pair of pieces) and positivity.
-/

set_option autoImplicit false

namespace Yamabe.Boundary.Dirichlet

open Manifolds Monopole Gauge Sobolev TorusCap.Boundary.Collar

sobModels L EL
sobModels R ER
sobModels X EX
variable [CompactSpace X] [Boundaryless X]
variable [CompactSpace L] [ConnectedSpace L]
variable [CompactSpace R] [ConnectedSpace R]
include EL ER EX

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X}

public theorem row_orb_bijective_left
    (m : ℕ) [HighOrder m] (h : GluingCompatible g b q)
    {A : Connection L AdjointGaugeGroup}
    (hA : b.left.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) :
    Function.Bijective
      ((Row b.left.bundle (leftEq g b.rotationBundle q).solderForm A m ∘L
        sobolevOrbitDerivative b.left.bundle A (m+1)).prod (lieTrace g.leftTube b.left (m+2))) :=
  Laplacian.row_orb_bijective_left m h hA

public theorem row_orb_bijective_right
    (m : ℕ) [HighOrder m] (h : GluingCompatible g b q)
    {A : Connection R AdjointGaugeGroup}
    (hA : b.right.bundle.adjointGaugeBundle.SmoothConnection ⊤ A) :
    Function.Bijective
      ((Row b.right.bundle (rightEq g b.rotationBundle q).solderForm A m ∘L
        sobolevOrbitDerivative b.right.bundle A (m+1)).prod (lieTrace g.rightTube b.right (m+2))) :=
  Laplacian.row_orb_bijective_right m h hA

end Yamabe.Boundary.Dirichlet

end OAI
