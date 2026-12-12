module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.FlatBettiFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadCoordinateCharts
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleDiskTransport
import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadPresentations
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.Analysis.MultivariableLinearODE
import OAI.Analysis.ODE.Linear
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Horizontal comparison in marked Betti and de Rham frames

Along each étale coordinate, flat Betti sections satisfy the equation
given by the Katz operator. The coordinate equations give a holomorphic
comparison matrix and a connection on disks. Disk lifts show this
connection is unique.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open PeriodRelations PeriodRelations.Marked PeriodRelations.Adelic.Relative.GenericFiber
open AlgebraicGeometry CategoryTheory KaehlerDifferential Filter TopologicalSpace
open scoped _root_.Topology
open LogFam

@[expose] public section

/--
Coordinates and corresponding axes.
The axes are projections relative to which to compute directional
Katz operators via the one-direction Katz formula (`Axis.op`).
-/
structure AxisCoordinates (E A : Type) [CommRing E] [CommRing A] [Algebra E A]
    {ι : Type} (t : ι → A) (a : ι → Axis A) : Prop where
  basis : ∃ b : Module.Basis ι A Ω[A⁄E], ∀ i, b i = D E A (t i)
  self (i) : (a i).t = t i
  other (i j) : j ≠ i → ∃ c, (a i).const c = t j
  factor (i) : ∃ σ, (a i).const.comp σ = algebraMap E A

end

namespace MarkedSpread
namespace SpreadFrame

variable {W : MarkedSpread} {Z : Cell (SchFT W.A)} {i : ℤ}
variable {n : Type} [DecidableEq n] [Fintype n] {F : SpreadFrame W Z i n}

/-- Derivative along an étale coordinate. Solving for the given initial value
and lifting horizontal classes proves on a whole subdisk that the given
section in de Rham coordinates is this solution. -/
public theorem IsFlatBettiSection.hasDerivAt [MumfordTate.FrameMixed] [Betti.AnRegular]
    {S : Set ℂ} {p : ℂ → W.A →+* ℂ} {v : ℂ → n → ℂ}
    (hv : F.IsFlatBettiSection (fun x : S => p x) (fun x : S => v x))
    (L : F.SmoothFrame) (a : Axis W.A) (z : ℂ)
    (h : ∀ᶠ x in 𝓝 z, x ∈ S ∧
      (∀ r, AnalyticAt ℂ (fun u => p u r) x) ∧
      p x a.t = x ∧ (p x).comp a.const = (p z).comp a.const) :
    HasDerivAt v (- (((L.axisMatrix a).map (p z)).mulVec (v z))) z := by
  obtain ⟨ρ, hρ, ball, solve⟩ := OAI.Analysis.ODE.Linear.matrix
    (fun k l y => p y (L.axisMatrix a k l)) (fun _ _ => h.self_of_nhds.2.1 _) _ h
  obtain ⟨g, init, dg⟩ := solve (v z)
  let U : Opens ℂ := ⟨Metric.ball z ρ, Metric.isOpen_ball⟩
  have hz : z ∈ U := Metric.mem_ball_self hρ
  have : ContractibleSpace U := (convex_ball z ρ).contractibleSpace ⟨z, hz⟩
  let c : C(U, S) :=
    ⟨fun u => ⟨u, (ball u.property).1⟩, continuous_subtype_val.subtype_mk _⟩
  let b : EtaleCoordinateDisk a U :=
    { eval := fun u => p u
      κ := _
      base := fun u => (ball u.property).2.2.2
      coord := fun u => (ball u.property).2.2.1
      hol :=
        { toFun := fun r => HolFunc.mk _ (fun _ hu => (ball hu).2.1 r)
          map_zero' := HolFunc.ext fun u => map_zero (p u)
          map_one' := HolFunc.ext fun u => map_one (p u)
          map_add' := fun _ _ => HolFunc.ext fun u => map_add (p u) _ _
          map_mul' := fun _ _ => HolFunc.ext fun u => map_mul (p u) _ _ }
      eval_hol := fun _ => RingHom.ext fun _ => rfl }
  obtain ⟨x, hx⟩ := b.exists_flatSection L.G L.smooth L.U i L.interior.e (L.axisMatrix a)
    (fun _ => (L.interior.e.sum_repr _).symm) g (fun l u => dg l u u.property)
  have same := eq_of_agree_at_point L.interior (hv.comp c) b.probe.continuous (fun u l => g l u)
    ⟨z, hz⟩ (funext init) x hx
  refine hasFDerivAtFilter_pi'.mpr fun k => ?_
  change HasDerivAt (fun x => v x k) _ z
  have deriv := dg k z hz
  simp_rw [init] at deriv
  exact deriv.congr_of_eventuallyEq ((U.isOpen.eventually_mem hz).mono fun u hu =>
    congrFun (same ⟨u, hu⟩).symm k)

end SpreadFrame
variable {W : MarkedSpread} {ι : Type} [Fintype ι]
variable {Z : Cell (SchFT W.A)} {d : ℤ}
variable {n : Type} [DecidableEq n] [Fintype n]

@[expose] public section

/-- Write a form in coordinates. -/
def connectionForm (t : ι → W.A) (c : ι → Matrix n n W.A) : Matrix n n Ω[W.A⁄W.E] :=
  Matrix.of fun k l => ∑ i, c i k l • D W.E W.A (t i)

namespace SpreadFrame

/-- Coordinate differential equation of comparisons of Betti sections:
analytic solution and exact derivative. -/
def SatisfiesCoordinateEquations (F : SpreadFrame W Z d n) (t : ι → W.A) (c : ι → Matrix n n W.A) : Prop :=
  ∀ (s : Set (ι → ℂ)) (p : (ι → ℂ) → W.A →+* ℂ), CoordinateChart t s p →
    ∀ (v : (ι → ℂ) → n → ℂ), F.IsFlatBettiSection (p ∘ (Subtype.val : s → _)) (v ∘ Subtype.val) →
    ∀ x ∈ s, AnalyticAt ℂ v x ∧ ∀ q,
      fderiv ℂ v x q = - ((∑ i, q i • (c i).map (p x)).mulVec (v x))

structure HasCalibratedConnection (F : SpreadFrame W Z d n) (ω : Matrix n n Ω[W.A⁄W.E]) : Prop where
  smoothFrames : F.HasSmoothFrames
  uniqueBettiCoordinates : F.HasUniqueBettiCoordinates
  coordinates : ∃ (ι : Type) (_ : Fintype ι) (t : ι → W.A) (a : ι → Axis W.A),
    AxisCoordinates W.E W.A t a ∧ HasCoordinateCharts t ∧
    ∀ L : F.SmoothFrame, ω = connectionForm t (L.axisMatrix ∘ a) ∧ F.SatisfiesCoordinateEquations t (L.axisMatrix ∘ a)

end SpreadFrame

/-- The comparison in the given frames satisfies a unique connection, whose
coefficients are the Katz operators of every smooth realization of those frames. -/
def CalibratedFrameComparison : Prop :=
  ∀ (W : MarkedSpread) (Z : Cell (SchFT W.A)) (d : ℤ)
    (n : Type) [DecidableEq n] [Fintype n] (F : SpreadFrame W Z d n)
    (P : W.Cover → Matrix n n ℂ),
    F.RealizesComparison P →
    Continuous P ∧ (∃! ω, IsHorizontalOnDisks W.pointAt P ω) ∧
      ∀ ω, IsHorizontalOnDisks W.pointAt P ω → F.HasCalibratedConnection ω

public theorem HorizontalFrameComparison.of_calibrated (e : CalibratedFrameComparison) : HorizontalFrameComparison := by
  intro W Z d n _ _ F P h
  obtain ⟨c, u, _⟩ := e W Z d n F P h
  exact ⟨c, u.exists⟩

end

private structure CompatibleAxes (t : ι → W.A) (a : ι → Axis W.A) : Prop where
  axes : AxisCoordinates W.E W.A t a
  cover : HasCoordinateCharts t
  constantCoordinates (i : ι) (p q : W.A →+* ℂ) :
    p.comp (algebraMap W.E W.A) = q.comp (algebraMap W.E W.A) →
    (∀ j, j ≠ i → p (t j) = q (t j)) →
    p.comp (a i).const = q.comp (a i).const

-- An axis separates one variable from the remaining coordinates.
open MvPolynomial Polynomial in
private lemma exists_compatibleAxes {t : ι → W.A} (h : (algebraMap W.E W.A).FormalChart t) :
    ∃ a, CompatibleAxes t a := by
  classical
  let B (i : ι) := MvPolynomial {j // j ≠ i} W.E
  let σ (i : ι) : Polynomial (B i) ≃ₐ[W.E] MvPolynomial ι W.E :=
    (optionEquivLeft W.E _).symm.trans (renameEquiv W.E (Equiv.optionSubtypeNe i))
  let φ := MvPolynomial.aeval (R := W.E) t
  let a (i : ι) : Axis W.A :=
    { B := B i
      poly := φ.toRingHom.comp (σ i).toAlgHom.toRingHom
      ét := RingHom.Etale.stableUnderComposition _ _
        (.of_bijective (σ i).bijective) (h.etale
          (RingHom.finitePresentation_algebraMap.mpr inferInstance)) }

  have const (i : ι) (x : W.E) :
      (a i).const (algebraMap W.E (B i) x) = algebraMap W.E W.A x :=
    (φ.comp (σ i).toAlgHom).commutes x
  have other (i) (j : {j // j ≠ i}) : (a i).const (MvPolynomial.X j) = t j.val := by
    change φ (σ i (Polynomial.C _)) = _
    simp [B, σ, φ]
  have self (i) : (a i).t = t i := by
    change φ (σ i Polynomial.X) = _
    simp [B, σ, φ]
  refine ⟨a, ⟨⟨h.basis, h.basis_apply⟩, self, fun i j hj => ⟨_, other i ⟨j, hj⟩⟩,
    fun i => ⟨_, RingHom.ext (const i)⟩⟩, hasCoordinateCharts h, fun i p q eq same => ?_⟩
  refine MvPolynomial.ringHom_ext (fun x => ?_) (fun j => ?_)
  · change p ((a i).const (algebraMap W.E (B i) x)) = q ((a i).const (algebraMap W.E (B i) x))
    rw [const]
    exact DFunLike.congr_fun eq x
  · change p ((a i).const (MvPolynomial.X j)) = q ((a i).const (MvPolynomial.X j))
    rw [other, same j j.property]

private lemma exists_compatibleAxes_on_spread (W : MarkedSpread) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → W.A) (a : ι → Axis W.A), CompatibleAxes t a := by
  classical
  let t := fun i : ↥(Set.range W.P.map)ᶜ => W.P.val i
  exact ⟨_, inferInstance, t, exists_compatibleAxes
    (.of_basis inferInstance W.P.basisKaehler W.P.basisKaehler_apply)⟩

variable {t : ι → W.A} {a : ι → Axis W.A} {F : SpreadFrame W Z d n}

open Function in
private lemma satisfiesCoordinateEquations [MumfordTate.FrameMixed] [Betti.AnRegular]
    (h : CompatibleAxes t a) (L : F.SmoothFrame) :
    F.SatisfiesCoordinateEquations t (L.axisMatrix ∘ a) := by
  classical
  intro s p hs v hv x hx
  let A := fun i y => (L.axisMatrix (a i)).map (p y)
  have part (y) (hy : y ∈ s) (i : ι) :
      HasDerivAt (fun z => v (update y i z)) (- ((A i y).mulVec (v y))) (y i) := by
    let U := update y i ⁻¹' s
    let c : C(U, s) :=
      ⟨fun z => ⟨_, z.property⟩,
        (continuous_iff_continuousAt.mpr fun _ =>
          (OAI.Analysis.analyticAt_update y i _).continuousAt.comp continuousAt_subtype_val).subtype_mk _⟩

    have flat : F.IsFlatBettiSection (fun z : U => p (update y i z)) (fun z => v (update y i z)) := hv.comp c
    have eq : update y i (y i) = y := update_eq_self _ _
    have dg := flat.hasDerivAt (p := fun z => p (update y i z))
      (v := fun z => v (update y i z)) L (a i) (y i) (by
        filter_upwards [(OAI.Analysis.analyticAt_update y i (y i)).continuousAt.eventually
          (hs.isOpen.eventually_mem (eq.symm ▸ hy))] with z hz
        refine ⟨hz, fun r => (hs.hol r _ hz).comp (OAI.Analysis.analyticAt_update _ _ _),
          ?_, h.constantCoordinates i _ _ (hs.const ..) (fun j hj => ?_)⟩
        · rw [h.axes.self, hs.coord hz, update_self]
        · rw [eq, hs.coord hz, hs.coord hy, update_of_ne hj])
    simpa only [eq] using dg
  have an : AnalyticAt ℂ v x := OAI.Analysis.analyticAt_of_matrix_partialDerivatives A v
    ((hs.isOpen.eventually_mem hx).mono fun y hy i =>
      ⟨fun _ _ => (hs.hol _ _ hy).continuousAt, part y hy i⟩)
  exact ⟨an, OAI.Analysis.fderiv_mulVec_of_partialDerivatives _ v an (part _ hx)⟩

variable {c : ι → Matrix n n W.A}

omit [DecidableEq n] [Fintype n] in
private lemma contract_connectionForm (γ : AnalyticDisk W.E W.A) :
    (connectionForm t c).map γ.contractDifferential =
      ∑ i, γ.velocity (t i) • ((c i).map (γ.point 0)) := by
  ext k l
  simp only [connectionForm, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smulₛₗ, γ.contractDifferential_D, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

variable {P : W.Cover → Matrix n n ℂ}

private lemma exists_analyticColumn [MumfordTate.FrameMixed] (ht : HasCoordinateCharts t) (hs : F.SatisfiesCoordinateEquations t c)
    (hP : F.RealizesComparison P) (j : n) (x : W.Cover) :
    ∃ v : (ι → ℂ) → n → ℂ,
      (∀ᶠ y in 𝓝 x, v (W.pointAt y ∘ t) = (P y).col j) ∧
      AnalyticAt ℂ v (W.pointAt x ∘ t) ∧
      ∀ q, fderiv ℂ v (W.pointAt x ∘ t) q =
        - ((∑ i, q i • ((c i).map (W.pointAt x))) * P x).col j := by
  obtain ⟨e, hx, coord, chart⟩ := ht.coverChart x
  have eq (y) : W.pointAt y ∘ t = e y := (funext (coord y)).symm
  simp only [eq]
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let s := Metric.ball (e x) r
  have hsx : e x ∈ s := Metric.mem_ball_self hr
  have : ContractibleSpace s := (convex_ball _ _).contractibleSpace ⟨_, hsx⟩
  let g : C(s, W.Cover) := ⟨_, (e.continuousOn_symm.mono sub).domRestrict⟩
  let v := fun z => (P (e.symm z)).col j
  obtain ⟨an, deriv⟩ := hs s _ (chart.mono Metric.isOpen_ball sub) v
    (hP.isFlatBettiSection g j) (e x) hsx
  refine ⟨v, ?_, an, fun q => ?_⟩
  · filter_upwards [e.open_source.eventually_mem hx] with y hy
    simp only [v, e.left_inv hy]
  · rw [deriv]
    simp only [v, e.left_inv hx]
    rfl

private lemma continuous_and_horizontal [MumfordTate.FrameMixed] (ht : HasCoordinateCharts t) (hs : F.SatisfiesCoordinateEquations t c)
    (hP : F.RealizesComparison P) :
    Continuous P ∧ IsHorizontalOnDisks W.pointAt P (connectionForm t c) := by
  constructor
  · refine continuous_matrix fun k j => continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨v, eq, an, _⟩ := exists_analyticColumn ht hs hP j x
    have ct : ContinuousAt (fun y => (P y).col j) x :=
      (an.continuousAt.comp (f := fun y => W.pointAt y ∘ t)
        (continuous_pi (fun i => W.continuous_pointAt (t i))).continuousAt).congr eq
    exact (continuous_apply k).continuousAt.comp ct
  intro γ y cy hy k j
  obtain ⟨v, eq, an, deriv⟩ := exists_analyticColumn ht hs hP j (y 0)
  have dv : HasDerivAt (fun z => W.pointAt (y z) ∘ t) (fun i => γ.velocity (t i)) 0 := by
    refine hasDerivAt_pi.mpr fun i => (γ.hasDerivAt_velocity _).congr_of_eventuallyEq ?_
    filter_upwards [hy] with z hz using DFunLike.congr_fun hz (t i)
  have f := an.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dv
  rw [deriv, hy.self_of_nhds, ← contract_connectionForm] at f
  exact hasDerivAt_pi.mp (f.congr_of_eventuallyEq
    (f₁ := fun z => (P (y z)).col j) ((cy.eventually eq).mono fun _ h => h.symm)) k

public theorem CalibratedFrameComparison.of_comparison [MumfordTate.FrameMixed] [Betti.AnRegular] [Betti.StiffGeometry] :
    CalibratedFrameComparison := by
  intro W Z d n _ _ F P hP
  have inv (x) : IsUnit (P x) := by
    rw [← hP x (Fiber.std ..)]
    exact Units.isUnit _
  have uniq {ω ν} (h : IsHorizontalOnDisks W.pointAt P ω) (k : IsHorizontalOnDisks W.pointAt P ν) : ω = ν :=
    h.unique k W.exists_lift_analyticDisk inv
  obtain ⟨ι, _, t, a, h⟩ := exists_compatibleAxes_on_spread W
  obtain ⟨L⟩ := F.hasSmoothFrames.nonempty
  obtain ⟨ct, fit⟩ := continuous_and_horizontal h.cover (satisfiesCoordinateEquations h L) hP
  exact ⟨ct, ⟨_, fit, fun _ k => uniq k fit⟩, fun ω hw =>
    ⟨F.hasSmoothFrames, F.hasUniqueBettiCoordinates, ι, inferInstance, t, a, h.axes, h.cover, fun L' =>
      ⟨uniq hw (continuous_and_horizontal h.cover (satisfiesCoordinateEquations h L') hP).2, satisfiesCoordinateEquations h L'⟩⟩⟩

public theorem CalibratedFrameComparison.holds : CalibratedFrameComparison :=
  @CalibratedFrameComparison.of_comparison MumfordTate.FrameMixed.assembled Betti.AnRegular.assembled Betti.StiffGeometry.assembled

public theorem HorizontalFrameComparison.holds : HorizontalFrameComparison :=
  HorizontalFrameComparison.of_calibrated CalibratedFrameComparison.holds

end MarkedSpread
end OAI.NumberTheory.Transcendence.IteratedPeriods
