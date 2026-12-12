module

import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation.Coordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Katz
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation.Transversality
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import OAI.NumberTheory.Transcendence.GeometricPeriods.ProductSystems.Gluing
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalFrames
import OAI.NumberTheory.Transcendence.IteratedPeriods.Katz.Canonicity
import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionProperties

/-!
# Geometric panel calibration

A derivative in panel flat coordinates corresponds, by period comparison,
to the derivative calculated in Pith using Katz. Thus in de Rham
coordinates we get an algebraic derivative of sections fitting the panel
(`Velocity`). On the frame itself, this yields `Fits`; hence for
arbitrary sections it's given by d(v)+ωv. This proves KatzIdentification
and is also the main OAI.Analysis.MatrixConnection.connection existence step for FilteredConnectionAgreement.

Here we're working in a frame with local coordinates. To conclude
FilteredConnectionAgreement without the coordinate assumption, use soundness descent.

For variation use Withe.

Uses/adapts this project throughout.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

open Function Filter _root_.Topology
open CategoryTheory AlgebraicGeometry Module Matrix
open KaehlerDifferential MarkedSystems

namespace PeriodDerivatives

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  {n : Type} [DecidableEq n] [Fintype n]
  {Z : Cell (SchFT H.A)} {i : ℤ}

/-! ## From tests in marking space to marked test germs -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def test (g : V → H.Mark) : LocalEvaluationFamily H.E V H.A where
  U := {x | Glass g x}
  op := isOpen_iff_mem_nhds.mpr fun _ h => Glass.eventually h
  g := H.eval ∘ g
  base _ _ := RingHom.ext (H.loc _).commutes
  hol _ _ h := Glass.hol h _

def marked (m : Marking H n Z i) (g : V → H.Mark) : FlatBettiFrame (test g) Z i n where
  b y := m.b (g y)
  flat q j :=
    have c : ContinuousOn g (test g).U := fun _ h => (Glass.cont h).continuousWithinAt
    let r : C((test g).U, H.Mark) := ⟨_, c.domRestrict⟩
    m.flat (r.comp q) j

variable (P : Panel p H n)

def sectionVal (v : n → H.A) (s : H.Mark) : n → ℂ :=
  (P.P s).val *ᵥ (H.eval s ∘ v)

/-- Candidate derivative of a section (in de Rham coordinates). -/
def Velocity (v : n → H.A) (a : n → Ω[H.A⁄ℚ]) : Prop :=
  ∀ g : Plot H, HasDerivAt (sectionVal P v ∘ g.pt)
    ((P.P (g.pt 0)).val *ᵥ (g.hit ∘ a)) 0

variable {P}

lemma Velocity.unique {v} {a b} (h : Velocity P v a) (h' : Velocity P v b) : a = b := by
  funext j
  apply sub_eq_zero.mp
  apply Plot.detect
  intro g
  rw [map_sub, sub_eq_zero]
  exact congrFun (mulVec_injective_of_isUnit (P.P _).isUnit ((h g).unique (h' g))) j

open OAI.NumberTheory.Transcendence.IteratedPeriods

-- Adapted from column argument in AureoleProof (there, variation of a
-- projector column, with Sound).
lemma velocity_fits {ω} (h : P.Fits ω) (v) :
    Velocity P v (connectionOnSections ω v) := by
  intro g
  let B z := replicateCol Unit (H.eval (g.pt z) ∘ v)
  let B' := replicateCol Unit (g.hit ∘ D ℚ H.A ∘ v)
  have b : HasMatrixDerivAtZero B B' := fun _ _ => g.der _
  have e : g.hit ∘ connectionOnSections ω v = (ω.map g.hit * B 0 + B').col () := by
    ext j
    simp [connectionOnSections, LinearMap.map_smulₛₗ, Matrix.mul_apply, mul_comm, add_comm, B, B']
  have d := (h.jet g).mul b
  rw [Matrix.mul_assoc, ← Matrix.mul_add] at d
  rw [e]
  exact hasDerivAt_pi.mpr fun j => d j ()

lemma fits_exists (h : ∀ v, ∃ a, Velocity P v a) : ∃ ω, P.Fits ω := by
  choose a da using fun j : n => h (Pi.single j 1)
  refine ⟨Matrix.of (fun i j => a j i), fun g i j => ?_⟩
  have e (s : H.Mark) :
      sectionVal P (Pi.single j 1) s = (P.P s).val.col j := by
    have : (H.eval s ∘ Pi.single j 1) = Pi.single j 1 := by
      ext k; rcases eq_or_ne k j with rfl|hne <;> simp [*]
    rw [sectionVal, this, mulVec_single_one]
  have d := da j g
  simp only [Function.comp_def, e] at d
  exact hasDerivAt_pi.mp d i

variable {ι : Type} [Fintype ι] {t : ι → H.A}

lemma velocity {v : n → H.A} {c : ι → n → H.A}
    (h : ∀ g : Plot H, HasDerivAt (sectionVal P v ∘ g.pt)
      (∑ l, g.hit (D ℚ H.A (t l)) • sectionVal P (c l) (g.pt 0)) 0) :
    Velocity P v (fun j => ∑ l, c l j • D ℚ H.A (t l)) := by
  intro g
  have e : g.hit ∘ (fun j => ∑ l, c l j • D ℚ H.A (t l)) =
      ∑ l, g.hit (D ℚ H.A (t l)) • (H.eval (g.pt 0) ∘ c l) := by
    ext j
    simp [LinearMap.map_smulₛₗ, Finset.sum_apply, mul_comm]
  rw [e, mulVec_sum]
  simp_rw [mulVec_smul]
  exact h g

open Geo OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber FilteredBundleTheory OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

variable {m : Marking H n Z i} {d : Basis n H.A (Z.HN i)}
  {J : Type} [SmallCategory J] {W : Cell J} {F : J ⥤ SNC H.A}
  (e : Z ≅ inside (W.map F))

section
variable [Geo.Comparison]

lemma read_view (h : m.DefinesPeriodFrame d P) (g : Plot H) (x) (hx : Glass g.pt x) (w) :
    sectionVal P (d.equivFun w) (g.pt x) = (marked m g.pt).view x w := by
  refine (readout_bijective (m.b (g.pt x))).1 ?_
  refine (period_coords (t := H.eval (g.pt x)) (h.period (g.pt x)) _).trans ?_
  rw [LinearEquiv.symm_apply_apply]
  exact ((marked m g.pt).is_view ⟨x, hx⟩ w).symm

variable [BettiMarkingLaws] [CohomologyFiberLaws] [Betti.AnRegular]
variable {a : ι → Axis H.A} (ax : OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates H.E H.A t a)

include ax

lemma velocity_katz (h : m.DefinesPeriodFrame d P) (u) :
    Velocity P (d.equivFun (enter _ e i u))
      (fun j => ∑ l, d.equivFun (enter _ e i (Log.op W F (a l) i u)) j • D ℚ H.A (t l)) := by
  have := IsRegularRing.of_smooth H.E H.A
  apply velocity
  intro g
  obtain ⟨an, der⟩ := (marked m g.pt).diff W F e ax g.glass u
  have hh : fderiv ℂ ((test g.pt).see t) 0 1 = dview t _ g.hit :=
    (fderiv_apply_one_eq_deriv ..).trans (g.view_deriv t g.hit (fun _ => rfl)).deriv
  have p := an.differentiableAt.hasFDerivAt.hasDerivAt
  rw [der, hh] at p
  simp_rw [read_view h g _ g.glass]
  exact p.congr_of_eventuallyEq (g.glass.eventually.mono fun x hx => read_view h g _ hx _)

include e in
lemma fits_katz (h : m.DefinesPeriodFrame d P) : P.Fits P.conn := by
  have := IsRegularRing.of_smooth H.E H.A
  apply Classical.epsilon_spec
  apply fits_exists
  intro v
  obtain ⟨w, rfl⟩ := d.equivFun.surjective v
  obtain ⟨u, rfl⟩ := (enter_bijective e i).surjective w
  exact ⟨_, velocity_katz e ax h u⟩

end

lemma axes (etch : Etched t) : ∃ a, OAI.NumberTheory.Transcendence.IteratedPeriods.AxisCoordinates H.E H.A t a :=
  GeometricFamilies.Variation.axes_of_coordinates _ _ _ _ ((etched_iff t).mp etch).basis_apply

end PeriodDerivatives

open PeriodDerivatives OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe FilteredBundleTheory OAI.NumberTheory.Transcendence.IteratedPeriods.Katz

public theorem KatzIdentification.of_prerequisites
    [Geo.Comparison] [BettiMarkingLaws] [CohomologyFiberLaws] [Betti.AnRegular] : KatzIdentification := by
  intro H ι _ t etch J _ W F
  have := IsRegularRing.of_smooth H.E H.A
  obtain ⟨a, ax⟩ := axes etch
  obtain ⟨L, hL, r⟩ := Log.reads W F ax
  refine ⟨⟨L, hL⟩, ?_⟩
  intro K hK Z e i p _ n _ _ m d P h
  dsimp only
  intro x j
  have b : espalierMap W F i = Log.map W F i := rfl
  rw [b]
  obtain ⟨y, hy⟩ := (hL.iso W i).surjective (K.p.hcell W i x)
  simp_rw [← hy, ← hL.unique hK W i y x hy, ← r]
  have v := velocity_katz e ax h ((Log.map W F i).symm (L.p.hcell W i y))
  exact congrFun (v.unique (velocity_fits (fits_katz e ax h) _)) j

open GeometricPeriods (Tin)
open Geo

section
variable [Mixed] [Tagging] [BettiMarkingLaws] [CohomologyFiberLaws]
  [Betti.AnRegular] [Betti.StiffGeometry] [LogFam.EvalFacts]
  {p : ℕ} [Fact p.Prime] {H : Hall} {Z : Cell (SchFT H.A)} {i : ℤ}
  {n : Type} [DecidableEq n] [Fintype n]
  {m : Marking H n Z i} {d : Basis n H.A (Z.HN i)}

lemma variation (hz : Compatible Z)
    {R : HodgeSystem p H n} (h : m.DefinesRail R) :
    R.Horizontal := by
  intro V _ _ _ g x c an
  exact horizontal (R := marked m g) (fun y => h.mhs (g y)) hz ⟨c, an⟩

lemma sound_framed (hz : Compatible Z)
    {P : Panel p H n} (h : m.DefinesPeriodFrame d P)
    {ι : Type} [Fintype ι] {t : ι → H.A} (etch : Etched t) :
    P.Sound := by
  obtain ⟨_, ax⟩ := axes etch
  obtain ⟨_, _, _, _, ⟨e⟩⟩ := present hz
  have f := fits_katz e ax h
  exact ⟨f.cont, ⟨_, f⟩, panel_projector hz h,
    (variation hz h.toDefinesRail).griff⟩

public theorem FilteredConnectionAgreement.of_prerequisites [MarkedGeneratorLaws] [Tin] : FilteredConnectionAgreement := by
  intro p _ H Z i hz n _ _ m d P h
  apply GeometricPeriods.ProductSystems.Skinned.sound
  intro s
  obtain ⟨J, f, at_s, principal, ι, _, t, etch⟩ := oriel_etched s
  have c := Z.isCart_bc (Sp.map f.ψ)
  obtain ⟨_, pt⟩ := BettiMarkingLaws.pull m f _ c
  obtain ⟨_, k, -⟩ := MarkedGeneratorLaws.panel_pull hz c pt h
  exact ⟨J, f, principal, ⟨_, at_s⟩, sound_framed (hz.pull c) k etch⟩

public theorem GriffithsVariation.of_prerequisites (ha : FilteredConnectionAgreement) : GriffithsVariation where
  sound := ha
  horizontal hz := variation hz
  disks hz := by
    intro n _ _ U o f g hg base hol b flat M hm x hx
    let s : LocalEvaluationFamily ℂ ℂ _ := ⟨_, o, g, base, hol⟩
    have : f = s.pt := ContinuousMap.ext fun y => (hg y).symm
    subst f
    exact PeriodDerivatives.horizontal (s := s) (R := ⟨b, flat⟩) hm hz hx

end

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
