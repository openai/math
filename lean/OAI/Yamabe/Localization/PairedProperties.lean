module

public import OAI.Yamabe.Localization.PairedProblem
public import OAI.Yamabe.Gauge.SmoothingCriterion
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
import OAI.Yamabe.Localization.PairedLemmas
import OAI.Yamabe.CountTransfer.GluedEquations
import OAI.Yamabe.Localization.CylinderTraceLimit
import OAI.Yamabe.CountTransfer.Gluing
import OAI.Yamabe.TorusCap.Slope.SlopeRoots
import OAI.Yamabe.TorusCap.Cigar.TransmissionConcrete
import OAI.Yamabe.TorusCap.DegreeGluing.ReferenceSize
import OAI.Yamabe.TorusCap.Boundary.CollarStandardEquation
import OAI.Yamabe.TorusCap.Boundary.CollarTrace
import OAI.Yamabe.TorusCap.CollarGauge.GaugeProblemValidity
import OAI.Yamabe.Manifolds.Tube.Boundary
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Gauge.SobolevEquation
import Mathlib.Tactic.NormNum
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeSobolev
import OAI.Yamabe.Gauge.BoundaryRegularity

/-!
Gauge invariance, continuity of traces and closedness of the solution conditions for the
paired problem.
-/

namespace OAI

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.PairEstimates

open Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open Filter Topology
open scoped Yamabe.NormedInstances

namespace PairedProblem

variable (P : PairedProblem)

-- Geometric properties of the paired domains

-- Cutting a filled sector gives CollarCompatible on each side and the
-- interior smoothing hypothesis needed for regularity of pairs.
private theorem geometry :
    CollarCompatible P.tubeE P.e P.s.exteriorEquation ∧
    CollarCompatible P.tubeC P.cap P.qC ∧
    Smoothable P.e.bundle P.s.exteriorEquation P.tubeE.seam gaugeOrder ∧
    Smoothable trivialCapBundle P.qC P.tubeC.seam gaugeOrder := by
  obtain ⟨B, v, mark, u, fr, fit⟩ := P.compatible.fill P.sector P.label
  have ready := CountTransfer.Matching.glueReady fit P.compatible
  have left := ready.left
  have right := ready.right
  have smooth := smoothable_pair ready gaugeOrder
  rw [P.compatible.left_collar, fit.leftEq P.compatible] at left smooth
  rw [P.compatible.right_collar, fit.rightEq P.compatible] at right smooth
  exact ⟨left, right, smooth⟩

private theorem width_pos : (1 : ℝ) / 8 < 1 / 4 := by norm_num

public theorem exteriorEstimates : CollarCompatible P.tubeE P.e P.s.exteriorEquation := P.geometry.1

public theorem capEstimates : CollarCompatible P.tubeC P.cap P.qC := P.geometry.2.1

public theorem sideE : P.tubeE.side = .neg := P.compatible.side

public theorem sideC : P.tubeC.side = .pos := rfl

public theorem widthE : 1 / 8 < P.tubeE.width := lt_of_lt_of_eq width_pos P.compatible.width.symm

public theorem widthC : 1 / 8 < P.tubeC.width := width_pos

public theorem coversExterior : P.tubeE.Covers := P.compatible.covers

public theorem coversCap : P.tubeC.Covers := by
  have := (P.compatible.glue P.p).covers_right
  rw [P.compatible.right_collar] at this
  exact this

public theorem bdryE (z) : ¬ Inside (P.tubeE.centralSlice z) :=
  P.exteriorEstimates.tube.not_inside (by rw [P.sideE]; exact nofun) ⟨z, rfl⟩

public theorem bdryC (z) : ¬ Inside (P.tubeC.centralSlice z) :=
  P.capEstimates.tube.not_inside (by rw [P.sideC]; exact nofun) ⟨z, rfl⟩

public theorem smoothable :
    Smoothable P.e.bundle P.s.exteriorEquation P.tubeE.seam gaugeOrder ∧
    Smoothable trivialCapBundle P.qC P.tubeC.seam gaugeOrder := P.geometry.2.2

public theorem memAlcove : P.φ ∈ Chambers.alcove := (P.s.slope P.p).labels_subset_alcove P.label

/-- Include an auxiliary cap when testing an exterior solution. -/
public theorem dummy : ∃ y, P.solvesCap y ∧ P.capTrace y = referenceTrace P.φ ∧ P.capSize y = 0 := by
  have h := Slope.root_labels P.label
  exact ⟨Cigar.capField P.φ, Cigar.f_capField h, Cigar.tr_capField h,
    DegreeGluing.tubeSize_capField P.label⟩

-- Gauge transformations

section

variable {c : BoundaryAction} {i : InteriorProblem c}

private theorem sol_act (good : i.IsEquivariantProblem) (g : i.GaugeGroup) {x}
    (h : i.equation x = 0) :
    i.equation (i.action.act g x) = 0 := by rw [good.f_action, h, map_zero]

private theorem trace_act (good : i.IsEquivariantProblem) {g} (hg : i.gaugeTrace g = 1) (x) :
    i.traceMap (i.action.act g x) = i.traceMap x := by rw [good.tr_action, hg, AffineAction.one_act]

private theorem fixes {g} (hg : i.gaugeTrace g = 1) (z) :
    c.action.act (i.gaugeTrace g) z = z := by rw [hg, AffineAction.one_act]

private theorem closed_sol (good : i.IsEquivariantProblem) : IsClosed {x | i.equation x = 0} :=
  isClosed_eq good.contDiff_f.continuous continuous_const

end

public theorem mulE (g₁ g₂ x) : P.actE (g₁ * g₂) x = P.actE g₁ (P.actE g₂ x) :=
  (configurationAction P.e.bundle (gaugeOrder + 1)).mul_act _ _ _

public theorem mulC (k₁ k₂ y) : capAct (k₁ * k₂) y = capAct k₁ (capAct k₂ y) :=
  (configurationAction trivialCapBundle (gaugeOrder + 1)).mul_act _ _ _

variable {P}

public theorem dirE.mul {g₁ g₂} (h₁ : P.dirE g₁) (h₂ : P.dirE g₂) : P.dirE (g₁ * g₂) := by
  intro z
  change g₁ _ * g₂ _ = 1
  rw [h₁ z, h₂ z, one_mul]

public theorem dirC.mul {k₁ k₂} (h₁ : P.dirC k₁) (h₂ : P.dirC k₂) : P.dirC (k₁ * k₂) := by
  intro z
  change k₁ _ * k₂ _ = 1
  rw [h₁ z, h₂ z, one_mul]

variable (P)

theorem solvesExterior_act (g) {x} (h : P.solvesExterior x) : P.solvesExterior (P.actE g x) :=
  sol_act (collarProblem_good P.exteriorEstimates) g h

theorem solvesCap_act (k) {y} (h : P.solvesCap y) : P.solvesCap (capAct k y) :=
  sol_act (collarProblem_good P.capEstimates) k h

theorem clamp_act (g x) : P.clamp (P.actE g x) = P.clamp x :=
  P.clampOK.invariant P.e P.sector g x

theorem exteriorSize_act {g} (hg : P.dirE g) (θ x) : P.exteriorSize θ
    (P.actE g x) = P.exteriorSize θ x :=
  tubeSize_act P.exteriorEstimates.tube P.widthE P.exteriorEstimates.bundle (θ := θ) (g := g)
    (fixes ((collarProblem_traceGauge_eq_one_iff P.exteriorEstimates g).mpr hg) (referenceTrace θ)) x

theorem capSize_act {k} (hk : P.dirC k) (y) : P.capSize (capAct k y) = P.capSize y :=
  tubeSize_act P.capEstimates.tube P.widthC P.capEstimates.bundle (θ := P.φ) (g := k)
    (fixes ((collarProblem_traceGauge_eq_one_iff P.capEstimates k).mpr hk) (referenceTrace P.φ)) y

theorem exteriorTrace_act {g} (hg : P.dirE g) (x) : P.exteriorTrace
    (P.actE g x) = P.exteriorTrace x :=
  trace_act (collarProblem_good P.exteriorEstimates) ((collarProblem_traceGauge_eq_one_iff P.exteriorEstimates g).mpr hg) x

theorem capTrace_act {k} (hk : P.dirC k) (y) : P.capTrace (capAct k y) = P.capTrace y :=
  trace_act (collarProblem_good P.capEstimates) ((collarProblem_traceGauge_eq_one_iff P.capEstimates k).mpr hk) y

variable {P}
variable {tx : Bool}

/-- Gauge invariance of the paired test. -/
public theorem Solves.act {θ h x y g k} (liv : P.Solves tx θ h x y) (hg : P.dirE g) (hk : P.dirC k) :
    P.Solves tx θ h (P.actE g x) (capAct k y) where
  memAlcove := liv.memAlcove
  parameterRange := liv.parameterRange
  solvesExterior := P.solvesExterior_act g liv.solvesExterior
  solvesCap := P.solvesCap_act k liv.solvesCap
  test := by rw [P.exteriorTrace_act hg, P.capTrace_act hk]; exact liv.test
  clamp := by rw [P.clamp_act]; exact liv.clamp
  exteriorSize := by rw [P.exteriorSize_act hg]; exact liv.exteriorSize
  capSize := by rw [P.capSize_act hk]; exact liv.capSize

/-- Transfer estimates from a gauge-fixed representative. -/
public theorem StrictBounds.back {ε θ x y g k} (hg : P.dirE g) (hk : P.dirC k)
    (good : P.StrictBounds ε tx θ (P.actE g x) (capAct k y)) : P.StrictBounds ε tx θ x y where
  clamp := by rw [← P.clamp_act g]; exact good.clamp
  exteriorSize := by rw [← P.exteriorSize_act hg]; exact good.exteriorSize
  capSize := by rw [← P.capSize_act hk]; exact good.capSize
  free := free_back P.actE P.mulE good.free
  near ht := by
    have near := good.near ht
    rw [P.exteriorTrace_act hg, P.capTrace_act hk] at near
    obtain ⟨m, hm, hd⟩ := near.cap
    refine ⟨near.exteriorTrace, near.capTrace, m * k, dirC.mul hm hk, ?_⟩
    change dist (capAct (m * k) y) _ < _
    rw [mulC]
    exact hd

-- Raw traces and equations

public theorem Solves.edges {θ h x y} (liv : P.Solves tx θ h x y) :
    BoundaryConditions tx P.φ θ h (P.exteriorTrace x) (P.capTrace y) P.ρ
      P.tubeE P.e (configuration x) P.tubeC P.cap (configuration y) where
  test := liv.test
  parameterRange := liv.parameterRange
  exteriorTrace := by
    funext z
    rw [exteriorTrace, TangentialTrace.coeTrace_symm_apply, P.exteriorEstimates.configurationTrace_eval]
  capTrace := by
    funext z
    rw [capTrace, TangentialTrace.coeTrace_symm_apply, P.capEstimates.configurationTrace_eval]
  exteriorSize := liv.exteriorSize
  capSize := liv.capSize

public theorem Solves.raw {θ h x y} (liv : P.Solves tx θ h x y) (cl : P.SmoothPair x y) :
    BoundedSolutions P.s P.e (P.s.slope P.p) tx P.φ θ h (P.exteriorTrace x) (P.capTrace y) P.ρ (configuration x) (configuration y) where
  smoothExterior := cl.1
  solvesExterior := (Q_eq_zero_iff _ gaugeOrder P.exteriorEstimates.validEquation _).mp liv.solvesExterior
  smoothCap := cl.2
  solvesCap := (Q_eq_zero_iff _ gaugeOrder P.capEstimates.validEquation _).mp liv.solvesCap
  edges := liv.edges
  clamp := liv.clamp
  memAlcove := liv.memAlcove

-- Passing to fixed-geometry limits

variable (P)

theorem closed_solvesExterior : IsClosed {x | P.solvesExterior x} :=
    closed_sol (collarProblem_good P.exteriorEstimates)

theorem closed_solvesCap : IsClosed {y | P.solvesCap y} :=
    closed_sol (collarProblem_good P.capEstimates)

theorem continuous_exteriorTrace : Continuous P.exteriorTrace :=
  (collarProblem_good P.exteriorEstimates).contDiff_tr.continuous

theorem continuous_capTrace : Continuous P.capTrace :=
  (collarProblem_good P.capEstimates).contDiff_tr.continuous

theorem continuous_clamp : Continuous P.clamp :=
  P.clampOK.continuous P.e P.sector

theorem continuous_exteriorSize : Continuous (Function.uncurry P.exteriorSize) :=
  continuous_tubeSize P.exteriorEstimates.tube P.widthE P.exteriorEstimates.bundle

private theorem fixed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B → ℝ} (hf : Continuous (Function.uncurry f)) (a : A) : Continuous (f a) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem continuous_capSize : Continuous P.capSize :=
  fixed (f := fun θ y => tubeSize P.tubeC P.cap θ (configuration y))
    (continuous_tubeSize P.capEstimates.tube P.widthC P.capEstimates.bundle) P.φ

variable {L : Filter ℕ} [L.NeBot]

omit [L.NeBot] in
private theorem apply_lim {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {x : ℕ → A} {a} (hx : Tendsto x L (𝓝 a)) :
    Tendsto (fun i => f (x i)) L (𝓝 (f a)) :=
  hf.continuousAt.tendsto.comp hx

omit [L.NeBot] in
private theorem pair_lim {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B → ℝ} (hf : Continuous (Function.uncurry f))
    {x : ℕ → A} {y : ℕ → B} {a b} (hx : Tendsto x L (𝓝 a)) (hy : Tendsto y L (𝓝 b)) :
    Tendsto (fun i => f (x i) (y i)) L (𝓝 (f a b)) :=
  hf.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

public theorem live_limit {θ : ℕ → TorusAngles} {h : ℕ → ℝ}
    {x : ℕ → P.ExteriorSpace} {y : ℕ → CapConfigurations} {θ₀ h₀ x₀ y₀}
    (liv : ∀ i, P.Solves tx (θ i) (h i) (x i) (y i))
    (alc : θ₀ ∈ Chambers.alcove) (h01 : h₀ ∈ Set.Icc 0 1)
    (hθ : Tendsto θ L (𝓝 θ₀)) (hh : Tendsto h L (𝓝 h₀))
    (hx : Tendsto x L (𝓝 x₀)) (hy : Tendsto y L (𝓝 y₀)) :
    P.Solves tx θ₀ h₀ x₀ y₀ where
  memAlcove := alc
  parameterRange := h01
  solvesExterior := P.closed_solvesExterior.mem_of_tendsto hx (.of_forall fun i => (liv i).solvesExterior)
  solvesCap := P.closed_solvesCap.mem_of_tendsto hy (.of_forall fun i => (liv i).solvesCap)
  test := TraceTest.lim hθ hh
    (apply_lim P.continuous_exteriorTrace hx)
    (apply_lim P.continuous_capTrace hy) (.of_forall fun i => (liv i).test)
  clamp := le_of_tendsto (apply_lim P.continuous_clamp hx)
    (.of_forall fun i => (liv i).clamp)
  exteriorSize := le_of_tendsto (pair_lim P.continuous_exteriorSize hθ hx)
    (.of_forall fun i => (liv i).exteriorSize)
  capSize := le_of_tendsto (apply_lim P.continuous_capSize hy)
    (.of_forall fun i => (liv i).capSize)

end PairedProblem

end Yamabe.Localization.Seam.PairEstimates

end OAI
