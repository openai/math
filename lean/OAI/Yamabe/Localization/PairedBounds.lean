module

public import OAI.Yamabe.Localization.PairedProblem
public import OAI.Yamabe.Localization.CollarGluingDef
import OAI.Yamabe.Localization.PairedProperties
import OAI.Yamabe.Localization.PairedLemmas
import OAI.Yamabe.Localization.CollarGluingCompact
import OAI.Yamabe.Localization.CollarGluingSmooth
import OAI.Yamabe.TorusCap.Chambers.Chamber

namespace OAI

/-!
Smooth estimates imply the required bounds for paired solutions.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.PairEstimates

open Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open Filter Topology
open scoped Yamabe.NormedInstances

namespace PairedProblem

variable {P : PairedProblem} {L ε : ℝ} {tx : Bool}

@[expose]
public def CurvatureControlled (P : PairedProblem) (L : ℝ) (x : P.ExteriorSpace)
    (y : CapConfigurations) : Prop :=
  Patch.CurvatureControlled P.s.exteriorEquation P.e.bundle (configuration x) L ∧ Patch.CurvatureControlled P.qC trivialCapBundle (configuration y) L

/-- Smooth estimates needed to close the guards and give ready games.
Tiny ASD curvature energy, bounded spinor, strict guards, exterior freeness, cap proximity. -/
@[expose]
public def HasUniformBounds (P : PairedProblem) (L ε : ℝ) : Prop :=
  ∀ ⦃tx θ h x y⦄, P.Solves tx θ h x y → P.SmoothPair x y → P.CurvatureControlled L x y ∧ P.StrictBounds ε tx θ x y

-- From smooth to Sobolev conclusions

theorem Solves.smooth {θ h x y} (liv : P.Solves tx θ h x y) :
    ∃ g k, P.dirE g ∧ P.dirC k ∧ P.SmoothPair (P.actE g x) (capAct k y) := by
  obtain ⟨⟨g, hg, hx⟩, k, hk, hy⟩ := Patch.smooth_pair
    P.exteriorEstimates P.sideE P.widthE P.coversExterior
    P.capEstimates P.sideC P.widthC P.coversCap
    P.smoothable.1 P.smoothable.2 liv.solvesExterior liv.solvesCap liv.edges
  exact ⟨g, k, hg, hk, hx, hy⟩

theorem HasUniformBounds.gain (safe : P.HasUniformBounds L ε) {θ h x y}
    (liv : P.Solves tx θ h x y) : P.StrictBounds ε tx θ x y := by
  obtain ⟨g, k, hg, hk, clear⟩ := liv.smooth
  exact StrictBounds.back hg hk (safe (liv.act hg hk) clear).2

-- Compactness

section Compact

variable {θ : ℕ → TorusAngles} {h : ℕ → ℝ} {x : ℕ → P.ExteriorSpace} {y : ℕ → CapConfigurations}

/-- Fixed-stage compactness for smooth tame solutions of the closed test,
returning limits in Sobolev, modulo Dirichlet gauges. -/
theorem compact_clear (U : Ultrafilter ℕ)
    (liv : ∀ i, P.Solves tx (θ i) (h i) (x i) (y i))
    (tame : ∀ i, P.CurvatureControlled L (x i) (y i)) :
    ∃ (g : ℕ → P.ExteriorGaugeGroup) (k : ℕ → CapGaugeGroup), ∃ x₀ y₀,
      (∀ i, P.dirE (g i)) ∧ (∀ i, P.dirC (k i)) ∧
      Tendsto (fun i => P.actE (g i) (x i)) U (𝓝 x₀) ∧
      Tendsto (fun i => capAct (k i) (y i)) U (𝓝 y₀) := by
  obtain ⟨ex, ey⟩ := Patch.compact_pair (U := U)
    (z := fun i => configuration (x i)) (z' := fun i => configuration (y i))
    (L := L) (ρ := P.ρ) (tx := tx) (φ := P.φ) (θ := θ)
    P.exteriorEstimates P.sideE P.widthE P.coversExterior
    P.capEstimates P.sideC P.widthC P.coversCap Chambers.isCompact_alcove
    (.of_forall fun i =>
      ⟨(tame i).1, (tame i).2, (liv i).memAlcove, _, _, _, (liv i).edges⟩)
  obtain ⟨g, hg, x₀, hx⟩ := ex.sob (z := x)
  obtain ⟨k, hk, y₀, hy⟩ := ey.sob (z := y)
  exact ⟨g, k, x₀, y₀, fun i z => hg i _ (P.bdryE z), fun i z => hk i _ (P.bdryC z), hx, hy⟩

theorem HasUniformBounds.compact_ultra (safe : P.HasUniformBounds L ε) (U : Ultrafilter ℕ)
    (liv : ∀ i, P.Solves tx (θ i) (h i) (x i) (y i)) :
    ∃ (g : ℕ → P.ExteriorGaugeGroup) (k : ℕ → CapGaugeGroup), ∃ x₀ y₀,
      (∀ i, P.dirE (g i)) ∧ (∀ i, P.dirC (k i)) ∧
      Tendsto (fun i => P.actE (g i) (x i)) U (𝓝 x₀) ∧
      Tendsto (fun i => capAct (k i) (y i)) U (𝓝 y₀) := by
  choose g k hg hk clear using fun i => (liv i).smooth
  have liv' := fun i => (liv i).act (hg i) (hk i)
  obtain ⟨g', k', x₀, y₀, hg', hk', hx, hy⟩ :=
    compact_clear U liv' (fun i => (safe (liv' i) (clear i)).1)
  refine ⟨fun i => g' i * g i, fun i => k' i * k i, x₀, y₀,
    fun i => (hg' i).mul (hg i), fun i => (hk' i).mul (hk i), ?_, ?_⟩
  · simp only [P.mulE]
    exact hx
  · simp only [mulC]
    exact hy

theorem get_limit {A : Type} [TopologicalSpace A] {K : Set A} {z : ℕ → A}
    (hk : IsCompact K) (hz : ∀ i, z i ∈ K) (U : Ultrafilter ℕ) :
    ∃ z₀ ∈ K, Tendsto z U (𝓝 z₀) :=
  hk.ultrafilter_le_nhds' (U.map z) (show ∀ᶠ i in U, z i ∈ K from .of_forall hz)

/-- Subsequential compactness modulo Dirichlet gauges. -/
theorem HasUniformBounds.compact (safe : P.HasUniformBounds L ε)
    (liv : ∀ i, P.Solves tx (θ i) (h i) (x i) (y i)) :
    ∃ θ₀ h₀ x₀ y₀, P.Solves tx θ₀ h₀ x₀ y₀ ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧
      Tendsto (θ ∘ f) atTop (𝓝 θ₀) ∧ Tendsto (h ∘ f) atTop (𝓝 h₀) ∧
      ∃ (g : ℕ → P.ExteriorGaugeGroup) (k : ℕ → CapGaugeGroup),
        (∀ i, P.dirE (g i)) ∧ (∀ i, P.dirC (k i)) ∧
        Tendsto (fun i => P.actE (g i) (x (f i))) atTop (𝓝 x₀) ∧
        Tendsto (fun i => capAct (k i) (y (f i))) atTop (𝓝 y₀) := by
  let U := hyperfilter ℕ
  obtain ⟨θ₀, alc, hθ⟩ := get_limit (z := θ) Chambers.isCompact_alcove (fun i => (liv i).memAlcove) U
  obtain ⟨h₀, h01, hh⟩ := get_limit (z := h) isCompact_Icc (fun i => (liv i).parameterRange) U
  obtain ⟨g, k, x₀, y₀, hg, hk, hx, hy⟩ := safe.compact_ultra U liv
  have lim := P.live_limit (fun i => (liv i).act (hg i) (hk i)) alc h01 hθ hh hx hy
  obtain ⟨f, hf, a, b, c, d⟩ := subseq4 Nat.hyperfilter_le_atTop hθ hh hx hy
  exact ⟨θ₀, h₀, x₀, y₀, lim, f, hf, a, b,
    g ∘ f, k ∘ f, fun i => hg _, fun i => hk _, c, d⟩

end Compact

-- Ready games: ExteriorSolution

theorem of_exterior (P : PairedProblem) {θ x} (S : ExteriorSolution P.s P.e P.ρ θ x) :
    ∃ y, P.Solves false θ 0 x y := by
  obtain ⟨y, sol, trace, size⟩ := P.dummy
  exact ⟨y, {
    memAlcove := S.memAlcove
    parameterRange := ⟨le_rfl, zero_le_one⟩
    solvesExterior := S.sol
    solvesCap := sol
    test := ⟨S.seam, trace⟩
    clamp := S.strictBounds.1.le
    exteriorSize := S.strictBounds.2.le
    capSize := size.le.trans P.pos.le }⟩

theorem HasUniformBounds.to_exterior (safe : P.HasUniformBounds L ε) {θ h x y}
    (liv : P.Solves false θ h x y) :
    ExteriorSolution P.s P.e P.ρ θ x where
  memAlcove := liv.memAlcove
  strictBounds := ⟨(safe.gain liv).clamp, (safe.gain liv).exteriorSize⟩
  sol := liv.solvesExterior
  seam := (show Supported θ (P.exteriorTrace x) ∧ P.capTrace y = referenceTrace P.φ from liv.test).1

public theorem HasUniformBounds.exterior (safe : P.HasUniformBounds L ε) :
    ExteriorCompactness P.s P.e P.ρ where
  free S := by
    obtain ⟨_, liv⟩ := P.of_exterior S
    exact (safe.gain liv).free
  compact θ x S := by
    choose y liv using fun i => P.of_exterior (S i)
    obtain ⟨θ₀, _, x₀, _, lim, f, hf, hθ, _, g, _, hg, _, hx, _⟩ := safe.compact liv
    exact ⟨θ₀, x₀, safe.to_exterior lim, f, hf, hθ, g, hg, hx⟩

-- Ready games: TransmissionSolution

theorem of_transmission (P : PairedProblem) {h x y}
    (T : TransmissionSolution P.s P.e P.ρ P.p P.φ h x y) :
    P.Solves true P.φ h x y where
  memAlcove := P.memAlcove
  parameterRange := T.parameterRange
  solvesExterior := T.solvesExterior
  solvesCap := T.solvesCap
  test := ⟨rfl, T.seam⟩
  clamp := T.strictBounds.1.1.le
  exteriorSize := T.strictBounds.1.2.le
  capSize := T.strictBounds.2.le

theorem HasUniformBounds.to_transmission (safe : P.HasUniformBounds L ε) {θ h x y}
    (liv : P.Solves true θ h x y) :
    TransmissionSolution P.s P.e P.ρ P.p P.φ h x y := by
  have test : θ = P.φ ∧ Transmission P.φ h (P.exteriorTrace x) (P.capTrace y) := liv.test
  obtain ⟨rfl, seam⟩ := test
  have gain := safe.gain liv
  exact ⟨liv.parameterRange, ⟨⟨gain.clamp, gain.exteriorSize⟩, gain.capSize⟩, liv.solvesExterior, liv.solvesCap, seam⟩

public theorem HasUniformBounds.transmissionCompactness (safe : P.HasUniformBounds L ε) :
    TransmissionCompactness P.s P.e P.ρ ε P.p P.φ where
  free T := (safe.gain (P.of_transmission T)).free
  near T := (safe.gain (P.of_transmission T)).near rfl
  compact h x y T := by
    obtain ⟨_, h₀, x₀, y₀, lim, f, hf, _, hh, rest⟩ := safe.compact fun i => P.of_transmission (T i)
    exact ⟨h₀, x₀, y₀, safe.to_transmission lim, f, hf, hh, rest⟩

end PairedProblem

end Yamabe.Localization.Seam.PairEstimates

end OAI
