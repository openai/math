module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.Analysis.HorizontalMatrixDisks

/-!
# Jet estimates for polarized frames on horizontal disks

A positive horizontal disk admits a nearby polarized frame with controlled
displacement and a normal jet with bounded squared speed. The same
form of estimate is stable under holomorphic reparametrization and
constant changes of frame. The Laplacian of the logarithmic frame size
is bounded by the jet speed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis MumfordTate.Spec MumfordTate.H.VHS Matrix Filter Topology
open scoped Matrix.Norms.Frobenius Laplacian

section

variable {n : Type}

/-- Hodge indices are constant minus degrees. -/
def HodgeDegreeReversed (p : n → ℤ) (d : n → ℕ) : Prop := ∃ m : ℤ, ∀ i, p i = m - d i

variable [DecidableEq n] [Fintype n]

/-- The logarithm of one plus the squared Frobenius norms of a frame and its inverse. -/
def frameLogSize (g : GL n ℂ) : ℝ :=
  Real.log (1 + ‖g.val‖ ^ 2 + ‖(g⁻¹).val‖ ^ 2)

/-- A local normal jet with squared speed at most the supplied bound. -/
def BoundedFrameJet (d : n → ℕ) (A : ℂ → Set (GL n ℂ))
    (z : ℂ) (g : GL n ℂ) (s : ℝ) : Prop :=
  ∃ M, HasDegreeShift d 1 M ∧ ‖M‖ ^ 2 ≤ s ∧ HasExponentialJet A z g M

end

/-- Uniform local estimates and compactness for polarized frames along horizontal disks. -/
class DiskFrameJetBounds : Prop where
  /-- Uniform control for positive horizontal disk, in degree-presentation.
  The constant depends only on the Hodge indices. -/
  disk {n : Type} [DecidableEq n] [Fintype n] (p : n → ℤ) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {B : Pairing n} {F : ℂ → Filtration n} {g : GL n ℂ},
      (∀ z, ‖z‖ < 1 → B.Positive (F z) ∧ Horizontal F z) →
      PolarizedFlagFrame B (F 0) p g.val →
      (∀ w, ‖w‖ < r → ∃ u : GL n ℂ,
          PolarizedFlagFrame B (F w) p (g * u).val ∧ ‖u.val - 1‖ ≤ C * ‖w‖) ∧
      ∀ d, HodgeDegreeReversed p d → BoundedFrameJet d (fun z => {h | PolarizedFlagFrame B (F z) p h.val}) 0 g C
  phase {n : Type} [DecidableEq n] [Fintype n] {p : n → ℤ} {d : n → ℕ}
      {B : Pairing n} {F : Filtration n} {g h : GL n ℂ} :
    HodgeDegreeReversed p d → PolarizedFlagFrame B F p g.val →
      (PolarizedFlagFrame B F p h.val ↔ IsGradedUnitary d (g⁻¹ * h))
  det {n : Type} [DecidableEq n] [Fintype n] {p : n → ℤ}
      {B : Pairing n} {F G : Filtration n} {g h : GL n ℂ} :
    PolarizedFlagFrame B F p g.val → PolarizedFlagFrame B G p h.val →
      ‖(g⁻¹ * h).val.det‖ = 1

  precomp {n : Type} [DecidableEq n] [Fintype n] {d : n → ℕ}
      {A : ℂ → Set (GL n ℂ)} {z : ℂ} {φ : ℂ → ℂ} {g : GL n ℂ} {s : ℝ} :
    BoundedFrameJet d A (φ z) g s → AnalyticAt ℂ φ z →
      BoundedFrameJet d (A ∘ φ) z g (s * ‖deriv φ z‖ ^ 2)
  transfer {n : Type} [DecidableEq n] [Fintype n] {d : n → ℕ}
      {A A' : ℂ → Set (GL n ℂ)} {z : ℂ} {g : GL n ℂ} {s : ℝ} (h : GL n ℂ) :
    BoundedFrameJet d A z g s → (∀ᶠ w in 𝓝 z, ∀ u ∈ A w, h * u ∈ A' w) →
      BoundedFrameJet d A' z (h * g) s
  growth {n : Type} [DecidableEq n] [Fintype n] {d : n → ℕ}
      {A : ℂ → Set (GL n ℂ)} {z : ℂ} {g : GL n ℂ} {s : ℝ} {V : ℂ → ℝ} :
    BoundedFrameJet d A z g s → (∀ᶠ w in 𝓝 z, ∀ u ∈ A w, V w = frameLogSize u) →
      ContDiffAt ℝ 2 V z ∧ Δ V z ≤ 100 * s
  log_eq {n : Type} [DecidableEq n] [Fintype n] {d : n → ℕ} {g h : GL n ℂ} :
    IsGradedUnitary d (g⁻¹ * h) → frameLogSize g = frameLogSize h

  compact_graph {n : Type} [DecidableEq n] [Fintype n] (d : n → ℕ)
      {A : ℂ → Set (GL n ℂ)} {K : Set ℂ} :
    IsCompact K →
      (∀ z ∈ K, ∃ g s, BoundedFrameJet d A z g s) →
      (∀ z ∈ K, ∀ g ∈ A z, ∀ h, h ∈ A z ↔ IsGradedUnitary d (g⁻¹ * h)) →
      IsCompact {p : ℂ × GL n ℂ | p.1 ∈ K ∧ p.2 ∈ A p.1}

namespace BoundedFrameJet

variable {n : Type} [DecidableEq n] [Fintype n] {d : n → ℕ}
  {A : ℂ → Set (GL n ℂ)} {z : ℂ} {g : GL n ℂ} {s : ℝ}

lemma mono (h : BoundedFrameJet d A z g s) {s' : ℝ} (le : s ≤ s') : BoundedFrameJet d A z g s' := by
  obtain ⟨M, h₁, h₂, h₃⟩ := h
  exact ⟨M, h₁, h₂.trans le, h₃⟩

lemma mem (h : BoundedFrameJet d A z g s) : g ∈ A z := by
  obtain ⟨_, _, _, _, rfl, hf, _⟩ := h
  simpa using hf.self_of_nhds

end BoundedFrameJet

end OAI.NumberTheory.Transcendence.IteratedPeriods
