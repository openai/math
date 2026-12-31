module

public import OAI.NumberTheory.Langlands.DisplacementEnvelope
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch

/-!
# Displacement theorem statements, for a set of sweeps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


/-- A slot or grade jet, its displacement footprint, thickness,
torsion degree multiplier. Abstract here to separate the proofs of
displacement from actual slot ingredients. -/
structure Sweep where
  jet : AddMap L.H L.H
  foot : Set L.Z
  thick : L.Z → ℝ
  factor : ℝ

namespace Sweep

variable {L} (s : L.Sweep)

/-- Sweep is thin and supported in U. -/
def Thin (U : Set L.Z) (δ : ℝ) : Prop :=
  s.foot ⊆ U ∧ ∀ z, s.thick z ≤ δ

theorem Thin.mono {U V : Set L.Z} {δ ε} {s : L.Sweep}
    (h : s.Thin U δ) (h₁ : U ⊆ V) (h₂ : δ ≤ ε) : s.Thin V ε :=
  ⟨h.1.trans h₁, fun z => (h.2 z).trans h₂⟩

/-- Strictness part (also wandering). -/
def Strict : Prop :=
  ∀ {A C : L.H.Bundle} {f}, A.Rat C f →
    ∀ x : L.Pt, (∀ z ∈ s.foot, A.StrictAt C (z • x).toPoint f) →
      (s.jet.bundle A).StrictAt (s.jet.bundle C) x.toPoint (s.jet.g.map f)


/-- Local form of the estimate. Note that the input bounds are needed only
on the moving footprint; thus also implied by bounds on the fixed orbit. -/
def Estimate (h : L.CompactPt → ℝ) (z : L.Z) (δ ε : ℝ) (x : L.CompactPt) : Prop :=
  ∀ u : L.H.Isogeny,
    ((∀ g ∈ s.foot, (g • x).test.Lower u (h (g • x) - δ)) →
      x.test.Lower (s.jet.isogeny u) (z.scale * h (z • x) - ε)) ∧
    ((∀ g ∈ s.foot, (g • x).test.Upper u (h (g • x) + δ)) →
      x.test.Upper (s.jet.isogeny u) (z.scale * h (z • x) + ε))

end Sweep

/-- Paper 2 fc:disp:uniform. -/
structure Displaces (D : Set L.Sweep) : Prop where
  strict (s) : s ∈ D → s.Strict
  uniform {K : Set L.CompactPt} (hk : IsCompact K)
    (inv : ∀ z : L.Z, Set.MapsTo (z • ·) K K)
    {h : L.CompactPt → ℝ} (hc : ContinuousOn h K) (hn : ∀ x ∈ K, 0 ≤ h x)
    (z : L.Z) {ε : ℝ} (he : 0 < ε) :
      ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ D, s.Thin U δ →
        ∀ x ∈ K, s.Estimate h z δ ε x


open Classical in
/-- Perturb on chosen support, put zero outside. -/
def guardDepth (K : Set L.CompactPt) (h : L.CompactPt → ℝ)
    (δ : ℝ) (x : L.CompactPt) : ℝ :=
  if x ∈ K then h x + δ else 0

/-- Clean approximation. -/
def Around (u : L.H.Isogeny) (K : Set L.CompactPt) (h : L.CompactPt → ℝ)
    (δ : ℝ) : Prop :=
  L.Envelope u (L.guardDepth K h (-δ)) (L.guardDepth K h δ)

/-- Displacement transports clean brackets. Applies also to isogenies with
spectators if `δ > 0`, since the initial Around hypothesis is preserved. -/
def Guards (D : Set L.Sweep) : Prop :=
  ∀ {K : Set L.CompactPt}, IsCompact K →
    (∀ z : L.Z, Set.MapsTo (z • ·) K K) →
    ∀ {h : L.CompactPt → ℝ}, ContinuousOn h K → (∀ x ∈ K, 0 ≤ h x) →
    ∀ {ε : ℝ}, 0 < ε →
      ∃ U ∈ 𝓝 (1 : L.Z), ∃ δ > 0, ∀ s ∈ D, s.Thin U δ →
        ∀ u, L.Around u K h δ → L.Around (s.jet.isogeny u) K h ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
