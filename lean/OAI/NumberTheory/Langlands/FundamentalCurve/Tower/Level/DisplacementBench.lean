module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Scales
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe

/-!
# Ingredients for displacement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


namespace Sweep

variable {L} (s : L.Sweep)

/-- Point-zero estimate gives strictness, spectator gives tensor comparisons. -/
structure Sound : Prop where
  point (X : L.H.C) [IsTorsion X] (x : L.Pt) :
    (∀ z ∈ s.foot, (z • x) X = 0) → x (s.jet.c X) = 0
  spectator (x : L.CompactPt) (t) : Spectator (fun X => x.trace (s.jet.c X) t)
  factor : 0 ≤ s.factor
  total (X) [IsTorsion X] : L.H.deg (s.jet.c X) = s.factor * L.H.deg X

/-- Subdivision. -/
structure Split (a b : L.Sweep) : Prop where
  factor : s.factor = a.factor + b.factor
  short (X : L.H.C) : ∃ (f : Mor (a.jet.c X) (s.jet.c X)) (g : Mor (s.jet.c X) (b.jet.c X)),
    ShortExactA f g

end Sweep

/-- Induction by finite subdivision. -/
def Refines (D : Set L.Sweep) : Prop :=
  ∀ (p : L.Sweep → Prop),
    (∀ s ∈ D, ∀ a ∈ D, ∀ b ∈ D, s.Split a b → p a → p b → p s) →
    (∀ z : L.Z, ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ D, s.Thin U δ → p s) →
    ∀ s ∈ D, p s

/-- Deep on V with no loss off V. -/
structure Packed (V : Finset (Option Nat.Primes)) (u : L.H.Isogeny) (t : ℝ) : Prop where
  onV : L.On V u.loss
  lower (x : L.CompactPt) : x.label ∈ V → x.test.Lower u t


structure AtDepth (v : Option Nat.Primes) (u : L.H.Isogeny) (a b : ℝ) : Prop where
  lower (x : L.CompactPt) : x.label = v → x.test.Lower u a
  upper (x : L.CompactPt) : x.label = v → x.test.Upper u b

/-- Benchmark arrows with control of their jets.
We use strict positive targets `a < b`. -/
structure Bench (D : Set L.Sweep) : Prop where
  sound s : s ∈ D → s.Sound
  refines : L.Refines D
  near (v : Option Nat.Primes) (z : L.Z) {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ D, s.Thin U δ →
      ∃ u : L.H.Isogeny, 0 < u.rank ∧ L.AtDepth v u a b ∧
        L.AtDepth v (s.jet.isogeny u) (z.scale * a) (z.scale * b)
  deep (v : Option Nat.Primes) (z : L.Z) (t : ℝ) :
    ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ D, s.Thin U δ →
      ∃ u : L.H.Isogeny, 0 < u.rank ∧ L.Packed {v, none} u t ∧
        L.Packed {v, none} (s.jet.isogeny u) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
