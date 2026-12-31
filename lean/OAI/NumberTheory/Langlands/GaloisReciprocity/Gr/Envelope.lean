module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Source
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins

/-!
# Envelope criterion

Bin-free hypotheses for grading *ambient* tapes consistently with slot pressures.
Cf. L7.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

open Filter _root_.MeasureTheory
open scoped Topology

variable {I : Type} {A : I → Base} [∀ i, (A i).R.Coherent]
variable {V : ∀ i, View (A i)} {N : I → Type}
  [∀ i, CompleteLattice (N i)] [∀ i, Ranked (N i)]


/-- Ambient pressure on physical tapes. -/
structure Envelope (V : ∀ i, View (A i)) where
  y (w : ℝ) (i : I) : Score ((V i).Cut w)

namespace Envelope

variable (E : Envelope V) (U : UFrame I)

/-- Respect the pressure. -/
structure Admits (w u : ℝ) (f : Arrows V w u) : Prop where
  src : 0 ≤ w
  dst : 0 ≤ u
  le : ∀ᶠ i in U.f, ∀ t,
    (((V i).T w).map ((V i).T u) (f i)).push ((E.y w i).ge t) ≤ (E.y u i).ge t

variable (Y : ∀ i, Score (N i))

/-- Pressure axioms w.r.t. a probability reference pressure `Y` (e.g. on a board). -/
structure Valid : Prop where
  prob : ∀ᶠ i in U.f, rk (⊤ : N i) = 1
  bound : ∀ᶠ i in U.f, (Y i).Bounded
  bounded {w} : 0 < w → ∀ᶠ i in U.f, (E.y w i).Bounded
  hop (p) {u w} : 0 < u → u ≤ w →
    E.Admits U w u (fun i => (V i).rad p u w)
  lower {w} : 0 < w → ∀ᶠ i in U.f, ∀ t,
    rk ((Y i).ge t) * w ≤ (V i).c * rk ((E.y w i).ge t)
  mean {w} : 0 < w → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f,
    (V i).c * (E.y w i).mean ≤ w * (Y i).mean + ε
  cost {w} : 0 < w → Tendsto (fun i =>
    ENNReal.ofReal (V i).c * ∫⁻ t, ((V i).T w).height ((E.y w i).ge t)) U.f (𝓝 0)
  box {w} (D : Box 0.54) : D.mass < w → D.band.len < 0.01 → ∀ᶠ i in U.f, ∀ t,
    rk ((Y i).ge t) * D.mass ≤ (V i).c * rk ((V i).box w D ⊓ (E.y w i).ge t)

/-- Bin the pressure. -/
@[instance_reducible] def source (b : I → Bins) : Source V where
  n i := (b i).n
  stair w i := (b i).stair (E.y w i)
  k i j := rk ((Y i).ge ((b i).edge j))

structure Selected (b : I → Bins) : Prop extends E.Valid U Y where
  covers : ∀ᶠ i in U.f, (b i).Fits (Y i)
  fit {w} : 0 ≤ w → ∀ᶠ i in U.f, (b i).Fits (E.y w i)
  mesh : Tendsto (fun i => (b i).mesh) U.f (𝓝 0)
  balanced : (E.source Y b).Balanced U

end Envelope

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
