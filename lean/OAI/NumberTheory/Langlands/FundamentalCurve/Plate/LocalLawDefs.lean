module

public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Simultaneous measurements (fc:localu:plate): formulation

Two claims: the relative-displacement geometry, and simultaneous
measurements for all flats. We specify a score system via its joint
law on the product measurable space. We will get uniqueness in law,
so the rules hold for any scores as well as those constructed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

variable {X : Type u} [Lattice X] [Ranked X]

variable (X) in
/-- Shift action (see `fc:localu:bt`). Completeness of intervals
(`RankCC`) added separately. -/
structure Shifts where
  move : X → ℝ → X
  zero (x) : move x 0 = x
  add (x r s) : move (move x r) s = move x (r + s)
  mono {x y r s} : x ≤ y → r ≤ s → move x r ≤ move y s
  rk_move (x r) : rk (move x r) = rk x + r
  reach (x y) : ∃ a b, move x a ≤ y ∧ y ≤ move x b

variable (S : Shifts X)

/-- Displacement law specified by calls.
Manuscript Δ(x,y) is `gap y x`. -/
structure Displaces (x y : X) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  bounded : ∃ C, ∀ᵐ t ∂ν, |t| ≤ C
  calls (s) : gap (S.move y (-s)) x = ∫ t, max (t - s) 0 ∂ν

/-- Conclusions of `fc:localu:disp`. -/
structure Geometry where
  law : X → X → Measure ℝ
  displaces (x y) (ν) : Displaces S x y ν ↔ ν = law x y
  mean (x y) : ∫ t, t ∂(law x y) = rk y - rk x
  abs_mean (x y) : ∫ t, |t| ∂(law x y) = rdist x y
  [metric : MetricSpace X]
  dist_sq (x y) : dist x y ^ 2 = ∫ t, t ^ 2 ∂(law x y)
  cat : CAT0 X
  lub (x y) (t : ℝ) : 0 ≤ t → t ≤ 1 →
    IsLUB (Set.range fun s => S.move x (t * s) ⊓ S.move y (t * s - s)) (interp x y t)
  glb (x y) (t : ℝ) : 0 ≤ t → t ≤ 1 →
    IsGLB (Set.range fun s => S.move x (t * s) ⊔ S.move y (t * s - s)) (interp x y t)
  monotone (x y u v : X) (t : ℝ) : x ≤ u → y ≤ v → interp x y t ≤ interp u v t
  affine (x y : X) (t : ℝ) : 0 ≤ t → t ≤ 1 →
    rk (interp x y t) = (1 - t) * rk x + t * rk y
  shift (x y) (a b t : ℝ) : 0 ≤ t → t ≤ 1 →
    interp (S.move x a) (S.move y b) t = S.move (interp x y t) ((1 - t) * a + t * b)
  convex (x y u v : X) (t : ℝ) : 0 ≤ t → t ≤ 1 →
    gap (interp x y t) (interp u v t) ≤ (1 - t) * gap x u + t * gap y v

/-- Lattice expression. -/
inductive Word (E : Type v)
  | flat (v : E)
  | shift (p : Word E) (r : ℝ)
  | sup (p q : Word E)
  | inf (p q : Word E)

variable {E : Type v} (F : E → X)

def Word.eval : Word E → X
  | .flat v => F v
  | .shift p r => S.move (p.eval) r
  | .sup p q => p.eval ⊔ q.eval
  | .inf p q => p.eval ⊓ q.eval

def Word.read : Word E → (E → ℝ) → ℝ
  | .flat v => fun z => z v
  | .shift p r => fun z => p.read z + r
  | .sup p q => fun z => max (p.read z) (q.read z)
  | .inf p q => fun z => min (p.read z) (q.read z)

def Geometry.distance {S : Shifts X} (G : Geometry S) (x y : X) : ℝ :=
  letI := G.metric
  dist x y

variable {S} (G : Geometry S)

def Variable (μ : Measure (E → ℝ)) (f : (E → ℝ) → ℝ) : Prop :=
  Measurable f ∧ ∃ C, ∀ᵐ z ∂μ, |f z| ≤ C

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

structure LinearRead (μ : Measure (E → ℝ)) : Prop where
  prob : IsProbabilityMeasure μ
  add (x y : E) : ∀ᵐ z ∂μ, z (x + y) = z x + z y
  smul (a : ℝ) (x : E) : ∀ᵐ z ∂μ, z (a • x) = a * z x

variable (μ : Measure (E → ℝ))

/-- A score system, via its joint law. Each variable lies in L² by
boundedness of the displacement law. Linearity in L² is stated
directly as AE equalities. -/
structure Scores : Prop extends LinearRead μ where
  marginal (v : E) : μ.map (fun z => z v) = G.law (F 0) (F v)

/-- Realize expressions and all bounded Borel functions of countably
many scores. -/
structure Measurements where
  reads : X → ((E → ℝ) → ℝ) → Prop
  word (p : Word E) : reads (p.eval S F) p.read
  full (f) : Variable μ f ↔ ∃ x, reads x f
  valuation {x f} : reads x f →
    rk x - rk (F 0) = ∫ z, f z ∂μ
  law {x y f g} : reads x f → reads y g →
    G.law x y = μ.map (fun z => g z - f z)
  approx {x f} : reads x f → ∃ p : ℕ → Word E,
    Tendsto (fun n => G.distance ((p n).eval S F) x) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z, ((p n).read z - f z) ^ 2 ∂μ) atTop (𝓝 0)

/-- Conclusion of `fc:localu:plate` on F. -/
def MeasurableFlat : Prop :=
  (∃! μ, Scores F G μ) ∧ ∀ μ, Scores F G μ → Nonempty (Measurements F G μ)

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
