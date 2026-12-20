module
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Canonical metrics: definitions and local theorems interface

The evaluation frame is the normalized homogeneous coordinate vector.
A linear form of the coordinates evaluated in that frame is measured
by multiplying its absolute value by `X.weight w x`.

The result `MetricKit` records the existence of canonical metrics at
all worlds, and adelic control versus the naive metrics (in particular
exact agreement at almost all primes). We bundle with these theorems
some local bounds on group operations, ensuring that a single concrete
`X.slack` suffices for several uses.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

namespace AV

/-- Local metric properties and bounds with constant `C ≥ 1`. -/
structure MetricLaws (X : AV) (w : World) (C : ℝ) (wt : X → ℝ) : Prop where
  one_le : 1 ≤ C
  pos : ∀ x, 0 < wt x
  zero : wt 0 = 1
  upper : ∀ x, wt x * X.size w x ≤ C
  lower : ∀ x, C⁻¹ ≤ wt x * X.size w x
  normer : ∀ (n : ℤ) x,
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x)
  para : ∀ x y, w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x + y) * wt (x - y)
  const : ∀ [Mist.Ultra w.v], ∀ x y, X.chord w x y < C⁻¹ →
    wt x * X.size w x = wt y * X.size w y

  dup : ∀ i d, w.v ((X.dup i).coeff d) ≤ C
  addPoly : ∀ i j d, w.v ((X.addPoly i j).coeff d) ≤ C
  add : ∀ x y x' y', X.chord w (x + y) (x' + y') ≤ C * max (X.chord w x x') (X.chord w y y')
  nsmul : ∀ [Mist.Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ x, X.chord w x 0 < 1 → X.chord w (n • x) 0 = X.chord w x 0
  surj : ∀ [Mist.Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ x, X.chord w x 0 < 1 → ∃ y, X.chord w y 0 < 1 ∧ n • y = x

variable (X : AV)

/-- Choose an adelic slack for local estimates, common to the metric
and the chordal bounds. -/
def slack : Slack :=
  Classical.epsilon (fun c : Slack => ∀ w, ∃ wt, X.MetricLaws w (c w) wt)

/-- Metric weight in the normalized frame. Used for standard algebraic AVs only. -/
def weight (w : World) : X → ℝ :=
  Classical.epsilon (X.MetricLaws w (X.slack w))

/-- Height associated to the canonical metrics. Used for algebraic points
of standard algebraic AVs only. -/
def height (x : X) : ℝ :=
  -asum (fun w => Real.log (X.weight w x))

end AV

/-- Existence of adelic metrics with adelic bounds. -/
class MetricKit : Prop where
  exists_laws (X : AV) [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, ∃ wt, X.MetricLaws w (c w) wt


namespace AV

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

lemma metricLaws (w : World) : X.MetricLaws w (X.slack w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)

@[mist_rule rhs] lemma weight_pos (w : World) (x : X) : 0 < X.weight w x :=
  (X.metricLaws w).pos x

@[simp, mist_rule] lemma weight_zero (w : World) : X.weight w 0 = 1 :=
  (X.metricLaws w).zero

lemma weight_upper (w : World) (x : X) :
    X.weight w x * X.size w x ≤ X.slack w :=
  (X.metricLaws w).upper x

lemma weight_lower (w : World) (x : X) :
    (X.slack w)⁻¹ ≤ X.weight w x * X.size w x :=
  (X.metricLaws w).lower x

lemma weight_const (w : World) [Mist.Ultra w.v] {x y : X}
    (h : X.chord w x y < (X.slack w)⁻¹) :
    X.weight w x * X.size w x = X.weight w y * X.size w y :=
  (X.metricLaws w).const x y h

lemma weight_normer (w : World) (n : ℤ) (x : X) :
    w.v (X.normer n x) * X.weight w x ^ (n.natAbs ^ 2) = X.weight w (n • x) :=
  (X.metricLaws w).normer n x

lemma weight_para (w : World) (x y : X) :
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) :=
  (X.metricLaws w).para x y


lemma weight_normer_nat (w : World) (n : ℕ) (x : X) :
    w.v (X.normer n x) * X.weight w x ^ (n ^ 2) = X.weight w (n • x) := by
  simpa using X.weight_normer w n x

lemma weight_le (w : World) (x : X) : X.weight w x ≤ X.slack w := by
  mist only [X.weight_upper w x]

lemma weight_coord_le (w : World) (x : X) (i : X.ι) :
    X.weight w x * w.v (X.coord x i) ≤ X.slack w := by
  mist only [X.weight_upper w x]

lemma weight_eq {w : World} (hs : X.slack w = 1) (x : X) :
    X.weight w x = (X.size w x)⁻¹ := by
  mist only [hs, X.weight_lower w x, X.weight_upper w x]

lemma dup_coeff_le (w : World) (i d) : w.v ((X.dup i).coeff d) ≤ X.slack w :=
  (X.metricLaws w).dup i d

lemma addPoly_coeff_le (w : World) (i j d) : w.v ((X.addPoly i j).coeff d) ≤ X.slack w :=
  (X.metricLaws w).addPoly i j d

lemma chord_add_le (w : World) (x y x' y' : X) :
    X.chord w (x + y) (x' + y') ≤ X.slack w * max (X.chord w x x') (X.chord w y y') :=
  (X.metricLaws w).add x y x' y'

end AV

end SAV
