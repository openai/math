module

public import Mathlib.Algebra.Module.Prod
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic

/-!
# Sublinearity in flat velocities

Allows parametrizations with zero-speed directions.
`VelocitySublinearity` is the specification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval NNReal

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [MetricSpace X]

structure MetricFlow (V X : Type*) [AddCommGroup V] [Module ℝ V] [MetricSpace X] where
  pt : V → X
  q : V → ℝ
  sqDist (u v : V) : dist (pt u) (pt v) ^ 2 = q (u-v)
  scale (c : ℝ) (u : V) : q (c • u) = c^2 * q u
  bary (u v : V) (c : ℝ) :
    q ((1-c) • u + c • v) = (1-c)*q u + c*q v - c*(1-c)*q (u-v)

namespace MetricFlow

variable (g : MetricFlow V X)

lemma nonneg (v : V) : 0 ≤ g.q v :=
  (sub_zero v ▸ (g.sqDist v 0).symm : g.q v = _) ▸ sq_nonneg _

def line (v : V) : Line X where
  path t := g.pt (t • v)
  speed := √(g.q v)
  dist_eq t s := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp
    rw [sqDist, ← sub_smul, scale, mul_pow, Real.dist_eq, sq_abs, Real.sq_sqrt (g.nonneg v)]

def bus (x : X) (v : V) : ℝ := (g.line v).pos.bus x

def now (x : X) (t : ℝ≥0) (v : V) : ℝ :=
  (dist x (g.pt ((t:ℝ) • v)) ^ 2 - ((t:ℝ)) ^ 2 * g.q v) / (2 * t)

def axis (l : Line X) : MetricFlow ℝ X where
  pt := l
  q v := v ^ 2 * l.speed ^ 2
  sqDist u v := by rw [l.dist_eq, mul_pow, Real.dist_eq, sq_abs]
  scale u v := by rw [smul_eq_mul]; ring
  bary u v c := by rw [smul_eq_mul, smul_eq_mul]; ring

def map {Y : Type*} [MetricSpace Y] {f : X → Y} (hf : Isometry f) : MetricFlow V Y where
  pt v := f (g.pt v)
  q := g.q
  sqDist u v := by rw [hf.dist_eq, sqDist]
  scale := g.scale
  bary := g.bary

def pack {R : Type*} [GateSystem R] {S : R → Type*} [∀ a, MetricSpace (S a)] [Wires S] [Nice S]
    {a b : R} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (g : MetricFlow V (S a)) (h : MetricFlow W (S b)) : MetricFlow (V × W) (S (a ◇ b)) where
  pt v := g.pt v.1 ⊠ h.pt v.2
  q v := g.q v.1 + h.q v.2
  sqDist u v := by rw [sq_pack, sqDist, sqDist]; rfl
  scale c u := by simp only [Prod.smul_fst, Prod.smul_snd, scale]; ring
  bary u v c := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, bary]
    ring

def Convex (f : V → ℝ) : Prop :=
  ∀ (u v : V) (c : I),
    f ((1-(c:ℝ)) • u + (c:ℝ) • v) ≤ (1-(c:ℝ))*f u + c*f v

structure Profile (x : X) : Prop where
  tendsto (v : V) : Tendsto (fun t => g.now x t v) atTop (𝓝 (g.bus x v))
  now (t : ℝ≥0) : Convex (g.now x t)
  convex : Convex (g.bus x)
  homog (v : V) (c : ℝ≥0) : g.bus x ((c:ℝ) • v) = c * g.bus x v
  subadd (u v : V) : g.bus x (u+v) ≤ g.bus x u + g.bus x v
  parallel (u v : V) (hx : x ∈ (g.line v).parallel) :
    g.bus x (u+v) = g.bus x u + g.bus x v

end MetricFlow

universe u v

def VelocitySublinearity : Prop :=
  ∀ {V : Type u} {X : Type v} [AddCommGroup V] [Module ℝ V] [MetricSpace X] [Space X]
    (g : MetricFlow V X) (x : X), g.Profile x

end OAI.NumberTheory.Transcendence.PeriodBounds
