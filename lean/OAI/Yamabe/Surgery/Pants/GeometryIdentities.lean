module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import OAI.Yamabe.Surgery.Pants.GeometryData
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.TorusCharts

namespace OAI

/-!
# Metric and area identities on a pair of pants

Everywhere there are (orientation-preserving) Fermi charts, i.e. local
diffeomorphisms expressed in standard orthogonal coordinates based on
geodesics. We use coordinates normalized such that:
* `dp ∧ dt` is the area form.
* `p` is an explicit function of signed distance to the geodesic, namely
  `Klein.C` times sinh(distance).
* `t` is arclength along the geodesic divided by the fixed length `Klein.C`.

In particular the collar maps are Fermi charts. This gives an elementary
interface to the hyperbolic metric, without needing any general curvature
computations. Its normalization exactly matches the one for the collars
after pinching, with `Klein.C` there replaced by some other constant.

The reference metric has core volume 2π. The area form is a fixed symplectic
form we retain throughout the metric modifications.
-/

public section
noncomputable section

open Yamabe.Manifolds Filter Topology MeasureTheory
open scoped Yamabe.NormedInstances

namespace Yamabe.Surgery.Pants

/-- Pointwise conditions for a Fermi chart. -/
structure FermiChart (f : ℝ × ℝ → Pants) (x : ℝ × ℝ) : Prop where
  la : LocalDiffeomorphismAt ⊤ f x
  metric_eq (u v) : metric (f x) (diff f x u) (diff f x v) =
    u.1 * v.1 / (x.1 ^ 2 + Klein.C ^ 2) + u.2 * v.2 * (x.1 ^ 2 + Klein.C ^ 2)
  area_eq (u v) : area (f x) ![diff f x u, diff f x v] = u.1 * v.2 - u.2 * v.1

local notation "A" => AddCircle (1 : ℝ)

class Geometry : Prop where
  panelMetric : PanelMetric metric
  panelArea : PanelArea area
  metric_good : Riemannian.SmoothMetric ⊤ metric
  area_smooth : ((1 : VectorBundle Pants ℝ).forms 2).SmoothSection ⊤ area
  exists_fermiChart (y : Pants) : ∃ f x, f x = y ∧ ∀ᶠ z in 𝓝 x, FermiChart f z
  cuffL_fermiChart (i : Fin 3) {x : ℝ × ℝ} (hx : |x.1| < Klein.width) :
    FermiChart (cuffL i) x
  seamChart_fermiChart (i : Fin 3) {x : ℝ × ℝ} (hx : x ∈ seamDomain) :
    FermiChart (seamChart i) x
  metric_cuff (i : Fin 3) {x : ℝ × A} (hx : |x.1| < Klein.width) (u v) :
    metric (cuff i x) (diff (cuff i) x u) (diff (cuff i) x v) =
    u.1 * v.1 / (x.1 ^ 2 + Klein.C ^ 2) + u.2 * v.2 * (x.1 ^ 2 + Klein.C ^ 2)
  area_cuff (i : Fin 3) {x : ℝ × A} (hx : |x.1| < Klein.width) (u v) :
    area (cuff i x) ![diff (cuff i) x u, diff (cuff i) x v] = u.1 * v.2 - u.2 * v.1
  metric_symm (σ b x u v) :
    metric (symm σ b x) (diff (symm σ b) x u) (diff (symm σ b) x v) = metric x u v
  area_symm (σ b x u v) :
    area (symm σ b x) ![diff (symm σ b) x u, diff (symm σ b) x v] =
      (if b then -1 else 1 : ℝ) * Klein.sg σ * area x ![u, v]
  den_area (x f) : metric.density 2 x f =
    |area x (fun i => f (Pi.single i 1))|
  volume_core : metric.volumeMeasure core = ENNReal.ofReal (2 * Real.pi)
  volume_frontier_core : metric.volumeMeasure (frontier core) = 0
  volume_cuff (i : Fin 3) {s : Set (ℝ × A)} (hs : MeasurableSet s)
      (hw : ∀ x ∈ s, |x.1| < Klein.width) :
    metric.volumeMeasure (cuff i '' s) = volume s
  volume_cuffL (i : Fin 3) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
      (hw : ∀ x ∈ s, |x.1| < Klein.width) (hi : Set.InjOn (cuffL i) s) :
    metric.volumeMeasure (cuffL i '' s) = volume s

export Geometry (panelMetric panelArea metric_good area_smooth exists_fermiChart
  cuffL_fermiChart seamChart_fermiChart metric_cuff area_cuff metric_symm area_symm den_area
  volume_core volume_frontier_core volume_cuff volume_cuffL)

end Yamabe.Surgery.Pants

end

end

end OAI
