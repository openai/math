module

public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import OAI.NumberTheory.Transcendence.Arcs.T.Cone
public import OAI.NumberTheory.Transcendence.Arcs.Radius
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# AGY metric for expanded arcs

We use area-one geometry for the discrepancy. `agy` is precisely the
AGY path metric on the marked unit-area locus (truncated at 2, which
doesn't affect bounded Lipschitz discrepancy). We also use a metric
on the cone that restricts to `agy`, just the product metric of the
base and radial coordinate.

All formulas involve only piecewise-C¹ paths and real infima.
A predicate asserts that the formula indeed defines a compatible
metric, invariant under change of markings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

namespace Cone
open Set
variable (C : Cone)

/-- C¹ path with parameter in [0,1], in marked unit-area locus. -/
structure Leg where
  path : ℝ → C.Y
  continuous : ContinuousOn path (Icc 0 1)
  contDiff : ContDiffOn ℝ 1 (fun t => C.p (path t)) (Icc 0 1)

namespace Leg
variable {C : Cone} (l : C.Leg)

def velocity (t : ℝ) : C.ι → ℂ :=
  derivWithin (fun t => C.p (l.path t)) (Icc 0 1) t

def speed (t : ℝ) : ℝ := C.N (l.path t) (l.velocity t)

def length : ℝ := ∫ t in (0:ℝ)..1, l.speed t

end Leg

/-- Lengths realized by piecewise-C¹ paths in marked unit locus. -/
inductive Length : C.Y → C.Y → ℝ → Prop
  | leg (l : C.Leg) : Length (l.path 0) (l.path 1) l.length
  | refl (x) : Length x x 0
  | trans {x y z a b} : Length x y a → Length y z b → Length x z (a+b)

/-- Truncated AGY path distance on the marked unit-area locus. -/
def agy (x y : C.Y) : ℝ :=
  sInf (insert 2 {r | C.Length x y r})

def distance (x y : C.X) : ℝ :=
  max (C.agy (C.toUnit x) (C.toUnit y))
    |Real.log (C.radius x) - Real.log (C.radius y)|

/-- Success of the metric definition. -/
class Metrical : Prop where
  self (x) : C.distance x x = 0
  comm (x y) : C.distance x y = C.distance y x
  triangle (x y z) : C.distance x z ≤ C.distance x y + C.distance y z
  compatible (s : Set C.X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, C.distance x y < ε → y ∈ s
  separates (x y) : C.distance x y = 0 → x = y
  mark (γ : C.Γ) (x y) : C.distance (γ • x) (γ • y) = C.distance x y
  unit (x y : C.Y) : C.distance x y = C.agy x y

instance : WeaklyLocallyCompactSpace C.X where
  exists_compact_mem_nhds x := by
    obtain ⟨e, ex, -⟩ := C.p_local x
    obtain ⟨K, kc, kx, ks⟩ := exists_compact_subset e.open_target (e.map_source ex)
    refine ⟨_, kc.image_of_continuousOn (e.symm.continuousOn.mono ks), ?_⟩
    refine Filter.mem_of_superset (Filter.inter_mem (e.open_source.mem_nhds ex)
      ((e.continuousAt ex) (mem_interior_iff_mem_nhds.mp kx))) ?_
    rintro y ⟨hy, hyk⟩
    exact ⟨e y, hyk, e.left_inv hy⟩

instance : LocallyCompactSpace C.Y :=
  (isClosed_eq C.area_continuous continuous_const).locallyCompactSpace

instance : ProperlyDiscontinuousSMul C.Γ C.Y where
  finite_disjoint_inter_image {K L} hK hL := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := C.Γ)
      (hK.image continuous_subtype_val) (hL.image continuous_subtype_val)).subset ?_
    rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, γ • x, hy, rfl⟩

variable [C.Metrical]

instance : MetricSpace C.X := .ofDistTopology C.distance
  Metrical.self Metrical.comm Metrical.triangle Metrical.compatible Metrical.separates

instance : IsIsometricSMul C.Γ C.X :=
  ⟨fun γ => .of_dist_eq (Metrical.mark γ)⟩

instance : IsIsometricSMul C.Γ C.Y :=
  ⟨fun γ => .of_dist_eq (fun x y => Metrical.mark γ x y)⟩

lemma dist_Y (x y : C.Y) : dist x y = C.agy x y :=
  Metrical.unit x y

end Cone

end OAI.NumberTheory.Transcendence.Arcs.T
