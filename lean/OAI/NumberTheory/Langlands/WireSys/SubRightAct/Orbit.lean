module

public import OAI.NumberTheory.Langlands.Pt
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Wsp
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-!
# Orbit structure API

Predicates for conclusions about the spectrum.

* `D.Equicont`: action, and translations are probe-equicontinuous
* `D.Separated`: also, nongeneric points are incomparable, with open orbit maps;
  limit of degree ratios; and lifting principle
* `D.Structured`: also, clarity
* `SpecQuotient D E q m`: restriction to E quotient by kernel of q.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections Arith FundamentalCurve Filter Topology

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    (D : R.wires.SubRightAct G)

/-- Probe-equicontinuity at identity and action on points. -/
structure Equicont : Prop where
  acts : D.ActsPoint
  small (X) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 (1 : G), ∀ a, IsProbe a 1 →
      |a ((D.translate false z).c X) - a X| < ε

/-- Orbital separation and lifting. -/
structure Separated : Prop extends D.Equicont where
  maximal (x : D.Pt) (y : D.Spec) : x.toPoint ≤ y → x.toPoint = y
  orbit (x : D.Pt) : IsOpenMap (fun z : G => z • x)
  ratio (x : D.Pt) : x.toPoint.coord ∈ Point.ratioSet (D.sub.horiz false).R.deg
  lift {S : Arith} (m : Map (D.sub.horiz false).R S) :
    Function.Surjective (Point.restrict m)

/-- Also clarity. -/
structure Structured : Prop extends D.Separated, D.WspLaws where
  clear (x : D.Pt) : (D.sub.stage false).Clear x.toPoint

variable {H : Type} [Group H] [TopologicalSpace H] (E : R.wires.SubRightAct H)

/-- A quotient of spectra. Typical for a level transition to coarser `E`. -/
structure SpecQuotient (q : G →* H)
    (m : Map (E.sub.horiz false).R (D.sub.horiz false).R) : Prop where
  onto : Function.Surjective (Point.restrict m)
  equivariant (x : D.Spec) (z : G) : (D.actPoint z x).restrict m = E.actPoint (q z) (x.restrict m)
  fiber {x y : D.Spec} : x.restrict m = y.restrict m → ∃ z, q z = 1 ∧ D.actPoint z x = y

namespace SpecQuotient

variable {D E} {q : G →* H} {m : Map (E.sub.horiz false).R (D.sub.horiz false).R}
    (h : SpecQuotient D E q m)

include h in
theorem quotient [CompactSpace D.Spec] :
    IsQuotientMap (Point.restrict m) :=
  (Point.continuous_restrict _).isClosedMap.isQuotientMap (Point.continuous_restrict _) h.onto

include h in
theorem isGeneric_iff (x : D.Spec) : (x.restrict m).IsGeneric ↔ x.IsGeneric := by
  refine ⟨fun hx => ?_, fun hx => hx.restrict _⟩
  let y : D.Spec := Point.generic _
  have hy : y.IsGeneric := fun _ => rfl
  obtain ⟨z,-,rfl⟩ := h.fiber (x := y) (y := x) (Point.ext fun X =>
    (hy.restrict m X).trans (hx X).symm)
  exact (D.actPoint_isGeneric_iff _ _).mpr hy

def restrict (x : D.Pt) : E.Pt := ⟨x.toPoint.restrict m,(h.isGeneric_iff _).not.mpr x.ng⟩

@[fun_prop] theorem continuous_restrict : Continuous h.restrict :=
  Pt.embedding.isInducing.continuous_iff.mpr
    ((Point.continuous_restrict _).comp Pt.continuous_toPoint)

theorem smul (z : G) (x : D.Pt) : h.restrict (z • x) = q z • h.restrict x :=
  Pt.injective (h.equivariant ..)

theorem surjective_restrict : Function.Surjective h.restrict := by
  intro y
  obtain ⟨x,hx⟩ := h.onto y.toPoint
  refine ⟨⟨x, ?_⟩, Pt.injective hx⟩
  rw [← h.isGeneric_iff, hx]
  exact y.ng

theorem fiber_restrict {x y : D.Pt} (e : h.restrict x = h.restrict y) :
    ∃ z, q z = 1 ∧ z • x = y := by
  obtain ⟨z,hz,g⟩ := h.fiber (x := x.toPoint) (y := y.toPoint) (congrArg Pt.toPoint e)
  exact ⟨z,hz,Pt.injective g⟩

theorem stabilizer (hq : Function.Surjective q) (x : D.Pt) {w : H}
    (hw : w • h.restrict x = h.restrict x) :
    ∃ z, q z = w ∧ z • x = x := by
  obtain ⟨t,rfl⟩ := hq w
  obtain ⟨s,hs,g⟩ := h.fiber_restrict ((h.smul t x).trans hw)
  exact ⟨s*t, by rw [map_mul,hs,one_mul], (mul_smul ..).trans g⟩

end SpecQuotient

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
