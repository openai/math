module

public import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic
public import OAI.NumberTheory.Langlands.WireSys.Action

/-!
# API for the height representation (on horizontal stages)

Assumptions: in an arithmetic R with neutral tensor, scalars s, take
a coherent ambient (R itself). Work with a continuous horizontal action
scaling degrees; if using the completed horizontal category assume the
ambient complete for forms too. `HeightSetup` collects these conditions.

Results:
* The horizontal height (as closed subspace of ambient height) with
  its Hilbert representation, realizes heights of the horizontal
  category, and the action on families is translation with a scaling.
* Coherence under enlarging horizontal system (or passing from
  noncompleted to completed). Importantly the compatibility of actions
  can even be used elementwise, not just for equivariant inclusions.

The API itself is `FundamentalCurve.HeightAPI`. As with other height results the
spine for eventual closure includes division, division laws and
pencil extension.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections ED WireSys

variable {R : Arith} [R.NeutralTensor] {s : Scalar R}
variable {G H : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {D : R.wires.SubRightAct (TimeGroup G)}
  {E : R.wires.SubRightAct (TimeGroup H)} {c c' : Bool}

namespace WireSys.SubRightAct

/-- Assumptions for the height representation. -/
structure HeightSetup (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R) (close : Bool) :
    Prop where
  group : IsTopologicalGroup G
  scalar : s.Valid
  coherent : R.Coherent
  scales : D.ScalesDegree
  continuous : D.IsContinuous
  form : close = true → R.FormComplete

variable [Division]

/-- Law of the height representation. -/
structure HeightLaw (D : R.wires.SubRightAct (TimeGroup G)) (s : Scalar R)
    (close : Bool) : Prop where
  similarity (z : TimeGroup G) :
    (D.sub.scalar s close).Similarity (D.sub.scalar s close)
      (D.translate close z).bundleT (TimeGroup.scale z)
  action : D.HeightAction s close (D.heightAct s close)

/-- Compatibility of actions, elementwise. -/
def HeightMatch (D : R.wires.SubRightAct (TimeGroup G))
    (E : R.wires.SubRightAct (TimeGroup H)) (s : Scalar R) (c c' : Bool) : Prop :=
  ∀ (z : TimeGroup G) (y : TimeGroup H),
    TimeGroup.scale z = TimeGroup.scale y →
    (∀ ⦃X : R.N⦄ ⦃p : R.wires.pred X⦄, D.sub.mem p → D.eval z p = E.eval y p) →
    ∀ (v : D.sub.height s c) (w : E.sub.height s c'), v.val = w.val →
    ((D.heightRep s c).ρ z⁻¹ v).val = ((E.heightRep s c').ρ y⁻¹ w).val

end WireSys.SubRightAct

variable [Division]

/-- Compatibility of height and marked families. -/
structure WireSys.Sub.HeightInclusion (U V : R.wires.Sub) (s : Scalar R)
    (c c' : Bool) : Prop where
  le : U.height s c ≤ V.height s c'
  families {d : Type} [Fintype d] {A : Diagram d (U.horiz c).R.B} :
    (U.scalar s c).Horizontal A →
    ∃ B : Diagram d (V.horiz c').R.B, (V.scalar s c').Horizontal B ∧
      gram A = gram B ∧ ∀ x, (U.hvec s c A x).val = (V.hvec s c' B x).val

/-- Height representation API. -/
class FundamentalCurve.HeightAPI : Prop where
  law {R : Arith} [R.NeutralTensor] {s : Scalar R} {c : Bool}
      {G : Type} [Group G] [TopologicalSpace G]
      {D : R.wires.SubRightAct (TimeGroup G)} :
    D.HeightSetup s c → D.HeightLaw s c
  inclusion {R : Arith} [R.NeutralTensor] {s : Scalar R} {c c' : Bool}
      {U V : R.wires.Sub} :
    R.Coherent → s.Valid → (c' = true → R.FormComplete) →
    U ≤ V → c ≤ c' → U.HeightInclusion V s c c'
  match_of_le {R : Arith} [R.NeutralTensor] {s : Scalar R} {c c' : Bool}
      {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
      {D : R.wires.SubRightAct (TimeGroup G)} {E : R.wires.SubRightAct (TimeGroup H)} :
    D.HeightSetup s c → E.HeightSetup s c' →
    D.sub ≤ E.sub → c ≤ c' → D.HeightMatch E s c c'

namespace WireSys.SubRightAct.HeightSetup

open FundamentalCurve

variable [HeightAPI]

theorem similarity (h : D.HeightSetup s c) (z : TimeGroup G) :
    (D.sub.scalar s c).Similarity (D.sub.scalar s c) (D.translate c z).bundleT
      (TimeGroup.scale z) :=
  (HeightAPI.law h).similarity z

variable {d : Type} [Fintype d] {A : Diagram d (D.sub.horiz c).R.B}

theorem horizontal (h : D.HeightSetup s c) (ha : (D.sub.scalar s c).Horizontal A)
    (z : TimeGroup G) :
    (D.sub.scalar s c).Horizontal (A.post (D.translate c z).bundleAF) :=
  (h.similarity z).horiz ha

/-- Formula on marked families (`ρ` is a left action). -/
theorem action (h : D.HeightSetup s c) (ha : (D.sub.scalar s c).Horizontal A)
    (x : d → ℂ) (z : TimeGroup G) :
    D.sub.hvec s c (A.post (D.translate c z).bundleAF) x =
      (Real.sqrt (TimeGroup.scale z) : ℂ) • (D.heightRep s c).ρ z⁻¹ (D.sub.hvec s c A x) :=
  (HeightAPI.law h).action ha x z

/-- Realized formula. -/
theorem action_realize (h : D.HeightSetup s c) (ha : (D.sub.scalar s c).Horizontal A)
    (x : d → ℂ) (z : TimeGroup G) :
    s.vec ((A.post (D.translate c z).bundleAF).post (D.sub.horiz c).realize.bundleAF) x =
      (Real.sqrt (TimeGroup.scale z) : ℂ) •
        ((D.heightRep s c).ρ z⁻¹ (D.sub.hvec s c A x)).val := by
  rw [← D.sub.coe_hvec s c (h.horizontal ha z), h.action ha]
  rfl

theorem inclusion {U : R.wires.Sub} (h : D.HeightSetup s c') (hu : U ≤ D.sub)
    (hc : c ≤ c') :
    U.HeightInclusion D.sub s c c' :=
  HeightAPI.inclusion h.coherent h.scalar h.form hu hc

theorem match_of_le (h : D.HeightSetup s c) (h' : E.HeightSetup s c') (hu : D.sub ≤ E.sub)
    (hc : c ≤ c') :
    D.HeightMatch E s c c' :=
  HeightAPI.match_of_le h h' hu hc

end WireSys.SubRightAct.HeightSetup
end OAI.NumberTheory.Langlands
