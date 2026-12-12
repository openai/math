module

public import OAI.NumberTheory.Transcendence.Arcs.T.Metric
public import OAI.NumberTheory.Transcendence.Arcs.OrbitSpaceMetric
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Affine probability and normalization for orbit closures

We specify these using **marked linear branches**.

For a marked point x and a level L, a witness `B : Branch C L x`
supplies a branch through x giving the orbit closure. In particular it
asserts:

* on passing to marked cones, the orbit closure consists of a locally
  finite union of affine branches (namely, L-translates of B);
* thus the normalization (separate local branches) at the requested
  level is simply B modulo its stabilizer in L.

`Affine` specifies the measure: Lebesgue in marked linear coordinates
on B, fundamentally restricted for the stabilizer at smooth level,
radius-normalized, projected to the requested level.

The theorem for arithmetic surfaces will include **existence and
uniqueness** of B and the measure (at every level of finite index).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

open SL2 Set Filter Topology MeasureTheory
open scoped Pointwise

/-- Check that d is a compatible metric. -/
structure MetricCheck {X : Type} [TopologicalSpace X] (d : X → X → ℝ) : Prop where
  self (x) : d x x = 0
  comm (x y) : d x y = d y x
  triangle (x y z) : d x z ≤ d x y + d y z
  separates (x y) : d x y = 0 → x = y
  compatible (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s

namespace Cone
variable (C : Cone)

abbrev Space (L : Subgroup C.Γ) := OrbitSpace L C.Y
abbrev forget (L : Subgroup C.Γ) : C.Y → C.Space L := OrbitSpace.mk L

/-- Orbit-closure equality at a level. -/
def Fills (L : Subgroup C.Γ) (x : C.Y) (Z : Set C.X) : Prop :=
  C.forget L '' {y | y.val ∈ Z} = closure (MulAction.orbit G (C.forget L x))

/-- One marked affine branch over the orbit closure at level L. -/
@[ext]
structure Branch (L : Subgroup C.Γ) (x : C.Y) where
  V : Submodule ℂ (C.ι → ℂ)
  real : ∀ v ∈ V, star v ∈ V
  Z : Set C.X
  start : (x : C.X) ∈ Z
  component : Z = connectedComponentIn {y | C.p y ∈ V} x.val
  p_mem (z) : z ∈ Z → C.p z ∈ V
  sl (g : G) : ∀ z ∈ Z, g • z ∈ Z
  scale (r : Radius) : ∀ z ∈ Z, r • z ∈ Z
  locally_finite (K : Set C.X) (hK : IsCompact K) :
    {W | (∃ γ ∈ L, W = γ • Z) ∧ (K ∩ W).Nonempty}.Finite
  image : C.Fills L x Z

namespace Branch

variable {C} {L : Subgroup C.Γ} {x : C.Y} (B : C.Branch L x)

def subgroup : Subgroup C.Γ := L ⊓ MulAction.stabilizer C.Γ B.Z
def finer : Subgroup C.Γ := B.subgroup ⊓ C.fine

lemma mark_mem (γ : B.subgroup) {z} (hz : z ∈ B.Z) : γ.val • z ∈ B.Z := by
  rw [← show γ.val • B.Z = B.Z from γ.prop.2]
  exact smul_mem_smul_set hz

abbrev UnitZ := {y : C.Y // y.val ∈ B.Z}

instance : MulAction B.subgroup B.Z where
  smul γ z := ⟨γ.val • z.val, B.mark_mem γ z.prop⟩
  one_smul z := Subtype.ext (one_smul C.Γ z.val)
  mul_smul γ δ z := Subtype.ext (mul_smul γ.val δ.val z.val)

instance : MulAction B.subgroup B.UnitZ where
  smul γ y := ⟨γ.val • y.val, B.mark_mem γ y.prop⟩
  one_smul y := Subtype.ext (one_smul C.Γ y.val)
  mul_smul γ δ y := Subtype.ext (mul_smul γ.val δ.val y.val)

instance : MulAction G B.UnitZ where
  smul g y := ⟨g • y.val, B.sl g _ y.prop⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g h y := Subtype.ext (mul_smul g h y.val)

instance : SMulCommClass B.subgroup G B.UnitZ :=
  ⟨fun γ g y => Subtype.ext (smul_comm γ.val g y.val)⟩

/-- Area-one slice of the separated normalization at level L. -/
abbrev Normal := OrbitSpace B.subgroup B.UnitZ

abbrev π : B.UnitZ → B.Normal := OrbitSpace.mk _

/-- Image of x on its branch. -/
def point : B.Normal := B.π ⟨x, B.start⟩

/-- Projection to original moduli at requested level. -/
def project : B.Normal → C.Space L :=
  OrbitSpace.lift (fun y => C.forget L y.val) (fun γ y =>
    OrbitSpace.mk_smul (⟨γ.val, γ.prop.1⟩ : L) y.val)

/-- Like `Length`, with paths restricted to the branch. -/
inductive LengthIn : C.Y → C.Y → ℝ → Prop
  | leg (l : C.Leg) (h : ∀ t ∈ Icc (0:ℝ) 1, (l.path t).val ∈ B.Z) :
      LengthIn (l.path 0) (l.path 1) l.length
  | refl (y : C.Y) (h : y.val ∈ B.Z) : LengthIn y y 0
  | trans {y z w a b} : LengthIn y z a → LengthIn z w b → LengthIn y w (a+b)

def intrinsic (y z : B.UnitZ) : ℝ :=
  sInf (insert 2 {r | B.LengthIn y.val z.val r})

/-- Intrinsic AGY distance, truncated at 2. -/
def pathDist (p q : B.Normal) : ℝ :=
  sInf {r | ∃ y, B.π y = p ∧ ∃ z, B.π z = q ∧ B.intrinsic y z = r}

def period (z : B.Z) : B.V := ⟨C.p z.val, B.p_mem _ z.prop⟩

def annulus : Set B.Z := {z | (C.radius z.val : ℝ) ∈ Ioo 1 2}

def radial (z : B.Z) : B.Normal :=
  B.π ⟨C.toUnit z.val, B.scale _ _ z.prop⟩

instance : MulAction B.finer B.Z :=
  MulAction.compHom _ (Subgroup.inclusion (show B.finer ≤ B.subgroup from inf_le_left))

/-- Chart Lebesgue measure. -/
def ChartMeasure (vol : Measure B.Z) : Prop :=
  ∃ haar : Measure B.V, haar.IsAddHaarMeasure ∧
    ∀ s : Set B.Z, MeasurableSet s → InjOn B.period s → vol s = haar (B.period '' s)

/-- Affine probability on the normalization. Constructed from smooth
finer level via a Borel fundamental domain and annulus, avoiding any
quotient volume convention at orbifold points. -/
structure Affine (μ : Measure B.Normal) : Prop where
  formula : ∃ (vol : Measure B.Z) (tile : Set B.Z),
    B.ChartMeasure vol ∧
    (∀ γ : B.finer, MeasurePreserving (γ • ·) vol vol) ∧
    MeasurableSet tile ∧
    (∀ z : B.Z, ∃! γ : B.finer, γ • z ∈ tile) ∧
    vol (tile ∩ B.annulus) ≠ 0 ∧ vol (tile ∩ B.annulus) ≠ ⊤ ∧
    μ = (vol (tile ∩ B.annulus))⁻¹ •
      Measure.map B.radial (vol.restrict (tile ∩ B.annulus))

end Branch

/-- Thus also at the unnormalized level. -/
def IsAffine (L : Subgroup C.Γ) (x : C.Space L) (m : Measure (C.Space L)) : Prop :=
  ∃ (y : C.Y) (B : C.Branch L y) (μ : Measure B.Normal),
    C.forget L y = x ∧ B.Affine μ ∧ m = Measure.map B.project μ

structure Settled (L : Subgroup C.Γ) (x : C.Y) : Prop where
  exists_branch : Nonempty (C.Branch L x)
  unique_branch (B B' : C.Branch L x) : B = B'
  fills_finer (B : C.Branch L x) : C.Fills (L ⊓ C.fine) x B.Z
  metric (B : C.Branch L x) : MetricCheck B.pathDist
  affine (B : C.Branch L x) : ∃! μ, B.Affine μ
  affine_properties (B : C.Branch L x) (μ) (h : B.Affine μ) :
    IsProbabilityMeasure μ ∧ μ.support = univ
  base : ∃! m, C.IsAffine L (C.forget L x) m
  base_properties (m) (h : C.IsAffine L (C.forget L x) m) :
    IsProbabilityMeasure m ∧ m.support = closure (MulAction.orbit G (C.forget L x))

end Cone

end OAI.NumberTheory.Transcendence.Arcs.T
