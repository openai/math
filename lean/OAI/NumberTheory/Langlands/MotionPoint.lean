module

public import OAI.NumberTheory.Langlands.FieldMotionGroups
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.Place.Period

/-!
# Compact-place points

Orbit package produced by Paper 2. In this package one only remembers
the points lying above places, **not** any wandering points of the spectrum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

/-- Orbit-label axioms for a space `X` of compact-place points. -/
structure PlaceOrbitLabel {X : Type} [TopologicalSpace X] [MulAction (TimeGroup K) X]
    (abv : X → AbsoluteValue (AlgClosure ℚ) ℝ)
    {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (place : X → Place F) : Prop where
  compatible (x : X) (a : F) (b : AlgClosure ℚ) :
    ι.bar b = algebraMap F (AlgClosure F) a → (place x).abv a = abv x b
  surjective : Function.Surjective place
  compact (v) : IsCompact {x | place x = v}
  isOpen (v) : IsOpen {x | place x = v}
  orbit (x y) :
    place x = place y ↔ ∃ z, ZF.subtype K ι z • x = y
  time (x : X) (t : ℝ) :
    t ∈ (place x).times ↔ ∃ z, ZF.subtype K ι z • x = x ∧ z.1.toAdd = t

/-- Compact-place orbit data. -/
class Stabilizers where
  Pt : Type
  [topology : TopologicalSpace Pt]
  [t2 : T2Space Pt]
  [action : MulAction (TimeGroup K) Pt]
  [continuous : ContinuousSMul (TimeGroup K) Pt]
  abv : Pt → AbsoluteValue (AlgClosure ℚ) ℝ
  place {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : Pt → Place F
  equivariant (z : TimeGroup K) (x : Pt) (a : AlgClosure ℚ) :
    abv (z • x) (TimeGroup.gal K z a) = abv x a
  label {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    PlaceOrbitLabel K abv ι (place ι)

variable [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Compact-place points. -/
@[instance_reducible] def PlacePt := Stabilizers.Pt K

namespace PlacePt

instance : TopologicalSpace (PlacePt K) := Stabilizers.topology
instance : T2Space (PlacePt K) := Stabilizers.t2
instance : MulAction (TimeGroup K) (PlacePt K) := Stabilizers.action
instance : ContinuousSMul (TimeGroup K) (PlacePt K) := Stabilizers.continuous

variable {K}

/-- Absolute value determined by this point. -/
def abv (x : PlacePt K) : AbsoluteValue (AlgClosure ℚ) ℝ := Stabilizers.abv x

/-- Restriction to a field. -/
def place (x : PlacePt K) (ι : ClosureHom ℚ F) : Place F := Stabilizers.place ι x

/-- Underlying rational place. -/
def rational (x : PlacePt K) := x.place (.id ℚ)

variable (K) in
lemma label : PlaceOrbitLabel K abv ι (fun x : PlacePt K => x.place ι) :=
  Stabilizers.label ι

end PlacePt

/-- Place fiber. -/
def placeFiber (v : Place F) : Set (PlacePt K) := {x | x.place ι = v}

@[simp] lemma mem_placeFiber (v) (x : PlacePt K) :
    x ∈ placeFiber K ι v ↔ x.place ι = v := Iff.rfl

namespace PlacePt

lemma place_surjective : Function.Surjective (fun x : PlacePt K => x.place ι) :=
  (PlacePt.label K ι).surjective

end PlacePt

theorem isCompact_placeFiber (v) : IsCompact (placeFiber K ι v) :=
  (PlacePt.label K ι).compact v

theorem isOpen_placeFiber (v) : IsOpen (placeFiber K ι v) :=
  (PlacePt.label K ι).isOpen v

theorem nonempty_placeFiber (v) : (placeFiber K ι v).Nonempty :=
  PlacePt.place_surjective K ι v

namespace PlacePt

variable {K}

theorem abv_smul (x : PlacePt K) (z : TimeGroup K) (a : AlgClosure ℚ) :
    (z • x).abv (TimeGroup.gal K z a) = x.abv a :=
  Stabilizers.equivariant ..

theorem place_abv (x : PlacePt K) (a : F) (b : AlgClosure ℚ)
    (h : ι.bar b = algebraMap F (AlgClosure F) a) :
    (x.place ι).abv a = x.abv b :=
  (PlacePt.label K ι).compatible x a b h

theorem place_eq_place (x y : PlacePt K) :
    x.place ι = y.place ι ↔ ∃ z, ZF.subtype K ι z • x = y :=
  (PlacePt.label K ι).orbit x y

lemma place_smul (x : PlacePt K) (z : ZF K ι) :
    (ZF.subtype K ι z • x).place ι = x.place ι :=
  ((place_eq_place ι x _).mpr ⟨z, rfl⟩).symm

/-- Stabilizer of a point. -/
def D (x : PlacePt K) : ClosedSubgroup (TimeGroup K) :=
  ⟨MulAction.stabilizer _ x, isClosed_eq (continuous_id.smul continuous_const) continuous_const⟩

/-- Stabilizer of a point, in a field motion group. -/
def DF (x : PlacePt K) (ι : ClosureHom ℚ F) : ClosedSubgroup (ZF K ι) :=
  ⟨x.D.toSubgroup.comap (ZF.subtype K ι).toMonoidHom,
    x.D.isClosed'.preimage (ZF.subtype K ι).continuous⟩

theorem mem_D (x : PlacePt K) (z : TimeGroup K) :
    z ∈ x.D ↔ z • x = x := Iff.rfl

theorem mem_DF (x : PlacePt K) (z : ZF K ι) :
    z ∈ x.DF ι ↔ ZF.subtype K ι z ∈ x.D := Iff.rfl

theorem place_times (x : PlacePt K) (t : ℝ) :
    t ∈ (x.place ι).times ↔ ∃ z ∈ x.DF ι, z.1.toAdd = t :=
  (PlacePt.label K ι).time x t

end PlacePt

end OAI.NumberTheory.Langlands
