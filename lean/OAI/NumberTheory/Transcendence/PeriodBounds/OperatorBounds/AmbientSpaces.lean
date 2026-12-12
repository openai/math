module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Presentations
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanCompatibility
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.OriginComponent
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.Uniformity

/-!
# Ambient and strict spaces

The ambient spaces (both places) are built in the earlier
PeriodRelations and IteratedPeriods projects. In particular they're complete in the
Wasserstein-type metric when restricting to the origin component.

The stricter spaces called for in these papers can be realized
inside them (with bounded rather than mild complexity,
restricted coefficient field, stricter notion of "small").
Since uniform bounds might not be preserved by a diagonal
completeness argument, we take metric closures. Before closure
we can leverage the algebra of presentations, after we can
still work in the bigger space.

Adapted from Schanuel.Presentation Cell, HasCellAction; PadicSchanuel.Lattices Space.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology

variable {ι : Type}

open OAI.NumberTheory.Transcendence.PadicSchanuel OAI.Analysis

/-- Assembly node: previous thermal geometry. -/
class Hot : Prop extends Sound, HasInterchange, HasCellAction, ValuedLatticeTheory, UniformVolumeTheory

@[implicit_reducible] def ChargeScale.env (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, Thermal (b.t i)) : Env ι :=
  ⟨b.toPace, b.t, p, s, b.t_le⟩

@[implicit_reducible] def ChargeScale.envₚ [HasFullValueGroup] (b : ChargeScale ι) (s : ι → Side) (p : ∀ i, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ (b.t i)) : ValuedEnvironment ι :=
  ⟨b.toPace, b.t, p, s, b.t_le⟩

namespace Scroll

variable {d : Bulk ι} {X : Frame ι} {b : ChargeScale ι}

@[implicit_reducible] def arch (p : Scroll b.arch d X) (s c) :
    Rep (b.env s c) d X :=
  ⟨p.pp, p.size.mild, p.rad.mild⟩

@[implicit_reducible] def frost [HasFullValueGroup] {k : DenseValueField} (p : Scroll (b.frost k) d X) (s c) :
    ValuedPresentation (b.envₚ s c) d X :=
  ⟨p.pp, p.size.mild, p.rad.mild⟩

end Scroll

variable [Hot]

/-- Ambient presentation lattice. -/
@[implicit_reducible]
def AmbientLattice (C : PriceSystem ι) (d : Bulk ι) (X : Frame ι) : Type 1 :=
  PriceSystem.split C (fun b s p => Lat (b.env s p) d X)
    (fun b _ s p => ValuedLattice (b.envₚ s p) d X)

variable {C : PriceSystem ι} {d : Bulk ι} {X : Frame ι}

instance : Lattice (AmbientLattice C d X) :=
  PriceSystem.split C (fun b s p => (inferInstance : Lattice (Lat (b.env s p) d X)))
    (fun b _ s p => (inferInstance : Lattice (ValuedLattice (b.envₚ s p) d X)))

-- Keep instance indexing stable even with literal constructors.
@[implicit_reducible] def PriceSystem.ultra (C : PriceSystem ι) := C.U
@[implicit_reducible] def onFrame (X : Reg ι) := X.toFrame

instance : Ledger (AmbientLattice C d X) (OAI.Analysis.RealGerm C.ultra) :=
  PriceSystem.split C (fun b s p => (inferInstance : Ledger (Lat (b.env s p) d X) _))
    (fun b _ s p => (inferInstance : Ledger (ValuedLattice (b.envₚ s p) d X) _))

@[implicit_reducible]
def Scroll.lat (C : PriceSystem ι) : Scroll C.mood d X → AmbientLattice C d X :=
  PriceSystem.split C (fun _ s p q => (q.arch s p).lat) (fun _ _ s p q => (q.frost s p).lat)

def AmbientLattice.Strict (x : AmbientLattice C d X) : Prop := ∃ p : Scroll C.mood d X, p.lat C = x

def AmbientLattice.Good (x : AmbientLattice C d X) : Prop := ∃ p : Scroll C.mood d X, p.Good ∧ p.lat C = x

section
omit [Hot]

lemma Scroll.strict (C : PriceSystem ι) (p : Scroll C.mood d X) : (p.lat C).Strict := ⟨_, rfl⟩

lemma Scroll.Good.lat (C : PriceSystem ι) {p : Scroll C.mood d X} (h : p.Good) : (p.lat C).Good :=
  ⟨_, h, rfl⟩

lemma AmbientLattice.Good.strict {x : AmbientLattice C d X} (h : x.Good) : x.Strict := by
  obtain ⟨p, _, rfl⟩ := h
  exact p.strict C

end

abbrev Ground (C : PriceSystem ι) (X : Reg ι) := AmbientLattice C X.bulk (onFrame X)

@[implicit_reducible]
def zeroPt (C : PriceSystem ι) (X : Reg ι) : Ground C X :=
  (Scroll.origin C.mood X).lat C

omit [Hot] in
lemma good_zeroPt (C : PriceSystem ι) (X : Reg ι) : (zeroPt C X).Good :=
  (Scroll.good_origin ..).lat C

instance (C : PriceSystem ι) (X : Reg ι) : IsOrigin (zeroPt C X) :=
  PriceSystem.split C
    (fun b s p => (inferInstance : IsOrigin (origin (b.env s p) X)))
    (fun b _ s p => (inferInstance : IsOrigin (originₚ (b.envₚ s p) X)))

/-- The ambient origin component with its metric. -/
abbrev Room (C : PriceSystem ι) (X : Reg ι) := Component (zeroPt C X)

instance (C : PriceSystem ι) (X : Reg ι) : CompleteSpace (Room C X) :=
  PriceSystem.split C
    (fun b s p => (inferInstance : CompleteSpace (Space (b.env s p) X)))
    (fun b _ s p => (inferInstance : CompleteSpace (ValuedOriginComponent (b.envₚ s p) X)))

instance (C : PriceSystem ι) (X : Reg ι) : TopologicalLattice (Room C X) := topologicalLattice

def roomO (C : PriceSystem ι) (X : Reg ι) : Room C X := .origin _

@[simp] lemma val_roomO (C : PriceSystem ι) (X : Reg ι) : (roomO C X).val = zeroPt C X := rfl

@[simp] lemma vol_roomO (C : PriceSystem ι) (X : Reg ι) : vol (roomO C X) = 0 :=
  Component.vol_origin

inductive Kind
  | strict
  | good

abbrev AmbientLattice.Valid (σ : Kind) : AmbientLattice C d X → Prop :=
  match σ with
  | .strict => AmbientLattice.Strict
  | .good => AmbientLattice.Good

omit [Hot] in
lemma AmbientLattice.Good.valid {x : AmbientLattice C d X} (h : x.Good) (σ : Kind) : Valid σ x := by
  cases σ
  · exact h.strict
  · exact h

/-- Completion of the strict (or small) presentations
inside the origin component. -/
structure Zone (σ : Kind) (C : PriceSystem ι) (X : Safe C.mood) where
  point : Room C X
  mem : point ∈ closure {p | AmbientLattice.Valid σ p.val}

abbrev StrictComponent := Zone (ι := ι) .strict
abbrev Hall := Zone (ι := ι) .good

namespace Zone
variable {σ : Kind} {X : Safe C.mood}

/-- Underlying lattice element. -/
abbrev val (x : Zone σ C X) : Ground C X := x.point.val

lemma same (x : Zone σ C X) : Same (zeroPt C X) x.val := x.point.same

lemma point_injective : Function.Injective (point (σ := σ) (X := X)) := by
  rintro ⟨⟩ ⟨⟩ rfl
  rfl

lemma val_injective : Function.Injective (val (σ := σ) (X := X)) :=
  Component.val_injective.comp point_injective

@[ext] lemma ext {x y : Zone σ C X} (h : x.val = y.val) : x = y := val_injective h

instance : MetricSpace (Zone σ C X) := MetricSpace.induced point point_injective inferInstance

lemma isometry_point : Isometry (point (σ := σ) (X := X)) := fun _ _ => rfl

@[fun_prop] lemma continuous_point : Continuous (point (σ := σ) (X := X)) :=
  isometry_point.continuous

lemma dist_point (x y : Zone σ C X) : dist x.point y.point = dist x y := rfl

lemma range_point : Set.range (point (σ := σ) (X := X)) = closure {p | AmbientLattice.Valid σ p.val} := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩; exact x.mem
  · exact fun h => ⟨⟨p,h⟩, rfl⟩

lemma isClosed_range_point : IsClosed (Set.range (point (σ := σ) (X := X))) :=
  range_point ▸ isClosed_closure

lemma dense : Dense {x : Zone σ C X | AmbientLattice.Valid σ x.val} := by
  intro x
  rw [isometry_point.isEmbedding.isInducing.closure_eq_preimage_closure_image]
  apply closure_mono _ x.mem
  exact fun p h => ⟨⟨p,subset_closure h⟩, h, rfl⟩

instance : CompleteSpace (Zone σ C X) :=
  isometry_point.isUniformInducing.completeSpace isClosed_range_point.isComplete

@[simp] lemma val_mk (x : Room C X) h : (mk (σ := σ) (X := X) x h).val = x.val := rfl

end Zone

def zoneO (σ : Kind) (C : PriceSystem ι) (X : Safe C.mood) : Zone σ C X :=
  ⟨roomO C X, subset_closure ((good_zeroPt C X).valid σ)⟩

abbrev courtO := zoneO (ι := ι) .strict
abbrev hallO := zoneO (ι := ι) .good

@[simp] lemma point_zoneO (σ : Kind) (C : PriceSystem ι) (X : Safe C.mood) :
    (zoneO σ C X).point = roomO C X := rfl

@[simp] lemma val_zoneO (σ : Kind) (C : PriceSystem ι) (X : Safe C.mood) :
    (zoneO σ C X).val = zeroPt C X := rfl

instance (σ : Kind) (C : PriceSystem ι) (X : Safe C.mood) : Inhabited (Zone σ C X) := ⟨zoneO ..⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
