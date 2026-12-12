module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeOperations

/-!
# The metric closures
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology

variable {ι : Type}

variable [Hot] {C : PriceSystem ι} {X : Reg ι} {σ : Kind}

def Room.Cured (σ : Kind) (x : Room C X) : Prop :=
  x ∈ closure {p | AmbientLattice.Valid σ p.val}

lemma isClosed_cured : IsClosed {x : Room C X | x.Cured σ} := isClosed_closure

lemma Room.cured {x : Room C X} (h : AmbientLattice.Valid σ x.val) : x.Cured σ :=
  subset_closure h

lemma Room.Cured.strict {x : Room C X} (h : x.Cured σ) : x.Cured .strict := by
  cases σ
  · exact h
  · exact closure_mono (fun _ hy => AmbientLattice.Good.strict hy) h

/-- Lies in the completion of the valid presentations in the origin component. -/
def Settled (σ : Kind) (x : Ground C X) : Prop :=
  ∃ h : Same (zeroPt C X) x, Room.Cured (X := X) σ ⟨x,h⟩

namespace Settled
variable {x : Ground C X}

lemma of_valid (h : AmbientLattice.Valid σ x) (s : Same (zeroPt C X) x) :
    Settled σ x := ⟨s, Room.cured h⟩

lemma same (h : Settled σ x) : Same (zeroPt C X) x := h.choose

lemma strict (h : Settled σ x) : Settled .strict x := ⟨_, h.choose_spec.strict⟩

end Settled

lemma Room.settled_iff {x : Room C X} : Settled σ x.val ↔ x.Cured σ :=
  ⟨fun h => h.choose_spec, fun h => ⟨x.same,h⟩⟩

lemma Room.Cured.settled {x : Room C X} (h : x.Cured σ) : Settled σ x.val := .intro x.same h

namespace Zone
variable {A : Safe C.mood}

lemma cured (x : Zone σ C A) : x.point.Cured σ := x.mem

lemma settled (x : Zone σ C A) : Settled σ x.val := x.cured.settled

def ofSettled (A : Safe C.mood) {x : Ground C A} (h : Settled σ x) : Zone σ C A :=
  ⟨_, h.choose_spec⟩

@[simp] lemma val_ofSettled {x : Ground C A} (h : Settled σ x) : (ofSettled A h).val = x := rfl

def toStrictComponent (x : Zone σ C A) : StrictComponent C A := ⟨x.point,x.cured.strict⟩

@[simp] lemma point_toCourt (x : Zone σ C A) : x.toStrictComponent.point = x.point := rfl
@[simp] lemma val_toCourt (x : Zone σ C A) : x.toStrictComponent.val = x.val := rfl

lemma isometry_toCourt : Isometry (toStrictComponent (σ := σ) (A := A)) := fun _ _ => rfl
@[fun_prop] lemma continuous_toCourt : Continuous (toStrictComponent (σ := σ) (A := A)) :=
  isometry_toCourt.continuous

@[simp] lemma toCourt_zoneO (σ : Kind) (C : PriceSystem ι) (A : Safe C.mood) :
    (zoneO σ C A).toStrictComponent = courtO C A := rfl

@[elab_as_elim]
lemma induction {P : Zone σ C A → Prop} (x : Zone σ C A)
    (closed : IsClosed {x | P x})
    (valid : ∀ x, AmbientLattice.Valid σ x.val → P x) : P x :=
  dense.induction valid closed x

@[elab_as_elim]
lemma induction₂ {B : Safe C.mood} {P : Zone σ C A → Zone σ C B → Prop}
    (x : Zone σ C A) (y : Zone σ C B)
    (closed : IsClosed {p : Zone σ C A × Zone σ C B | P p.1 p.2})
    (valid : ∀ x y, AmbientLattice.Valid σ x.val → AmbientLattice.Valid σ y.val → P x y) :
    P x y :=
  (dense.prod dense).induction (P := fun p => P p.1 p.2)
    (fun _ h => valid _ _ h.1 h.2) closed (x,y)

end Zone

end OAI.NumberTheory.Transcendence.PeriodBounds
