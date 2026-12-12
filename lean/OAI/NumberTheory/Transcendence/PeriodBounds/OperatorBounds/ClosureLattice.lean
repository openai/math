module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.MetricClosure
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGeometry

/-!
# Lattice structure and isomorphism action in the metric closure

ClosureTheory: assembly premise for closure properties.
Adapted from Schanuel.Presentation Cell, CellCAT;
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Filter Topology

variable {ι : Type}

open OAI.NumberTheory.Transcendence.Schanuel.CAT (chord)
open OAI.NumberTheory.Transcendence.Schanuel

instance [Hot] (C : PriceSystem ι) (X : Reg ι) : CAT.Space (Room C X) := isCAT

variable [Hot] in
structure ClosureLaws (σ : Kind) (C : PriceSystem ι) : Prop where
  sup {X : Reg ι} {x y : Ground C X} : Settled σ x → Settled σ y → Settled σ (x ⊔ y)
  inf {X : Reg ι} {x y : Ground C X} : Settled σ x → Settled σ y → Settled σ (x ⊓ y)
  shift {X : Reg ι} {x : Ground C X} : Settled σ x → ∀ s : ℝ, Settled σ (shift x s)
  move {A B : Safe C.mood} {x : Ground C A} :
    Settled σ x → ∀ g : Twist A B, g.Active C → Settled σ (g.move C x)

class ClosureTheory : Prop extends Hot where
  closed {ι : Type} [Hot] (σ : Kind) (C : PriceSystem ι) : ClosureLaws σ C
  arch {ι : Type} [Hot] {b : ChargeScale ι} {s p} {X : Reg ι}
    {x : Ground (.arch b s p) X} :
    Settled .good x → Lat.Small (W := b.env s p) x
  arch_rep {ι : Type} {b : ChargeScale ι} {d : Bulk ι} {X : Frame ι}
    {q : Scroll b.arch d X} (h : q.Good) (s p) : (q.arch s p).Small

variable [ClosureTheory] {σ : Kind} {C : PriceSystem ι} {X : Reg ι} {A B : Safe C.mood}

namespace Settled
variable {x y : Ground C X}

lemma sup (h : Settled σ x) (k : Settled σ y) : Settled σ (x ⊔ y) :=
  (ClosureTheory.closed _ _).sup h k

lemma inf (h : Settled σ x) (k : Settled σ y) : Settled σ (x ⊓ y) :=
  (ClosureTheory.closed _ _).inf h k

lemma shift (h : Settled σ x) (s : ℝ) : Settled σ (shift x s) :=
  (ClosureTheory.closed _ _).shift h s

lemma move {x : Ground C A} (h : Settled σ x) (g : Twist A B) (hg : g.Active C) :
    Settled σ (g.move C x) :=
  (ClosureTheory.closed _ _).move h g hg

end Settled

namespace Room.Cured
variable {x y : Room C X}

lemma sup (h : x.Cured σ) (k : y.Cured σ) : (x ⊔ y).Cured σ :=
  Room.settled_iff.mp (h.settled.sup k.settled)

lemma inf (h : x.Cured σ) (k : y.Cured σ) : (x ⊓ y).Cured σ :=
  Room.settled_iff.mp (h.settled.inf k.settled)

lemma shift (h : x.Cured σ) (s : ℝ) : (shift x s).Cured σ :=
  Room.settled_iff.mp (h.settled.shift s)

end Room.Cured

namespace Zone

instance : Lattice (Zone σ C A) := by
  letI : LE (Zone σ C A) := ⟨fun x y => x.point ≤ y.point⟩
  letI : LT (Zone σ C A) := ⟨fun x y => x.point < y.point⟩
  letI : Max (Zone σ C A) :=
    ⟨fun x y => ⟨x.point ⊔ y.point, x.cured.sup y.cured⟩⟩
  letI : Min (Zone σ C A) :=
    ⟨fun x y => ⟨x.point ⊓ y.point, x.cured.inf y.cured⟩⟩
  exact point_injective.lattice point Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Book (Zone σ C A) where
  vol x := vol x.point
  vol_strictMono _ _ h := vol_strictMono h
  vol_sup_add_vol_inf x y := vol_sup_add_vol_inf x.point y.point
  shift x s := ⟨shift x.point s, x.cured.shift s⟩
  shift_zero _ := point_injective (shift_zero _)
  shift_shift _ _ _ := point_injective (shift_shift ..)
  shift_mono_left s x y h := shift_mono_left s (show x.point ≤ y.point from h)
  shift_mono_right x _ _ h := shift_mono_right x.point h
  vol_shift_sub x y s := vol_shift_sub x.point y.point s
  vol_shift x s := vol_shift x.point s

instance : Priced (Zone σ C A) where
  integrable_call x y := integrable_call x.point y.point
  dist_sq x y := Priced.dist_sq x.point y.point

instance : TopologicalLattice (Zone σ C A) := topologicalLattice

variable (x y : Zone σ C A) (s : ℝ)

lemma vol_point : vol x.point = vol x := rfl
lemma gap_point : gap x.point y.point = gap x y := rfl
lemma call_point : call x.point y.point s = call x y s := rfl
lemma tail_point : tail x.point y.point s = tail x y s := rfl

lemma liftH_vol : liftH (vol x) = vol x.val := x.point.liftH_vol
lemma liftH_gap : liftH (gap x y) = gap x.val y.val := x.point.liftH_gap y.point
lemma liftH_call : liftH (call x y s) = call x.val y.val s := x.point.liftH_call y.point s

@[simp] lemma point_sup : (x ⊔ y).point = x.point ⊔ y.point := rfl
@[simp] lemma point_inf : (x ⊓ y).point = x.point ⊓ y.point := rfl
@[simp] lemma point_shift : (shift x s).point = shift x.point s := rfl
lemma point_le : x.point ≤ y.point ↔ x ≤ y := Iff.rfl

@[simp] lemma val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_shift : (shift x s).val = shift x.val s := rfl
lemma val_le : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

instance : CAT.Space (Zone σ C A) := isCAT

@[simp] lemma point_chord (t) : (chord x y t).point = chord x.point y.point t :=
  isometry_point.map_chord ..

end Zone

lemma Room.Cured.chord {x y : Room C X} (h : x.Cured σ) (k : y.Cured σ) (t) :
    (chord x y t).Cured σ := by
  let a : Zone σ C (X.safe _) := ⟨x,h⟩
  let b : Zone σ C (X.safe _) := ⟨y,k⟩
  change (CAT.chord a.point b.point t).Cured σ
  rw [← Zone.point_chord]
  exact Zone.cured _

@[simp] lemma vol_zoneO (σ : Kind) (C : PriceSystem ι) (A : Safe C.mood) :
    vol (zoneO σ C A) = 0 :=
  vol_roomO ..

namespace Twist
variable (C : PriceSystem ι) {A B : Safe C.mood} (g : Twist A B) (h : g.Active C)

/-- Action on the valid closure. -/
def act (g : Twist A B) (h : g.Active C) (x : Zone σ C A) : Zone σ C B :=
  Zone.ofSettled _ (x.settled.move g h)

@[simp] lemma val_act (x : Zone σ C A) : (g.act C h x).val = g.move C x.val := rfl

end Twist

namespace Zone

section StrictComponent
variable (x y : Zone σ C A)

@[simp] lemma toCourt_le : x.toStrictComponent ≤ y.toStrictComponent ↔ x ≤ y := Iff.rfl

@[simp] lemma vol_toCourt : vol x.toStrictComponent = vol x := rfl
@[simp] lemma gap_toCourt : gap x.toStrictComponent y.toStrictComponent = gap x y := rfl
@[simp] lemma call_toCourt : call x.toStrictComponent y.toStrictComponent = call x y := rfl
@[simp] lemma tail_toCourt : tail x.toStrictComponent y.toStrictComponent = tail x y := rfl
@[simp] lemma dist_toCourt : dist x.toStrictComponent y.toStrictComponent = dist x y := rfl

@[simp] lemma toCourt_sup : (x ⊔ y).toStrictComponent = x.toStrictComponent ⊔ y.toStrictComponent := rfl
@[simp] lemma toCourt_inf : (x ⊓ y).toStrictComponent = x.toStrictComponent ⊓ y.toStrictComponent := rfl
@[simp] lemma toCourt_shift (s : ℝ) : (shift x s).toStrictComponent = shift x.toStrictComponent s := rfl

@[simp] lemma toCourt_chord (t) : (chord x y t).toStrictComponent = chord x.toStrictComponent y.toStrictComponent t :=
  isometry_toCourt.map_chord ..

@[simp] lemma toCourt_act (g : Twist A B) (h : g.Active C) :
    (g.act C h x).toStrictComponent = g.act C h x.toStrictComponent := rfl

end StrictComponent

section Cell

variable {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {A : Safe b.arch} (x y : Hall (.arch b s p) A)

def toCell (x : Hall (.arch b s p) A) : Cell (b.env s p) A.post :=
  ⟨x.point, ClosureTheory.arch x.settled⟩

lemma isometry_toCell : Isometry (toCell (A := A) (s := s) (p := p)) := fun _ _ => rfl

@[fun_prop] lemma continuous_toCell : Continuous (toCell (A := A) (s := s) (p := p)) :=
  isometry_toCell.continuous

@[simp] lemma point_toCell : x.toCell.point = x.point := rfl
@[simp] lemma val_toCell : x.toCell.val = x.val := rfl
@[simp] lemma toCell_hallO :
    (hallO (.arch b s p) A).toCell = cellO (b.env s p) A.post := rfl

@[simp] lemma toCell_le : x.toCell ≤ y.toCell ↔ x ≤ y := Iff.rfl

@[simp] lemma vol_toCell : vol x.toCell = vol x := rfl
@[simp] lemma gap_toCell : gap x.toCell y.toCell = gap x y := rfl
@[simp] lemma call_toCell : call x.toCell y.toCell = call x y := rfl
@[simp] lemma tail_toCell : tail x.toCell y.toCell = tail x y := rfl
@[simp] lemma dist_toCell : dist x.toCell y.toCell = dist x y := rfl

@[simp] lemma toCell_sup : (x ⊔ y).toCell = x.toCell ⊔ y.toCell := rfl
@[simp] lemma toCell_inf : (x ⊓ y).toCell = x.toCell ⊓ y.toCell := rfl
@[simp] lemma toCell_shift (s : ℝ) : (shift x s).toCell = shift x.toCell s := rfl

@[simp] lemma toCell_chord (t) : (chord x y t).toCell = chord x.toCell y.toCell t :=
  isometry_toCell.map_chord ..

lemma mem_range_toCell {z : Cell (b.env s p) A.post} :
    z ∈ Set.range (toCell (A := A)) ↔ Room.Cured (C := .arch b s p) (X := A) .good z.point := by
  constructor
  · rintro ⟨x,rfl⟩; exact x.cured
  · intro h; exact ⟨⟨z.point,h⟩, rfl⟩

lemma mem_range_toCell_iff {z : Cell (b.env s p) A.post} :
    z ∈ Set.range (toCell (A := A)) ↔ Settled (C := .arch b s p) (X := A) .good z.val :=
  mem_range_toCell.trans Room.settled_iff.symm

end Cell
end Zone
end OAI.NumberTheory.Transcendence.PeriodBounds
