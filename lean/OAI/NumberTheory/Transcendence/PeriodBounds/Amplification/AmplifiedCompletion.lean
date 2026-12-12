module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.AuxiliaryStabilization
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Catalog
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Refocusing

/-!
# Whole: whole amplified completion

We construct using AuxiliaryCompletion so the W theory can be transported.
By Catalog, this also computes amplification using just Hall, given
sufficient supply. Notation:

* `Whole C L I A` = `(table C L).Stack I A`, where the catalog `L`
  gives slot types in the mask and `I` gives the supply of slots per type.
* From AuxiliaryCompletion to Whole: `(table C L).put t` and `.base I`.
* From Hall to Whole: `Whole.place C L t` and `.solo C L I`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Supply
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice Circuit CAT

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]

/-- A catalog for amplifying the furnace. Two levels permitted:
the AuxiliaryCompletion system can be using mask `S`, but our slots may generate
a smaller mask which already gives full admission in this system.
E.g., slots of uniformly bounded polynomial growth, vs
along-ultrafilter polynomial. -/
structure Nook (C : PriceSystem ι) (S : Mask (Safe C.mood)) where
  Radius : Mask (Safe C.mood)
  cat : Catalog Radius
  le : Radius ≤ S
  onto (A : Safe C.mood) : Function.Surjective (AuxiliaryCompletion.widen le (C := C) (A := A))

namespace Nook

variable {C : PriceSystem ι} {S : Mask (Safe C.mood)} (L : Nook C S)

abbrev D := L.cat.D
abbrev reg : L.D → Safe C.mood := L.cat.reg

variable (C) in
/-- Default nook: same radius. -/
abbrev here (cat : Catalog S) : Nook C S :=
  ⟨S, cat, le_rfl, fun _ x => ⟨x,rfl⟩⟩

variable (C S) in
abbrev full : Nook C S := here C (.full S)

end Nook
abbrev table (C : PriceSystem ι) {S : Mask (Safe C.mood)} (L : Nook C S) :
    Stock (AuxiliaryCompletion C S) L.D :=
  ⟨L.reg, fun _ => AuxiliaryCompletion.o C S _⟩

abbrev Whole (C : PriceSystem ι) {S : Mask (Safe C.mood)} (L : Nook C S)
    (I : L.D → Type 1) (A : Safe C.mood) :=
  (table C L).Stack I A

namespace Whole

variable {C : PriceSystem ι} {S : Mask (Safe C.mood)} (L : Nook C S)
  {I J K : L.D → Type 1} {A B : Safe C.mood}

-- The mode can be definitionally exposed on the archimedean branch.
instance : Stock.Free (R := no_index (Safe C.mood)) (D := no_index L.D)
    (no_index (table C L)) := ⟨fun _ => AuxiliaryCompletion.vol_o⟩

lemma bills_put : Bills (AuxiliaryCompletion.put S (C := C) (A := A)) :=
  Bills.mkZero (AuxiliaryCompletion.vol_put S) (AuxiliaryCompletion.put_sup S) (AuxiliaryCompletion.put_inf S) (AuxiliaryCompletion.put_shift S)

variable (C)

/-- Placement after amplification. -/
def place (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)) : Whole C L I A :=
  (table C L).put t (AuxiliaryCompletion.put S x)

/-- Placement without amplification. -/
def solo (I : L.D → Type 1) (x : Hall C A) : Whole C L I A :=
  (table C L).base I (AuxiliaryCompletion.put S x)

lemma iso_place (t : Tray L.reg I) : Isometry (place C L t (A := A)) :=
  ((table C L).put_iso t).comp (AuxiliaryCompletion.isometry_put S)

lemma bills_place (t : Tray L.reg I) : Bills (place C L t (A := A)) :=
  ((table C L).bills_put t).after bills_put

lemma iso_solo : Isometry (solo C L I (A := A)) :=
  (Stock.base_iso (table C L)).comp (AuxiliaryCompletion.isometry_put S)

lemma bills_solo : Bills (solo C L I (A := A)) :=
  (table C L).bills_base.after bills_put

lemma fill (m : Layout L.reg I A) :
    m.patch (table C L).pad = AuxiliaryCompletion.o C S A := by
  induction m with
  | nil => exact AuxiliaryCompletion.vac_eq
  | one => rfl
  | pair _ _ a b => rw [Layout.patch, AuxiliaryCompletion.o_pair, a, b]

lemma pack_o (t : Tray L.reg I) (x : AuxiliaryCompletion C S A) :
    (table C L).put t (x ⊠ AuxiliaryCompletion.o C S t.reg) = (table C L).base I x := by
  rw [(table C L).base_eq t, fill]

lemma place_pack_o (t : Tray L.reg I) (x : Hall C A) :
    place C L t (x ⊠ hallO C t.reg) = solo C L I x := by
  rw [place, solo, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO, pack_o]

lemma move_place (f : Rename I J) (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)) :
    (table C L).move f (place C L t x) = place C L (t.map f) x :=
  (table C L).move_put ..

lemma gate_place (g : A ⇝ B) (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)) :
    (table C L).gate g (place C L t x) = place C L t (run (g ⨷ idG) x) := by
  rw [place, place, Stock.gate_put, AuxiliaryCompletion.put_run]

lemma tensor_place {f : Rename I K} {g : Rename J K} (h : Separate f g)
    (s : Tray L.reg I) (t : Tray L.reg J) (x : Hall C (A ◇ s.reg)) (y : Hall C (B ◇ t.reg)) :
    (table C L).tensor h (place C L s x) (place C L t y) =
      place C L ((table C L).together h s t) (run weaveG (x ⊠ y)) := by
  rw [place, place, place, Stock.tensor_put, AuxiliaryCompletion.put_run, AuxiliaryCompletion.put_pack]

variable (I A) in
def o : Whole C L I A := solo C L I (hallO C A)

lemma place_o (t : Tray L.reg I) :
    place C L t (hallO C (A ◇ t.reg)) = o C L I A := by
  rw [Hall.hallO_pair, place_pack_o, o]

lemma vol_o : vol (o C L I A) = 0 :=
  ((bills_solo C L).price_zero _).trans (vol_zoneO ..)

abbrev shelf : Stock (Hall C) L.D := L.cat.raw (lobby C)

lemma raw_fill (m : Layout L.reg I A) :
    m.patch (shelf C L).pad = hallO C A := by
  induction m with
  | nil => rfl
  | one => rfl
  | pair _ _ a b => rw [Layout.patch, Hall.hallO_pair, a, b]

lemma splits : (table C L).Splits I A := by
  intro t x
  dsimp only
  rw [fill]
  exact (gallery C).slot_split S (lobby C)
    (L.le (generated_le L.cat.ok t.box.generates)) x

variable [∀ d, Infinite (I d)]

lemma access : (table C L).Access (AuxiliaryCompletion.put S) I := by
  intro t B x ε he
  obtain ⟨z,rfl⟩ := L.onto B x
  obtain ⟨u,h,y,e⟩ := L.cat.access (gallery C) (lobby C) rfl I t z ε he
  refine ⟨u,h,y,?_⟩
  dsimp only
  rw [fill, ← AuxiliaryCompletion.widen_o L.le, ← AuxiliaryCompletion.widen_put L.le,
    ← AuxiliaryCompletion.widen_pack, AuxiliaryCompletion.dist_widen]
  rw [L.cat.patch_eq (gallery C) (lobby C) rfl] at e
  exact e

variable (I A) in
/-- For a sufficiently stocked supply, actual metric completion of the Hall union. -/
def port : ((shelf C L).flight I A).Port (Whole C L I A) :=
  (table C L).narrow _ (AuxiliaryCompletion.put S) (fun _ => AuxiliaryCompletion.isometry_put S)
    (AuxiliaryCompletion.put_pack S) (AuxiliaryCompletion.put_run S) (AuxiliaryCompletion.put_vac S) (fun _ => rfl)
    (access C L) A

lemma land (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)) :
    port C L I A t x = place C L t x := rfl

lemma place_pad {s t : Tray L.reg I} (h : s ≤ t) (x : Hall C (A ◇ s.reg)) :
    place C L t (Tray.pad (shelf C L).pad h x) = place C L s x :=
  (port C L I A).compat h x

@[elab_as_elim] lemma induction {p : Whole C L I A → Prop}
    (cl : IsClosed {x | p x}) (h : ∀ t x, p (place C L t x)) (x) : p x :=
  (port C L I A).induction cl h x

@[elab_as_elim] lemma induction₂ {p : Whole C L I A → Whole C L I B → Prop}
    (cl : IsClosed {z : _ × _ | p z.1 z.2})
    (h : ∀ t x y, p (place C L t x) (place C L t y)) (x y) : p x y :=
  ((port C L I A).prod (port C L I B)).induction (p := fun z => p z.1 z.2)
    cl (fun t _ => h t _ _) (x,y)

@[elab_as_elim] lemma induction_pi {J : Type*} [Finite J] {a : J → Safe C.mood}
    {p : (∀ j, Whole C L I (a j)) → Prop}
    (cl : IsClosed {z | p z})
    (h : ∀ t : Tray L.reg I, ∀ x : ∀ j, Hall C (a j ◇ t.reg),
      p (fun j => place C L t (x j))) (z) : p z := by
  refine closure_minimal ?_ cl ((dense_pi Set.univ (fun j _ => (port C L I (a j)).dense)) z)
  intro y hy
  choose s x e using fun j => hy j trivial
  obtain ⟨t,le⟩ := Finite.exists_le s
  have eq : (fun j => place C L t (Tray.pad (shelf C L).pad (le j) (x j))) = y :=
    funext fun j => (place_pad C L _ _).trans (e j)
  exact eq ▸ h t _

end Whole
end OAI.NumberTheory.Transcendence.PeriodBounds

/-!
# Amplification: formulas and coherence

Collecting some results in a convenient form for verification, as
*self-contained pins* identifying our operations. Although we use
these statements across the constructions in C and D, they can be
read at a simpler level (wires on some coherent world).

* `Fixture`: completion by placing states on finite trays.
* `Fixtures`: operations on the completion.
* `Whole.Seating`: in addition, completion using raw placements.

In a nutshell: all finite subsets occur. Every reordering of a
layout acts identically under placement; extends to every possible
way to add fresh factors. The placements are isometries and the
space is precisely their completed union.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Circuit

namespace Supply

variable {R D : Type 1} [GateSystem R] {A : R}
  {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]

/-- Tray properties. -/
structure Fit (r : D → R) (I : D → Type 1) : Prop where
  le (s t : Tray r I) : s ≤ t ↔ s.slots ⊆ t.slots
  all (f : Multiset (Sigma I)) (h : f.Nodup) : ∃ t : Tray r I, t.slots = f
  join (s t : Tray r I) : ∃ u, s ≤ u ∧ t ≤ u
  turn {B C} (s : Layout r I B) (t : Layout r I C) :
    (∃ g, Layout.Turn s t g) ↔ s.bag = t.bag
  more (s t : Tray r I) (h : s ≤ t) :
    ∃ B, ∃ m : Layout r I B, ∃ g, Layout.Turn (s.box.pair m) t.box g

/-- Completion by placement, here on active register `A`. -/
structure Fixture (S : Stock X D) {I : D → Type 1} {Y : Type*} [MetricSpace Y]
    (f : (t : Tray S.reg I) → X (A ◇ t.reg) → Y) : Prop where
  complete : CompleteSpace Y
  fit : Fit S.reg I
  iso (t) : Isometry (f t)
  dense : Dense {y | ∃ t x, f t x = y}
  turn (s t) (x : X (A ◇ s.reg)) (g : s.reg ⇝ t.reg) (h : Layout.Turn s.box t.box g) :
    f t (run (idG ⨷ g) x) = f s x
  extend (s t) (x : X (A ◇ s.reg))
      {B} (m : Layout S.reg I B) (g : s.reg ◇ B ⇝ t.reg)
      (h : Layout.Turn (s.box.pair m) t.box g) :
    f t (run (assocG ⨟ idG ⨷ g) (x ⊠ m.patch S.pad)) = f s x

variable [Coherent R] [IsometricGates X]

lemma Flight.Port.fixture (S : Stock X D) {I : D → Type 1}
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (P : (S.flight I A).Port Y) : Fixture S P where
  complete := inferInstance
  fit := {
    le := fun s _ => Multiset.le_iff_subset s.nodup_slots
    all := Tray.of_slots _
    join := exists_ge_ge
    turn := fun _ _ => ⟨by rintro ⟨_, h⟩; exact h.bag_eq, Layout.exists_turn⟩
    more := fun _ _ h => ⟨_, _, _, (Tray.ramp h).turn⟩
  }
  iso := P.iso
  dense := P.dense
  turn s t x _ h := by
    have e : s ≤ t := h.bag_eq.le
    rw [← Tray.pad_turn S.pad e x h]
    exact P.compat e x
  extend s t x _ m g h := by
    let u : Tray.Ramp s t := ⟨_, m, g, h⟩
    rw [← Tray.pad_eq S.pad u.le x h]
    exact P.compat u.le x

/-- Pins for operations on stacks. -/
structure Fixtures (S : Stock X D) (I : D → Type 1) (A : R) : Prop where
  completion : Fixture S (S.put (A := A) (I := I))
  base_iso : Isometry (S.base (A := A) I)
  base (t : Tray S.reg I) (x : X A) :
    S.base I x = S.put t (x ⊠ t.box.patch S.pad)

  focus (t : Tray S.reg I) :
    (∀ d, Infinite (I d) → Infinite (t.Rest d)) ∧
    (∀ x : X (A ◇ t.reg), S.focus t (S.base t.Rest x) = S.put t x) ∧
    ∀ (u : Tray S.reg t.Rest) (x : X ((A ◇ t.reg) ◇ u.reg)),
      S.focus t (S.put u x) = S.put (t.plus u) (run assocG x)

  move {J} (f : Rename I J) :
    Isometry (S.move (A := A) f) ∧
    (∀ x : X A, S.move f (S.base I x) = S.base J x) ∧
    ∀ (t : Tray S.reg I) (x : X (A ◇ t.reg)),
      S.move f (S.put t x) = S.put (t.map f) x

  gate {B} (g : A ⇝ B) :
    Isometry (S.gate (I := I) g) ∧
    (∀ x : S.Stack I A, S.gate (invG g) (S.gate g x) = x) ∧
    (∀ x : X A, S.gate g (S.base I x) = S.base I (run g x)) ∧
    ∀ (t : Tray S.reg I) (x : X (A ◇ t.reg)),
      S.gate g (S.put t x) = S.put t (run (g ⨷ idG) x)

  tensor (B : R) {J K} {f : Rename I K} {g : Rename J K} (h : Separate f g) :
    (∀ x : S.Stack I A, Isometry (S.tensor (B := B) h x)) ∧
    (∀ y : S.Stack J B, Isometry (fun x : S.Stack I A => S.tensor h x y)) ∧
    (∀ (x : X A) (y : X B),
      S.tensor h (S.base I x) (S.base J y) = S.base K (x ⊠ y)) ∧
    ∀ (s : Tray S.reg I) (t : Tray S.reg J) (x : X (A ◇ s.reg)) (y : X (B ◇ t.reg)),
      S.tensor h (S.put s x) (S.put t y) = S.put (S.together h s t) (run weaveG (x ⊠ y))

lemma Stock.fixtures (S : Stock X D) (I : D → Type 1) (A : R) : Fixtures S I A where
  completion := (S.port I A).fixture _
  base_iso := S.base_iso
  base := S.base_eq
  focus t := ⟨fun d _ => t.infinite_rest d, S.focus_base t, S.focus_put t⟩
  move f := ⟨S.move_iso f, S.move_base f, S.move_put f⟩
  gate g := ⟨S.gate_iso g, S.gate_inv g, S.gate_base g, S.gate_put g⟩
  tensor _ _ _ _ _ h :=
    ⟨S.iso_tensor_left h, S.iso_tensor_right h, S.tensor_base h, S.tensor_put h⟩

end Supply

namespace Whole
open Supply
open ShiftedLattice CAT

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]
  (C : PriceSystem ι) {S : Mask (Safe C.mood)} (L : Nook C S)
  (I : L.D → Type 1) (A : Safe C.mood)

/-- Completion from Hall, and more. -/
structure Seating : Prop where
  salon : Fixtures (table C L) I A
  completion : Fixture (shelf C L) (place C L (I := I) (A := A))

  background (m : Layout L.reg I A) : m.patch (shelf C L).pad = hallO C A
  salon_background (m : Layout L.reg I A) : m.patch (table C L).pad = AuxiliaryCompletion.o C S A
  from_base (t : Tray L.reg I) (x : Hall C A) :
    place C L t (x ⊠ hallO C t.reg) = solo C L I x
  place_o (t : Tray L.reg I) : place C L t (hallO C (A ◇ t.reg)) = o C L I A
  vol_o : vol (o C L I A) = 0

  nonempty : Nonempty (Whole C L I A)
  priced : Priced (Whole C L I A)
  cat : Space (Whole C L I A)
  continuous :
    Continuous (vol : Whole C L I A → ℝ) ∧
    Continuous (Function.uncurry (shift : Whole C L I A → ℝ → Whole C L I A)) ∧
    TopologicalLattice (Whole C L I A)

  solo : Isometry (solo C L I (A := A)) ∧ Bills (solo C L I (A := A))
  bills_place (t : Tray L.reg I) : Bills (place C L t (A := A))
  bills_focus (t : Tray L.reg I) : Bills ((table C L).focus (A := A) t)
  bills_base : Bills ((table C L).base (A := A) I)

  move {J} (f : Rename I J) :
    Bills ((table C L).move (A := A) f) ∧
    ∀ (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)),
      (table C L).move f (place C L t x) = place C L (t.map f) x

  gate {B} (g : A ⇝ B) :
    Bills ((table C L).gate (I := I) g) ∧
    ∀ (t : Tray L.reg I) (x : Hall C (A ◇ t.reg)),
      (table C L).gate g (place C L t x) = place C L t (run (g ⨷ idG) x)

  update (t : Tray L.reg I) (u : Tray L.reg t.Rest) (x : Hall C ((A ◇ t.reg) ◇ u.reg)) :
    (table C L).focus t (place C L u x) = place C L (t.plus u) (run assocG x)

  tensor (B : Safe C.mood) {J K} {f : Rename I K} {g : Rename J K} (h : Separate f g) :
    (∀ x : Whole C L I A, Bills ((table C L).tensor (B := B) h x) (vol x)) ∧
    (∀ y : Whole C L J B, Bills (fun x : Whole C L I A => (table C L).tensor h x y) (vol y)) ∧
    ∀ (s : Tray L.reg I) (t : Tray L.reg J) (x : Hall C (A ◇ s.reg)) (y : Hall C (B ◇ t.reg)),
      (table C L).tensor h (place C L s x) (place C L t y) =
        place C L ((table C L).together h s t) (run weaveG (x ⊠ y))

lemma seating [∀ d, Infinite (I d)] : Seating C L I A where
  salon := Stock.fixtures ..
  completion := (port C L I A).fixture _
  background := raw_fill C L
  salon_background := fill C L
  from_base := place_pack_o C L
  place_o := place_o C L
  vol_o := vol_o C L
  nonempty := ⟨o C L I A⟩
  priced := inferInstance
  cat := inferInstance
  continuous := ⟨ShiftedLattice.continuous_vol,
    ShiftedLattice.continuous_shift_comp continuous_fst continuous_snd, ShiftedLattice.topologicalLattice⟩
  solo := ⟨iso_solo C L, bills_solo C L⟩
  bills_place := bills_place C L
  bills_focus t := (table C L).bills_focus t
  bills_base := (table C L).bills_base
  move f := ⟨(table C L).bills_move f, move_place C L f⟩
  gate g := ⟨(table C L).bills_gate g, gate_place C L g⟩
  update t u x := by rw [place, place, Stock.focus_put, AuxiliaryCompletion.put_run]
  tensor _ _ _ _ _ h :=
    ⟨(table C L).bills_tensor_left h, (table C L).bills_tensor h, tensor_place C L h⟩

end Whole
end OAI.NumberTheory.Transcendence.PeriodBounds
