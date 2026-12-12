module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Order.Directed
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Finite layouts

An abstract slot calculus for auxiliaries and spectators.

* Slot types `D`; supply `I`; register `r d` for each type.
* A `Layout` arranges slots to form a larger register, with a computable
  multiset of used slots. We prove that the system of structural reorderings
  (`Turn`) is transitive on layouts using the same multiset. More importantly, when
  the multiset has no repeats all these reorderings **agree**, as actual gates
  (assuming coherence of the world).
* A `Tray` is a repetition-free layout.

Uses the circuit coherence results for period relations; see also its Bundle file for a
related commutative-monoid trick. Here we use indexing to make it cheap to
change slot addresses (no typecasts on the register or the states on it).
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {R D : Type 1} [GateSystem R] {r : D → R} {I J K : D → Type 1} {A B C E : R}

abbrev Rename (I J : D → Type 1) := ∀ d, I d ↪ J d

abbrev Rename.refl (I : D → Type 1) : Rename I I := fun _ => .refl _
abbrev Rename.trans (f : Rename I J) (g : Rename J K) : Rename I K :=
  fun d => (f d).trans (g d)

def Rename.onSlots (f : Rename I J) : Sigma I ↪ Sigma J := .sigmaMap (.refl _) f

inductive Layout (r : D → R) (I : D → Type 1) : R → Type 1
| nil : Layout r I unitR
| one {d} (i : I d) : Layout r I (r d)
| pair {A B : R} (a : Layout r I A) (b : Layout r I B) : Layout r I (A ◇ B)

namespace Layout

@[simp] def bag : {A : R} → Layout r I A → Multiset (Sigma I)
  | _, .nil => 0
  | _, .one i => {⟨_, i⟩}
  | _, .pair a b => a.bag + b.bag

@[simp] def map (f : Rename I J) : {A : R} → Layout r I A → Layout r J A
  | _, .nil => .nil
  | _, .one i => .one (f _ i)
  | _, .pair a b => .pair (a.map f) (b.map f)

@[simp] theorem bag_map (a : Layout r I A) (f : Rename I J) :
    (a.map f).bag = a.bag.map f.onSlots := by
  induction a with
  | one => rw [map, bag, bag, Multiset.map_singleton]; rfl
  | _ => simp_all

theorem map_congr (a : Layout r I A) {f g : Rename I J}
    (h : ∀ d (i : I d), ⟨d, i⟩ ∈ a.bag → f d i = g d i) :
    a.map f = a.map g := by
  induction a with
  | nil => rfl
  | one i => rw [map, map, h _ i (by simp)]
  | pair a b ih ik =>
    rw [map, map, ih, ik] <;>
      exact fun d i m => h _ _ (by simp [m])

@[simp] theorem map_refl (a : Layout r I A) : a.map (.refl I) = a := by
  induction a with
  | pair => simp_all
  | _ => rfl

@[simp] theorem map_map (a : Layout r I A) (f : Rename I J) (g : Rename J K) :
    (a.map f).map g = a.map (f.trans g) := by
  induction a with
  | pair => simp_all
  | _ => rfl

theorem exists_layout (r : D → R) (s : Multiset (Sigma I)) :
    ∃ A, ∃ a : Layout r I A, a.bag = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨_, .nil, rfl⟩
  | cons i s ih =>
    obtain ⟨_, a, rfl⟩ := ih
    exact ⟨_, .pair (.one i.2) a, by simp⟩

/-- Structural reorderings. -/
inductive Turn : {A B : R} → Layout r I A → Layout r I B → (A ⇝ B) → Prop
  | refl {A : R} (a : Layout r I A) : Turn a a idG
  | inv {A B : R} {a : Layout r I A} {b : Layout r I B} {g : A ⇝ B} :
      Turn a b g → Turn b a (invG g)
  | seq {A B C : R} {a : Layout r I A} {b : Layout r I B} {c : Layout r I C}
      {g : A ⇝ B} {h : B ⇝ C} : Turn a b g → Turn b c h → Turn a c (g ⨟ h)
  | par {A B C E : R} {a : Layout r I A} {b : Layout r I B} {c : Layout r I C}
      {d : Layout r I E} {g : A ⇝ C} {h : B ⇝ E} :
      Turn a c g → Turn b d h → Turn (.pair a b) (.pair c d) (g ⨷ h)
  | swap {A B : R} (a : Layout r I A) (b : Layout r I B) :
      Turn (.pair a b) (.pair b a) swapG
  | assoc {A B C : R} (a : Layout r I A) (b : Layout r I B) (c : Layout r I C) :
      Turn (.pair (.pair a b) c) (.pair a (.pair b c)) assocG
  | left {A : R} (a : Layout r I A) : Turn (.pair .nil a) a leftG
  | right {A : R} (a : Layout r I A) : Turn (.pair a .nil) a rightG

variable {a : Layout r I A} {b : Layout r I B} {g : A ⇝ B}

theorem Turn.map (t : Turn a b g) (f : Rename I J) :
    Turn (a.map f) (b.map f) g := by
  induction t with
  | refl => exact .refl _
  | inv _ ih => exact ih.inv
  | seq _ _ ih ik => exact ih.seq ik
  | par _ _ ih ik => exact ih.par ik
  | swap => exact .swap _ _
  | assoc => exact .assoc _ _ _
  | left => exact .left _
  | right => exact .right _

theorem Turn.bag_eq (t : Turn a b g) : a.bag = b.bag := by
  induction t with
  | swap => exact add_comm ..
  | assoc => exact add_assoc ..
  | _ => simp_all

section Existence

/- Existence via a commutative monoid of layouts modulo Turn. -/

private def orbits (r : D → R) (I : D → Type 1) : Setoid (Sigma (Layout r I)) where
  r x y := ∃ g, Turn x.2 y.2 g
  iseqv := {
    refl _ := ⟨_, .refl _⟩
    symm := fun ⟨_, h⟩ => ⟨_, h.inv⟩
    trans := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.seq k⟩
  }

private def orbit (x : Layout r I A) : Quotient (orbits r I) :=
  Quotient.mk _ ⟨_, x⟩

private local instance : Zero (Quotient (orbits r I)) where
  zero := orbit .nil

private local instance : Add (Quotient (orbits r I)) where
  add := Quotient.map₂ (fun x y => ⟨_, .pair x.2 y.2⟩)
    (fun _ _ ⟨_, h⟩ _ _ ⟨_, k⟩ => ⟨_, h.par k⟩)

private local instance : AddCommMonoid (Quotient (orbits r I)) where
  zero_add := Quotient.ind fun _ => Quotient.sound ⟨_, .left _⟩
  add_zero := Quotient.ind fun _ => Quotient.sound ⟨_, .right _⟩
  add_comm q q' := Quotient.inductionOn₂ q q' fun _ _ => Quotient.sound ⟨_, .swap _ _⟩
  add_assoc q q' q'' :=
    Quotient.inductionOn₃ q q' q'' fun _ _ _ => Quotient.sound ⟨_, .assoc _ _ _⟩
  nsmul := nsmulRec

private theorem orbit_eq (a : Layout r I A) :
    orbit a = (a.bag.map fun x => orbit (.one x.2)).sum := by
  induction a with
  | pair _ _ ih ik =>
    rw [bag, Multiset.map_add, Multiset.sum_add, ← ih, ← ik]
    rfl
  | nil => rw [bag, Multiset.map_zero, Multiset.sum_zero]; rfl
  | one => simp

theorem exists_turn (h : a.bag = b.bag) : ∃ g, Turn a b g := by
  have eq : orbit a = orbit b := by rw [orbit_eq, orbit_eq b, h]
  exact Quotient.exact eq

end Existence

section States

variable {X : R → Type*} [Wires X]

/-- Collect a background state (one per type) on the layout. -/
@[simp] def patch (o : ∀ d, X (r d)) : {A : R} → Layout r I A → X A
  | _, .nil => vac
  | _, .one _ => o _
  | _, .pair a b => a.patch o ⊠ b.patch o

@[simp] theorem patch_map (o : ∀ d, X (r d)) (a : Layout r I A) (f : Rename I J) :
    (a.map f).patch o = a.patch o := by
  induction a <;> simp_all

theorem Turn.patch_eq (t : Turn a b g) (o : ∀ d, X (r d)) :
    run g (a.patch o) = b.patch o := by
  induction t with
  | inv _ ih => rw [← ih, run_inv]
  | seq _ _ ih ik => rw [run_seq, ih, ik]
  | _ => simp_all

end States

section Uniqueness

variable {Y : R → Type} [Wires Y]

-- `Option` here allows testing in a system empty on some of the slots
-- we aren't using.
@[simp] private def fill (f : ∀ x : Sigma I, Option (Y (r x.1))) :
    {A : R} → Layout r I A → Option (Y A)
  | _, .nil => some vac
  | _, .one i => f ⟨_, i⟩
  | _, .pair a b => (a.fill f).bind fun y => (b.fill f).map (pack y)

private theorem fill_congr {f f' : ∀ x : Sigma I, Option (Y (r x.1))}
    (h : ∀ x ∈ a.bag, f x = f' x) :
    a.fill f = a.fill f' := by
  induction a with
  | nil => rfl
  | one => exact h _ (by simp)
  | pair _ _ ih ik =>
    rw [fill, fill, ih, ik] <;> exact fun x hx => h x (by simp [hx])

private theorem Turn.fill_eq (t : Turn a b g) (f : ∀ x : Sigma I, Option (Y (r x.1))) :
    (a.fill f).map (run g) = b.fill f := by
  induction t with
  | refl => rw [show (run idG : Y _ → _) = id from funext run_id]; simp
  | @inv _ _ a _ _ _ ih => rw [← ih]; cases a.fill f <;> simp
  | @seq _ _ _ a _ _ _ _ _ _ ih ik => rw [← ik, ← ih]; cases a.fill f <;> simp [run_seq]
  | @par _ _ _ _ a b _ _ _ _ _ _ ih ik =>
    rw [fill, fill, ← ih, ← ik]
    cases a.fill f <;> cases b.fill f <;> simp
  | swap a b =>
    rw [fill, fill]
    cases a.fill f <;> cases b.fill f <;> simp
  | assoc a b c =>
    simp only [fill]
    cases a.fill f <;> cases b.fill f <;> cases c.fill f <;> simp
  | left a =>
    simp only [fill]
    cases a.fill f <;> simp
  | right a =>
    simp only [fill]
    cases a.fill f <;> simp

private def Post (t : Token Y) (k : Y A → Y B) : Prop :=
  ∀ C (h : Y C → Y A), t.ctx h → t.ctx (fun y => k (h y))

private theorem Post.ctx {t : Token Y} {k : Y A → Y B} (p : Post t k) : t.ctx k :=
  p _ _ (t.self A)

private theorem Post.preLeft {t : Token Y} {k : Y (A ◇ B) → Y C} (p : Post t k) (z : Y B) :
    Post t (fun y => k (y ⊠ z)) :=
  fun _ _ h => p _ _ (t.pack_left z h)

private theorem Post.preRight {t : Token Y} {k : Y (A ◇ B) → Y C} (p : Post t k) (y : Y A) :
    Post t (fun z => k (y ⊠ z)) :=
  fun _ _ h => p _ _ (t.pack_right y h)

private theorem fill_ext (t : Token Y) (a : Layout r I A) (ha : a.bag.Nodup)
    {k l : Y A → Y C} (pk : Post t k) (pl : Post t l)
    (eq : ∀ f y, a.fill f = some y → k y = l y) :
    ∀ y, k y = l y := by
  classical
  induction a with
  | nil =>
    apply t.by_vac pk.ctx pl.ctx
    exact eq (fun _ => none) vac rfl
  | one i =>
    intro y
    apply eq (Function.update (fun _ => none) ⟨_, i⟩ (some y))
    simp
  | pair a b ih ik =>
    obtain ⟨ha', hb', hd⟩ := Multiset.nodup_add.mp ha
    apply t.by_pair pk.ctx pl.ctx
    intro y z
    refine ih ha' (pk.preLeft z) (pl.preLeft z) ?_ y
    intro f y' h
    refine ik hb' (pk.preRight y') (pl.preRight y') ?_ z
    intro f' z' h'
    let F := fun x => if x ∈ a.bag then f x else f' x
    have Fa : a.fill F = some y' :=
      (fill_congr (fun _ hx => ite_eq_left hx)).trans h
    have Fb : b.fill F = some z' :=
      (fill_congr (fun _ hx => ite_eq_right (Multiset.disjoint_left.mp hd.symm hx))).trans h'
    exact eq F _ (by simp [Fa, Fb])

theorem Turn.unique [Coherent R] {g' : A ⇝ B} (t : Turn a b g)
    (t' : Turn a b g') (ha : a.bag.Nodup) : g = g' := by
  apply Coherent.ext
  intro Y _ τ
  refine fill_ext τ a ha (fun _ _ h => τ.run_ctx _ h) (fun _ _ h => τ.run_ctx _ h) ?_
  intro f y h
  simpa only [h, Option.map_some, Option.some.injEq] using (t.fill_eq f).trans (t'.fill_eq f).symm

end Uniqueness

end Layout

/-- A finite tray of slots: each layout using those slots once gives a tray. -/
structure Tray (r : D → R) (I : D → Type 1) where
  reg : R
  box : Layout r I reg
  nodup : box.bag.Nodup

namespace Tray

def slots (a : Tray r I) := a.box.bag

theorem nodup_slots (a : Tray r I) : a.slots.Nodup := a.nodup

abbrev nil : Tray r I := ⟨_, .nil, by simp⟩

abbrev one {d : D} (i : I d) : Tray r I := ⟨_, .one i, by simp⟩

@[simp] theorem slots_nil : (nil : Tray r I).slots = 0 := rfl

@[simp] theorem slots_one {d : D} (i : I d) : (one i : Tray r I).slots = {⟨d, i⟩} := rfl

abbrev Apart (a b : Tray r I) := Disjoint a.slots b.slots

abbrev pair (a b : Tray r I) (h : a.Apart b) : Tray r I where
  reg := a.reg ◇ b.reg
  box := .pair a.box b.box
  nodup := Multiset.nodup_add.mpr ⟨a.nodup, b.nodup, h⟩

@[simp] theorem slots_pair (a b : Tray r I) (h : a.Apart b) :
    (a.pair b h).slots = a.slots + b.slots := rfl

abbrev map (f : Rename I J) (a : Tray r I) : Tray r J where
  reg := a.reg
  box := a.box.map f
  nodup := by rw [Layout.bag_map]; exact a.nodup.map f.onSlots.injective

@[simp] theorem slots_map (a : Tray r I) (f : Rename I J) :
    (a.map f).slots = a.slots.map f.onSlots := a.box.bag_map f

instance : Preorder (Tray r I) := Preorder.lift slots

instance : Inhabited (Tray r I) := ⟨nil⟩

theorem le_def {s t : Tray r I} : s ≤ t ↔ s.slots ≤ t.slots := Iff.rfl

theorem of_slots (r : D → R) (b : Multiset (Sigma I)) (h : b.Nodup) :
    ∃ s : Tray r I, s.slots = b := by
  obtain ⟨_, a, rfl⟩ := Layout.exists_layout r b
  exact ⟨⟨_, a, h⟩, rfl⟩

instance : IsDirectedOrder (Tray r I) := by
  classical
  constructor
  intro s t
  obtain ⟨u, hu⟩ := of_slots r (s.slots ∪ t.slots) (Multiset.nodup_union.mpr
    ⟨s.nodup_slots, t.nodup_slots⟩)
  refine ⟨u, ?_, ?_⟩ <;> rw [le_def, hu]
  · exact Multiset.le_union_left ..
  · exact Multiset.le_union_right ..

theorem map_le (f : Rename I J) {s t : Tray r I} (h : s ≤ t) : s.map f ≤ t.map f := by
  rw [le_def, slots_map, slots_map]
  exact Multiset.map_le_map h

theorem nil_le (s : Tray r I) : nil ≤ s := by
  rw [le_def, slots_nil]
  exact Multiset.zero_le _

theorem left_le_pair {s t : Tray r I} (h : s.Apart t) : s ≤ s.pair t h := by
  rw [le_def, slots_pair]
  exact Multiset.le_add_right ..

theorem right_le_pair {s t : Tray r I} (h : s.Apart t) : t ≤ s.pair t h := by
  rw [le_def, slots_pair]
  exact Multiset.le_add_left ..

/-- Data witnessing tray inclusion: we'll be able to "pad" using any such data. -/
structure Ramp (s t : Tray r I) where
  reg : R
  more : Layout r I reg
  gate : s.reg ◇ reg ⇝ t.reg
  turn : Layout.Turn (s.box.pair more) t.box gate

variable {s t u : Tray r I}

theorem Ramp.le (p : Ramp s t) : s ≤ t := by
  change s.box.bag ≤ t.box.bag
  rw [← p.turn.bag_eq, Layout.bag]
  exact Multiset.le_add_right ..

theorem ramp_exists (h : s ≤ t) : Nonempty (Ramp s t) := by
  obtain ⟨m, hm⟩ := exists_add_of_le (show s.box.bag ≤ t.box.bag from h)
  obtain ⟨_, a, rfl⟩ := Layout.exists_layout r m
  obtain ⟨g, hg⟩ := Layout.exists_turn (a := s.box.pair a) hm.symm
  exact ⟨⟨_, a, g, hg⟩⟩

noncomputable def ramp (h : s ≤ t) : Ramp s t := Classical.choice (ramp_exists h)

variable {X : R → Type*} [Wires X] (o : ∀ d, X (r d))

/-- The padding on the active register `A`. See `pad_eq`. -/
noncomputable def pad (h : s ≤ t) (x : X (A ◇ s.reg)) : X (A ◇ t.reg) :=
  let p := ramp h
  run (assocG ⨟ idG ⨷ p.gate) (x ⊠ p.more.patch o)

variable [Coherent R]

theorem pad_eq (h : s ≤ t) (x : X (A ◇ s.reg)) {m : Layout r I B}
    {g : s.reg ◇ B ⇝ t.reg} (hg : Layout.Turn (s.box.pair m) t.box g) :
    pad o h x = run (assocG ⨟ idG ⨷ g) (x ⊠ m.patch o) := by
  let p := ramp h
  change run (assocG ⨟ idG ⨷ p.gate) (x ⊠ p.more.patch o) = _
  obtain ⟨k, hk⟩ := Layout.exists_turn (show p.more.bag = m.bag from
    add_left_cancel (show s.box.bag + _ = _ from p.turn.bag_eq.trans hg.bag_eq.symm))
  rw [p.turn.unique (((Layout.Turn.refl s.box).par hk).seq hg)
      (p.turn.bag_eq.symm ▸ t.nodup),
    ← hk.patch_eq o]
  circuit

theorem Ramp.pad_eq (p : Ramp s t) (x : X (A ◇ s.reg)) :
    pad o p.le x = run (assocG ⨟ idG ⨷ p.gate) (x ⊠ p.more.patch o) :=
  Tray.pad_eq o p.le x p.turn

theorem pad_turn (h : s ≤ t) (x : X (A ◇ s.reg)) {g : s.reg ⇝ t.reg}
    (hg : Layout.Turn s.box t.box g) :
    pad o h x = run (idG ⨷ g) x := by
  rw [pad_eq o h x ((Layout.Turn.right _).seq hg), Layout.patch]
  circuit

theorem pad_self (x : X (A ◇ s.reg)) : pad o (le_refl s) x = x := by
  rw [pad_turn o _ x (.refl _)]; simp

theorem pad_trans (h : s ≤ t) (k : t ≤ u) (x : X (A ◇ s.reg)) :
    pad o k (pad o h x) = pad o (h.trans k) x := by
  obtain ⟨p⟩ := ramp_exists h
  obtain ⟨q⟩ := ramp_exists k
  have hg := (Layout.Turn.assoc _ _ _).inv.seq ((p.turn.par (.refl q.more)).seq q.turn)
  rw [p.pad_eq o, q.pad_eq o, pad_eq o _ x hg, Layout.patch]
  change _ = _
  circuit

theorem pad_nil (t : Tray r I) (x : X A) :
    pad o (nil_le t) (x ⊠ vac) = x ⊠ t.box.patch o := by
  rw [pad_eq o _ _ (Layout.Turn.left t.box)]
  circuit

theorem pad_pair (h : s.Apart t) (x : X (A ◇ s.reg)) :
    pad o (left_le_pair h) x = run assocG (x ⊠ t.box.patch o) := by
  rw [pad_eq o _ _ (Layout.Turn.refl (s.box.pair t.box))]
  circuit

theorem pad_pair_right (h : s.Apart t) (x : X (A ◇ t.reg)) :
    pad o (right_le_pair h) x = run (assocG ⨟ idG ⨷ swapG) (x ⊠ s.box.patch o) :=
  pad_eq o _ _ (Layout.Turn.swap t.box s.box)

theorem pad_rename (f : Rename I J) (h : s ≤ t) (x : X (A ◇ s.reg)) :
    pad o (map_le f h) x = pad o h x := by
  obtain ⟨p⟩ := ramp_exists h
  rw [p.pad_eq o, pad_eq o (map_le f h) x (m := p.more.map f) (p.turn.map f),
    Layout.patch_map]

theorem pad_run (h : s ≤ t) (g : A ⇝ B) (x : X (A ◇ s.reg)) :
    pad o h (run (g ⨷ idG) x) = run (g ⨷ idG) (pad o h x) := by
  obtain ⟨p⟩ := ramp_exists h
  rw [p.pad_eq o, p.pad_eq o]
  circuit

end Tray

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
