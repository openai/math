module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite labels

An alphabet's events and atoms in a bounded lattice. We don't require rank
or measurable spaces for this preliminary calculus. Essential use: if a
nonzero cut splits, we can case-split until meeting an atom. All proofs here
use binary events.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- A (finite-alphabet) label. -/
@[ext]
structure Label (L A : Type) [Lattice L] [BoundedOrder L] where
  /-- All the events. -/
  cell : BoundedLatticeHom (Set A) L

namespace Label

variable {L W : Type} [Lattice L] [BoundedOrder L] [Lattice W] [BoundedOrder W]
  {A B : Type}

variable (r : Label L A)

def atom (a : A) : L := r.cell {a}

def ev (s : Set A) : Event L :=
  ⟨r.cell s, r.cell sᶜ, isCompl_compl.map _⟩

def push (i : BoundedLatticeHom L W) : Label W A :=
  ⟨i.comp r.cell⟩

def map (f : A → B) : Label L B :=
  ⟨r.cell.comp
    { toFun := Set.preimage f
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl }⟩

def Splits (x : L) : Prop := ∀ s, (r.ev s).Splits x

def Comm (u : Label L B) : Prop := ∀ t, r.Splits (u.cell t)

@[simp] lemma push_cell (i : BoundedLatticeHom L W) (s) :
    (r.push i).cell s = i (r.cell s) := rfl

@[simp] lemma push_atom (i : BoundedLatticeHom L W) (a) :
    (r.push i).atom a = i (r.atom a) := rfl

@[simp] lemma map_cell (f : A → B) (s) : (r.map f).cell s = r.cell (f ⁻¹' s) := rfl

@[simp] lemma ev_yes (s) : (r.ev s).yes = r.cell s := rfl
@[simp] lemma ev_no (s) : (r.ev s).no = r.cell sᶜ := rfl

lemma mono : Monotone r.cell := OrderHomClass.monotone _

@[simp] lemma cell_univ : r.cell Set.univ = ⊤ := map_top _
@[simp] lemma cell_empty : r.cell ∅ = ⊥ := map_bot _

lemma cell_union (s t) : r.cell (s ∪ t) = r.cell s ⊔ r.cell t := map_sup _ _ _
lemma cell_inter (s t) : r.cell (s ∩ t) = r.cell s ⊓ r.cell t := map_inf _ _ _

lemma atom_le {a} {s : Set A} (ha : a ∈ s) : r.atom a ≤ r.cell s :=
  r.mono (Set.singleton_subset_iff.mpr ha)

lemma atom_disjoint {a} {s : Set A} (ha : a ∉ s) : Disjoint (r.cell s) (r.atom a) :=
  (r.ev s).both.disjoint.mono_right (r.atom_le ha)

lemma mem_of_piece {x : L} (hx : x ≠ ⊥) {s : Set A} {a}
    (h : x ≤ r.cell s) (k : x ≤ r.atom a) : a ∈ s := by
  by_contra hh
  exact hx (le_bot_iff.mp (r.atom_disjoint hh h k))

lemma splits_top : r.Splits ⊤ := fun _ => Event.splits_top _
lemma splits_bot : r.Splits ⊥ := fun _ => Event.splits_bot _

lemma splits_cell (s) : r.Splits (r.cell s) := by
  intro t
  rw [Event.Splits, ev_yes, ev_no, ← cell_inter, ← cell_inter, ← cell_union,
    ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]

lemma splits_atom (a) : r.Splits (r.atom a) := r.splits_cell _

lemma comm_self : r.Comm r := r.splits_cell

variable {r} {u : Label L B} {x y : L}

lemma Splits.push (h : r.Splits x) (i : BoundedLatticeHom L W) : (r.push i).Splits (i x) :=
  fun s => (h s).map _

lemma Comm.push (h : r.Comm u) (i : BoundedLatticeHom L W) : (r.push i).Comm (u.push i) :=
  fun t => (h t).push i

lemma Comm.atom (h : r.Comm u) (a) : r.Splits (u.atom a) := h _

lemma splits_of_push {i : BoundedLatticeHom L W} (hi : Function.Injective i)
    (h : (r.push i).Splits (i x)) : r.Splits x :=
  fun s => Event.splits_of_map hi (h s)

lemma Comm.ev (h : r.Comm u) (s t) : (r.ev s).Comm (u.ev t) := ⟨h t s, h tᶜ s⟩

lemma Splits.map (h : r.Splits x) (f : A → B) : (r.map f).Splits x := fun _ => h _

variable [IsModularLattice L]

lemma Comm.symm (h : r.Comm u) : u.Comm r := fun s t => (h.ev s t).symm.1

lemma Splits.inf (h : r.Splits x) (k : r.Splits y) : r.Splits (x ⊓ y) :=
  fun s => (h s).inf (k s)

lemma Splits.sup (h : r.Splits x) (k : r.Splits y) : r.Splits (x ⊔ y) :=
  fun s => (h s).sup (k s)

lemma Splits.distrib (h : r.Splits x) (s t) :
    x ⊓ r.cell (s ∪ t) = (x ⊓ r.cell s) ⊔ (x ⊓ r.cell t) := by
  refine le_antisymm ?_ (le_inf (sup_le inf_le_left inf_le_left)
    (by rw [cell_union]; exact sup_le_sup inf_le_right inf_le_right))
  conv_lhs => rw [← (h.inf (r.splits_cell (s ∪ t))) s]
  rw [ev_yes, ev_no]
  apply sup_le_sup (inf_le_inf inf_le_left le_rfl)
  rw [inf_assoc, ← cell_inter]
  exact inf_le_inf le_rfl (r.mono fun _ k => k.1.resolve_left k.2)

variable [Finite A]

lemma Splits.cell_induction (h : r.Splits x) (P : L → Prop) (s : Set A)
    (bot : P ⊥) (sup : ∀ a b, P a → P b → P (a ⊔ b))
    (one : ∀ a ∈ s, P (x ⊓ r.atom a)) :
    P (x ⊓ r.cell s) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => rwa [cell_empty, inf_bot_eq]
  | @insert a t _ _ ih =>
    rw [← Set.singleton_union, h.distrib]
    exact sup _ _ (one a (Set.mem_insert ..)) (ih fun b hb => one b (Set.mem_insert_of_mem _ hb))

lemma Splits.cell_test (h : r.Splits x) {s} (one : ∀ a ∈ s, x ⊓ r.atom a ≤ y) :
    x ⊓ r.cell s ≤ y :=
  h.cell_induction (· ≤ y) s bot_le (fun _ _ => sup_le) one

lemma Splits.test (h : r.Splits x) (one : ∀ a, x ⊓ r.atom a ≤ y) : x ≤ y := by
  simpa only [cell_univ, inf_top_eq] using h.cell_test (fun a (_ : a ∈ Set.univ) => one a)

lemma Splits.hit (h : r.Splits x) (hx : x ≠ ⊥) : ∃ a, x ⊓ r.atom a ≠ ⊥ := by
  by_contra! he
  exact hx (le_bot_iff.mp (h.test fun a => (he a).le))

end Label

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
