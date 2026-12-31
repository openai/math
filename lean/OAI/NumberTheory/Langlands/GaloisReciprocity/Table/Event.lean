module

public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Binary event calculus in modular lattices

Independent of ranks. For finite measurements it is convenient to work
with events with specified complement (think an idempotent), with projection
along this complement. See also `Meter.Binary` for splitting in ranked lattices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- An event, with specified complement. -/
@[ext]
structure Event (L : Type) [Lattice L] [BoundedOrder L] where
  yes : L
  no : L
  both : IsCompl yes no

namespace Event

variable {L W : Type} [Lattice L] [BoundedOrder L] [Lattice W] [BoundedOrder W]
variable {e f : Event L} {x y z : L}

variable (e)

instance : Compl (Event L) := ⟨fun e => ⟨e.no, e.yes, e.both.symm⟩⟩

@[simp] lemma compl_yes : eᶜ.yes = e.no := rfl
@[simp] lemma compl_no : eᶜ.no = e.yes := rfl
@[simp] lemma compl_compl : eᶜᶜ = e := rfl

def map (i : BoundedLatticeHom L W) : Event W :=
  ⟨i e.yes, i e.no, e.both.map i⟩

@[simp] lemma map_yes (i : BoundedLatticeHom L W) : (e.map i).yes = i e.yes := rfl
@[simp] lemma map_no (i : BoundedLatticeHom L W) : (e.map i).no = i e.no := rfl

/-- This event splits a cut: the cut is the sum of parts on the two sides. -/
def Splits (x : L) : Prop := (x ⊓ e.yes) ⊔ (x ⊓ e.no) = x

/-- Projection onto the yes part. -/
def proj (x : L) : L := (x ⊔ e.no) ⊓ e.yes

lemma proj_mono : Monotone e.proj :=
  fun _ _ h => inf_le_inf (sup_le_sup h le_rfl) le_rfl

lemma splits_top : e.Splits ⊤ := by
  rw [Splits, top_inf_eq, top_inf_eq, e.both.sup_eq_top]

variable {e}

lemma Splits.compl (h : e.Splits x) : eᶜ.Splits x :=
  (sup_comm ..).trans h

lemma splits_yes (h : x ≤ e.yes) : e.Splits x := by
  rw [Splits, inf_eq_left.mpr h, sup_eq_left.mpr inf_le_left]

lemma splits_no (h : x ≤ e.no) : e.Splits x :=
  (splits_yes (e := eᶜ) h).compl

lemma splits_bot (e : Event L) : e.Splits ⊥ := splits_yes bot_le

lemma Splits.map (h : e.Splits x) (i : BoundedLatticeHom L W) : (e.map i).Splits (i x) := by
  rw [Splits, map_yes, map_no, ← map_inf, ← map_inf, ← map_sup, h]

lemma splits_of_map {i : BoundedLatticeHom L W} (hi : Function.Injective i)
    (h : (e.map i).Splits (i x)) : e.Splits x := by
  unfold Splits
  apply hi
  rw [map_sup, map_inf, map_inf]
  exact h

/-- Commutation of events. -/
def Comm (e f : Event L) : Prop := e.Splits f.yes ∧ e.Splits f.no

lemma comm_self (e : Event L) : e.Comm e := ⟨splits_yes le_rfl, splits_no le_rfl⟩

lemma Comm.compl_right (h : e.Comm f) : e.Comm fᶜ := ⟨h.2, h.1⟩
lemma Comm.compl_left (h : e.Comm f) : eᶜ.Comm f := ⟨h.1.compl, h.2.compl⟩

lemma Comm.map (h : e.Comm f) (i : BoundedLatticeHom L W) :
    (e.map i).Comm (f.map i) := ⟨h.1.map i, h.2.map i⟩

lemma comm_of_map {i : BoundedLatticeHom L W} (hi : Function.Injective i)
    (h : (e.map i).Comm (f.map i)) : e.Comm f :=
  ⟨splits_of_map hi h.1, splits_of_map hi h.2⟩

variable [IsModularLattice L]

lemma proj_sup_no (e : Event L) (x) : e.proj x ⊔ e.no = x ⊔ e.no := by
  rw [proj, inf_sup_assoc_of_le _ le_sup_right, e.both.sup_eq_top, inf_top_eq]

lemma proj_follows_yes (hx : x ≤ e.yes) : (x ⊔ e.no) ⊓ e.yes = x := by
  rw [sup_inf_assoc_of_le _ hx, e.both.symm.inf_eq_bot, sup_bot_eq]

lemma proj_le : e.proj x ≤ y ↔ x ≤ (y ⊓ e.yes) ⊔ e.no := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · calc
      _ ≤ e.proj x ⊔ e.no := by rw [proj_sup_no]; exact le_sup_left
      _ ≤ _ := sup_le_sup (le_inf h inf_le_right) le_rfl
  · calc
      _ ≤ ((y ⊓ e.yes) ⊔ e.no) ⊓ e.yes :=
        inf_le_inf (sup_le h le_sup_right) le_rfl
      _ = y ⊓ e.yes := proj_follows_yes inf_le_right
      _ ≤ _ := inf_le_left

lemma proj_sup (e : Event L) (x y : L) : e.proj (x ⊔ y) = e.proj x ⊔ e.proj y := by
  apply eq_of_forall_ge_iff
  intro z
  rw [proj_le, sup_le_iff, sup_le_iff, proj_le, proj_le]

lemma splits_iff : e.Splits x ↔ e.proj x ≤ x := by
  rw [proj_le]
  constructor
  · intro h
    conv_lhs => rw [← h]
    exact sup_le_sup le_rfl inf_le_right
  · intro h
    have := inf_eq_right.mpr h
    rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm e.no] at this
    exact this

lemma Splits.proj_le (h : e.Splits x) : e.proj x ≤ x := splits_iff.mp h

lemma Splits.proj_eq (h : e.Splits x) : e.proj x = x ⊓ e.yes :=
  le_antisymm (le_inf h.proj_le inf_le_right) (inf_le_inf le_sup_left le_rfl)

lemma Splits.sup (h : e.Splits x) (k : e.Splits y) : e.Splits (x ⊔ y) := by
  rw [splits_iff, proj_sup]
  exact sup_le_sup h.proj_le k.proj_le

lemma Splits.inf (h : e.Splits x) (k : e.Splits y) : e.Splits (x ⊓ y) :=
  splits_iff.mpr (le_inf ((e.proj_mono inf_le_left).trans h.proj_le)
    ((e.proj_mono inf_le_right).trans k.proj_le))

lemma Splits.distrib (h : e.Splits x) (k : e.Splits y) :
    (x ⊔ y) ⊓ e.yes = x ⊓ e.yes ⊔ y ⊓ e.yes := by
  rw [← (h.sup k).proj_eq, proj_sup, h.proj_eq, k.proj_eq]

lemma Comm.symm_yes (h : e.Comm f) : f.Splits e.yes := by
  rw [Splits, inf_comm e.yes, inf_comm e.yes, ← h.1.distrib h.2, f.both.sup_eq_top, top_inf_eq]

lemma Comm.symm (h : e.Comm f) : f.Comm e :=
  ⟨h.symm_yes, h.compl_left.symm_yes⟩

end Event

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
