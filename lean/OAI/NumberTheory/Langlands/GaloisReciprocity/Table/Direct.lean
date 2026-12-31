module
public import Mathlib.Algebra.BigOperators.Finprod

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Label
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bunch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Sync

/-!
# Labels from independent atoms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {A L : Type} [Finite A] [Lattice L] [BoundedOrder L]

def groupCell (f : A → L) (s : Set A) := pile (fun i : s => f i)

variable {f : A → L} {s t : Set A} {x : L}

lemma group_le : groupCell f s ≤ x ↔ ∀ i ∈ s, f i ≤ x :=
  pile_le.trans Subtype.forall

lemma le_group (f : A → L) {i} (h : i ∈ s) : f i ≤ groupCell f s :=
  group_le.mp le_rfl i h

lemma group_mono (f : A → L) : Monotone (groupCell f) :=
  fun _ _ h => group_le.mpr fun _ m => le_group _ (h m)

lemma group_union (f : A → L) (s t) :
    groupCell f (s ∪ t) = groupCell f s ⊔ groupCell f t :=
  eq_of_forall_ge_iff fun _ => by simp only [sup_le_iff,group_le,Set.mem_union, or_imp,forall_and]

lemma group_empty (f : A → L) : groupCell f ∅ = ⊥ := by rw [← le_bot_iff,group_le]; simp

lemma group_univ (f : A → L) : groupCell f Set.univ = pile f :=
  eq_of_forall_ge_iff fun _ => by rw [group_le,pile_le]; simp

lemma group_one (f : A → L) (i) : groupCell f {i} = f i :=
  eq_of_forall_ge_iff fun _ => by rw [group_le]; simp

lemma group_insert (f : A → L) (i) (s) :
    groupCell f (insert i s) = f i ⊔ groupCell f s := by
  rw [← Set.singleton_union,group_union,group_one]

def Direct (f : A → L) : Prop :=
  ∀ i, Disjoint (f i) (groupCell f ({i} : Set A)ᶜ)

namespace Direct

variable (h : Direct f)

include h

lemma away {i} (n : i ∉ s) : Disjoint (f i) (groupCell f s) :=
  (h i).mono_right (group_mono _ (show s ⊆ ({i} : Set A)ᶜ from fun j m (e : j = i) => n (e ▸ m)))

variable [IsModularLattice L]

lemma disjoint (d : Disjoint s t) : Disjoint (groupCell f s) (groupCell f t) := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => rw [group_empty]; exact disjoint_bot_left
  | @insert i s n _ ih =>
    rw [Set.disjoint_insert_left] at d
    have cut : Disjoint (f i) (groupCell f s ⊔ groupCell f t) := by
      rw [← group_union]; exact h.away (by simp [n,d.1])
    rw [group_insert,sup_comm,disjoint_iff]
    apply le_bot_iff.mp
    apply ih d.2 _ inf_le_right
    calc
      _ ≤ (groupCell f s ⊔ f i) ⊓ (groupCell f s ⊔ groupCell f t) :=
        inf_le_inf le_rfl le_sup_right
      _ = groupCell f s := by
        rw [sup_inf_assoc_of_le _ le_sup_left,cut.eq_bot,sup_bot_eq]

lemma inter (s t) :
    groupCell f (s ∩ t) = groupCell f s ⊓ groupCell f t := by
  have d : Disjoint (s \ t) t := Set.disjoint_sdiff_left
  conv_rhs => rw [← Set.inter_union_sdiff s t,group_union]
  rw [sup_inf_assoc_of_le _ (group_mono _ Set.inter_subset_right),(h.disjoint d).eq_bot,
    sup_bot_eq]

def label (cover : pile f = ⊤) : Label L A where
  cell := {
    toFun := groupCell f
    map_sup' := group_union f
    map_inf' := h.inter
    map_bot' := group_empty f
    map_top' := (group_univ f).trans cover
  }

lemma label_atom (cover) (i) : (h.label cover).atom i = f i := group_one ..

end Direct

lemma Direct.rk_group [Ranked L] (h : Direct f) (bot : rk (⊥ : L) = 0) (s : Finset A) :
    rk (groupCell f s) = ∑ i ∈ s, rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [group_empty,bot]
  | @insert i s n ih =>
    rw [Finset.coe_insert,group_insert, Finset.sum_insert n,← ih]
    have e := rk_sup_add_rk_inf (f i) (groupCell f s)
    rwa [(h.away (s:=(s : Set A)) n).eq_bot,bot,add_zero] at e

lemma Direct.cover [Ranked L] (h : Direct f)
    (bot : rk (⊥ : L) = 0) (big : rk (⊤ : L) ≤ ∑ᶠ i, rk (f i)) : pile f = ⊤ := by
  let := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype,← h.rk_group bot,Finset.coe_univ,group_univ] at big
  exact eq_of_le_of_rk_ge le_top big

namespace Label

variable (r : Label L A)

lemma cell_group (s) : r.cell s = groupCell r.atom s := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => rw [group_empty,cell_empty]
  | @insert i t _ _ ih =>
    rw [group_insert,← Set.singleton_union,cell_union,ih]
    rfl

lemma cell_le {s} : r.cell s ≤ x ↔ ∀ i ∈ s, r.atom i ≤ x := by rw [cell_group,group_le]

lemma ext_atom {r u : Label L A} (h : ∀ i, r.atom i = u.atom i) : r = u := by
  ext s
  rw [cell_group,cell_group,funext h]

lemma direct : Direct r.atom := by
  intro i; rw [← cell_group]
  exact (r.ev _).both.disjoint

variable [IsModularLattice L]

omit [Finite A] in
lemma splits_unite {s t} (a : (r.ev s).Splits x) (b : (r.ev t).Splits x) :
    (r.ev (s ∪ t)).Splits x := by
  have h : (r.ev (s ∪ t))ᶜ.Splits x :=
    Event.split_meet (by simp [cell_inter]) (by simp [cell_union])
      ((r.comm_self.ev s t).compl_left.compl_right) a.compl b.compl
  exact h.compl

lemma splits_atoms (h : ∀ i, (r.ev {i}).Splits x) : r.Splits x := by
  intro s
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact Event.splits_no (by simp)
  | @insert i t _ _ ih =>
    rw [← Set.singleton_union]
    exact r.splits_unite (h i) ih

lemma comm_atoms {B : Type} [Finite B] (u : Label L B)
    (h : ∀ i j, (r.ev {i}).Splits (u.atom j)) : r.Comm u := by
  intro t
  rw [cell_group]
  exact pile_ind r.splits_bot (fun _ _ => Splits.sup) (fun _ => r.splits_atoms (fun _ => h ..))

end Label

variable {v : L}

lemma pile_val (f : A → Set.Iic v) :
    (pile f).val = pile (fun i => (f i).val) := by
  refine le_antisymm ?_ (pile_le.mpr fun i => le_pile f i)
  have le := pile_le.mpr (fun i => (f i).property)
  exact (show pile f ≤ ⟨_,le⟩ from pile_le.mpr (fun i => le_pile (fun j => (f j).val) i))

lemma Label.cell_val_le (r : Label (Set.Iic v) A) {s} :
    (r.cell s).val ≤ x ↔ ∀ i ∈ s, (r.atom i).val ≤ x := by
  rw [r.cell_group,groupCell,pile_val,pile_le,Subtype.forall]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
