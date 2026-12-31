module
public import Mathlib.Data.Set.Card

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Event
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bunch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Sync

/-!
# Joint events
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Event

variable {L : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
  {I : Type} [Finite I] {e : Event L} {x y : L}

lemma proj_bot (e : Event L) : e.proj ⊥ = ⊥ := le_bot_iff.mp e.splits_bot.proj_le

lemma proj_eq (e : Event L) (h : x ≤ e.yes) : e.proj x = x := proj_follows_yes h

lemma proj_dead : e.proj x = ⊥ ↔ x ≤ e.no := by
  rw [← le_bot_iff, proj_le, bot_inf_eq,bot_sup_eq]

lemma cover (e : Event L) (x : L) : x ≤ e.proj x ⊔ eᶜ.proj x := by
  calc
    _ ≤ (e.proj x ⊔ e.no) ⊓ (x ⊔ e.yes) := by
      rw [proj_sup_no]; exact le_inf le_sup_left le_sup_left
    _ = _ := by
      rw [sup_inf_assoc_of_le _ (le_sup_of_le_right inf_le_right),inf_comm e.no]
      rfl

lemma pull_cap (h : e.Splits x) (k : e.Splits y) :
    (x ⊔ e.no) ⊓ y ≤ x ⊓ y ⊔ e.no := by
  refine (proj_le.mp (show e.proj ((x ⊔ e.no) ⊓ y) ≤ x ⊓ y from le_inf ?_
    ((e.proj_mono inf_le_right).trans k.proj_le))).trans (sup_le_sup inf_le_left le_rfl)
  calc
    _ ≤ e.proj (x ⊔ e.no) := e.proj_mono inf_le_left
    _ = e.proj x := by rw [proj_sup, proj_dead.mpr le_rfl, sup_bot_eq]
    _ ≤ x := h.proj_le

lemma splits_pile {x : I → L} (h : ∀ i, e.Splits (x i)) : e.Splits (pile x) :=
  pile_ind e.splits_bot (fun _ _ => Splits.sup) h

lemma splits_knot {x : I → L} (h : ∀ i, e.Splits (x i)) : e.Splits (knot x) :=
  knot_ind e.splits_top (fun _ _ => Splits.inf) h

lemma proj_pile (e : Event L) (x : I → L) :
    e.proj (pile x) = pile (fun i => e.proj (x i)) :=
  eq_of_forall_ge_iff fun _ => by rw [proj_le,pile_le,pile_le]; simp_rw [proj_le]

variable {f : I → Event L}

/-- Jointly commuting family. -/
def Net (f : I → Event L) : Prop := ∀ i j, (f i).Comm (f j)

namespace Net

variable (h : Net f)

omit [Finite I] [IsModularLattice L] in
include h in
lemma flip : Net (fun i => (f i)ᶜ) := fun i j => (h i j).compl_left.compl_right

omit [Finite I] [IsModularLattice L] in
lemma of_pair (p : Pairwise fun i j => (f i).Comm (f j)) : Net f := by
  intro i j
  by_cases e : i = j
  · rw [e]; exact comm_self _
  · exact p e

include h

omit [Finite I] in
private lemma cluster (s : Finset I) :
    ∃ g : Event L, g.yes = s.inf (fun i => (f i).yes) ∧ g.no = s.sup (fun i => (f i).no) ∧
      ∀ x, (∀ i, (f i).Splits x) → g.Splits x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⟨_,_,isCompl_top_bot⟩,rfl,rfl,fun _ _ => splits_yes le_top⟩
  | @insert i s _ ih =>
    obtain ⟨g,gy,gn,p⟩ := ih
    have c : (f i).Comm g := Comm.symm ⟨p _ (fun j => (h j i).1),p _ (fun j => (h j i).2)⟩
    rw [Finset.inf_insert, Finset.sup_insert, ← gy, ← gn]
    exact ⟨c.meet,rfl,rfl,fun x k => split_meet rfl rfl c (k i) (p _ k)⟩

private lemma create :
    ∃ g : Event L, g.yes = knot (fun i => (f i).yes) ∧ g.no = pile (fun i => (f i).no) ∧
      ∀ x, (∀ i, (f i).Splits x) → g.Splits x :=
  h.cluster _

/-- Event "all". -/
def whole : Event L where
  yes := knot (fun i => (f i).yes)
  no := pile (fun i => (f i).no)
  both := by
    obtain ⟨g,gk,gp,_⟩ := h.create
    rw [← gk, ← gp]
    exact g.both

lemma splits (k : ∀ i, (f i).Splits x) : h.whole.Splits x := by
  obtain ⟨g,gk,gp,p⟩ := h.create
  have e : g = h.whole := Event.ext gk gp
  rw [← e]; exact p _ k

lemma comm (k : ∀ i, (f i).Comm e) : h.whole.Comm e :=
  ⟨h.splits (fun i => (k i).1), h.splits (fun i => (k i).2)⟩

lemma disjoint : Disjoint (pile (fun i => (f i).yes)) (knot (fun i => (f i).no)) :=
  h.flip.whole.both.symm.disjoint

lemma pick (le : x ≤ pile (fun i => (f i).yes)) (ne : x ≠ ⊥) :
    ∃ i, (f i).proj x ≠ ⊥ := by
  by_contra! k
  exact ne (le_bot_iff.mp (h.disjoint le (le_knot.mpr fun i => proj_dead.mp (k i))))

/-- Prove X ≤ y by deciding every bit by projection.
Maintain invariant P. -/
lemma decide_le {P : L → Prop} (p : P x)
    (step : ∀ i u, P u → P ((f i).proj u) ∧ P ((f i)ᶜ.proj u))
    (leaf : ∀ u, P u → (∀ i, u ≤ (f i).yes ∨ u ≤ (f i).no) → u ≤ y) :
    x ≤ y := by
  classical
  suffices k : ∀ (s : Finset I) u, P u →
      (∀ i ∉ s, u ≤ (f i).yes ∨ u ≤ (f i).no) → u ≤ y by
    let := Fintype.ofFinite I
    exact k Finset.univ x p (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => intro u q d; exact leaf u q (fun i => d i (by simp))
  | @insert i s _ ih =>
    intro u q d
    have carry (e : Event L) (he : ∀ j, e.Comm (f j))
        (b : e.yes ≤ (f i).yes ∨ e.yes ≤ (f i).no)
        (p' : P (e.proj u)) : e.proj u ≤ y := by
      refine ih _ p' (fun j hj => ?_)
      by_cases m : j = i
      · rw [m]; exact b.imp (le_trans inf_le_right) (le_trans inf_le_right)
      exact (d j (by simpa [m])).imp
        (fun l => (e.proj_mono l).trans (he j).1.proj_le)
        (fun l => (e.proj_mono l).trans (he j).2.proj_le)
    exact ((f i).cover u).trans (sup_le
      (carry _ (h i) (.inl le_rfl) (step i u q).1)
      (carry _ (fun j => (h i j).compl_left) (.inr le_rfl) (step i u q).2))

/-- Union bound by distinct assignments. -/
lemma majority {J : Type} [Finite J]
    (dense : ∀ e : J ↪ I, x ≤ pile (fun j => (f (e j)).yes))
    (few : ∀ s : Finset I, s.card < Nat.card J →
      ∀ u : L, (∀ i ∉ s, u ≤ (f i).yes) → u ≤ y) : x ≤ y := by
  classical
  refine h.decide_le (P:=fun u => ∀ e : J ↪ I, u ≤ pile (fun j => (f (e j)).yes)) dense ?_ ?_
  · intro i u p
    exact ⟨fun e => ((f i).proj_mono (p e)).trans
      (splits_pile fun _ => (h i _).1).proj_le,
      fun e => ((f i)ᶜ.proj_mono (p e)).trans
      (splits_pile fun _ => (h i _).1.compl).proj_le⟩
  intro u p d
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let s := Finset.univ.filter fun i => u ≤ (f i).no
  rcases lt_or_ge s.card (Nat.card J) with l|l
  · exact few s l u (fun i n => (d i).resolve_right (by simpa [s] using n))
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe] at l
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le l
  let e := g.trans (Function.Embedding.subtype _)
  have t : Net (fun j => f (e j)) := fun _ _ => h _ _
  have b : u ≤ ⊥ := t.disjoint (p e) (le_knot.mpr fun j =>
    (Finset.mem_filter.mp (g j).property).2)
  exact b.trans bot_le

/-- Replace one slot by grading. -/
lemma update {i : I} {g : I → Event L} (same : ∀ j, j ≠ i → f j = g j)
    {e : Event L} {high : L} (grade : e.proj ((f i).yes ⊓ high) ≤ (g i).yes)
    (splits : ∀ j, j ≠ i → (f j).Splits high) (other : ∀ j, j ≠ i → e.Splits (f j).yes)
    (le : x ≤ pile (fun i => (f i).yes)) :
    e.proj (x ⊓ high) ≤ pile (fun i => (g i).yes) := by
  let J := {j // j ≠ i}
  have n : Net (fun j : J => f j) := fun _ _ => h _ _
  let a := n.flip.whole
  rw [pile_one _ i] at le ⊢
  calc
    _ ≤ e.proj (((f i).yes ⊔ a.no) ⊓ high) := e.proj_mono (inf_le_inf le le_rfl)
    _ ≤ e.proj ((f i).yes ⊓ high ⊔ a.no) :=
      e.proj_mono (pull_cap (n.flip.splits fun _ => (h _ i).1.compl)
        (n.flip.splits fun j => (splits _ j.property).compl))
    _ ≤ (g i).yes ⊔ a.no := by
      rw [proj_sup]
      exact sup_le_sup grade (splits_pile fun j : J => other _ j.property).proj_le
    _ ≤ _ := sup_le_sup le_rfl (pile_mono fun j => (congrArg yes (same _ j.property)).le)

end Net
end Event

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
