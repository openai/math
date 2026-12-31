module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Banks: direct sums of subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

variable {I : Type*} {C : Ac}

/-- A split injection of a sum into Y. -/
structure Banks (X : I → C) (Y : C) where
  put i : Mor (X i) Y
  pop i : Mor Y (X i)
  self i : put i ≫ₐ pop i = aid _
  diff {i j} : i ≠ j → put i ≫ₐ pop j = 0

namespace Banks

variable {X X' : I → C} {Y Y' : C} (b : Banks X Y)

def desc [Fintype I] (f : ∀ i, Mor (X i) Y') : Mor Y Y' := ∑ i, b.pop i ≫ₐ f i

theorem put_desc [Fintype I] (f : ∀ i, Mor (X i) Y') (i) :
    b.put i ≫ₐ b.desc f = f i := by
  rw [desc, Mor.seq_sum, Finset.sum_eq_single i]
  · rw [← Mor.seq_assoc, self, Mor.aid_seq]
  · intro j _ h
    rw [← Mor.seq_assoc, diff _ h.symm, Mor.zero_seq]
  · simp

variable [Abel C]

theorem monic (i) : (b.put i).Monic :=
  Mor.Monic.of_seq (by rw [self]; exact (IsoA.refl _).hom_monic) (g := b.pop i)

private theorem disj {i} (s : Finset I) (h : i ∉ s) (x : ∀ i, Sb (X i)) :
    (b.put i).push (x i) ⊓ s.sup (fun j => (b.put j).push (x j)) = ⊥ := by
  have h' : s.sup (fun j => (b.put j).push (x j)) ≤ (b.pop i).pull ⊥ :=
    Finset.sup_le fun j hj => by
      rw [← Mor.push_le_iff, ← Mor.seq_push, diff _ (ne_of_mem_of_not_mem hj h)]
      simp

  refine bot_unique ((inf_le_inf ((b.put i).push_le_range _) h').trans ?_)
  rw [inf_comm, ← Mor.push_pull, ← Mor.seq_pull, self]
  simp

variable [Fintype I]

/-- The direct sum operation on subobjects. -/
def cash (x : ∀ i, Sb (X i)) : Sb Y :=
  Finset.univ.sup fun i => (b.put i).push (x i)

theorem into (x : ∀ i, Sb (X i)) (i) : (b.put i).push (x i) ≤ b.cash x :=
  Finset.le_sup (f := fun i => (b.put i).push (x i)) (Finset.mem_univ i)

theorem cash_mono : Monotone b.cash :=
  fun _ y h => Finset.sup_le fun i _ =>
    ((b.put i).push_mono (h i)).trans (b.into y i)

theorem cash_sup (x y : ∀ i, Sb (X i)) :
    b.cash (fun i => x i ⊔ y i) = b.cash x ⊔ b.cash y := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_)
    (sup_le (b.cash_mono (fun _ => le_sup_left)) (b.cash_mono (fun _ => le_sup_right)))
  rw [Mor.push_sup]
  exact sup_le_sup (b.into x i) (b.into y i)

theorem cash_bot : b.cash (fun _ => ⊥) = ⊥ :=
  bot_unique (Finset.sup_le fun i _ => (b.put i).push_bot.le)

theorem push_cash (c : Banks X' Y') (f : Mor Y Y') (g : ∀ i, Mor (X i) (X' i))
    (h : ∀ i, b.put i ≫ₐ f = g i ≫ₐ c.put i) (x : ∀ i, Sb (X i)) :
    f.push (b.cash x) = c.cash (fun i => (g i).push (x i)) := by

  apply le_antisymm
  · rw [Mor.push_le_iff]
    apply Finset.sup_le
    intro i _
    rw [← Mor.push_le_iff, ← Mor.seq_push, h, Mor.seq_push]
    exact c.into (fun i => (g i).push (x i)) i
  · apply Finset.sup_le
    intro i _
    rw [← Mor.seq_push, ← h, Mor.seq_push]
    exact f.push_mono (b.into x i)

/-- A rule of induction under joins with disjoint terms. -/
theorem count (x : ∀ i, Sb (X i)) (r : I → ℝ)
    (P : Sb Y → ℝ → Prop) (nil : P ⊥ 0)
    (add : ∀ {u v a b}, u ⊓ v = ⊥ → P u a → P v b → P (u ⊔ v) (a + b))
    (one : ∀ i, P ((b.put i).push (x i)) (r i)) :
    P (b.cash x) (∑ i, r i) := by
  classical
  unfold cash
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact add (b.disj s h x) (one i) ih

variable [∀ i, Ranked (Sb (X i))] [Ranked (Sb Y)]

def Equal : Prop := ∀ x, rk (b.cash x) = ∑ i, rk (x i)

theorem equal (rk_bot : rk (⊥ : Sb Y) = 0) (hr : ∀ i x, rk ((b.put i).push x) = rk x) : b.Equal := by
  intro x
  refine b.count x _ (fun u a => rk u = a) rk_bot ?_ (fun i => hr i _)
  rintro u v _ _ h rfl rfl
  rw [← rk_sup_add_rk_inf, h, rk_bot, add_zero]

theorem Equal.gap {b : Banks X Y} (e : b.Equal) (x y : ∀ i, Sb (X i)) :
    gap (b.cash x) (b.cash y) = ∑ i, gap (x i) (y i) := by
  simp only [gap_eq, ← b.cash_sup, e _, Finset.sum_sub_distrib]

end Banks

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
