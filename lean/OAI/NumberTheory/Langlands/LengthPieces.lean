module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Length and pieces

Two useful partition formulas: along an exact sequence;
and for subobjects on independent summands.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C} {ι : Type*}

namespace Mor

lemma push_add_le_of {f g : Mor X Y} {S : Sb X} {T : Sb Y}
    (hf : f.push S ≤ T) (hg : g.push S ≤ T) : (f+g).push S ≤ T := by
  rintro _ ⟨x,hx,rfl⟩
  rw [add_apply]
  exact T.add_mem (hf ⟨x,hx,rfl⟩) (hg ⟨x,hx,rfl⟩)

lemma push_sum_le_of {s : Finset ι} {f : ι → Mor X Y} {S : Sb X} {T : Sb Y}
    (h : ∀ i ∈ s, (f i).push S ≤ T) :
    (∑ i ∈ s, f i).push S ≤ T := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact push_add_le_of (h _ (Finset.mem_insert_self ..))
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma push_nsmul_le (n : ℕ) (f : Mor X Y) (S) : (n • f).push S ≤ f.push S := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact push_add_le_of ih le_rfl

end Mor

namespace Length

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)

theorem sb_partition {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) (S : Sb Y) :
    ℓ.sb (f.pull S) + ℓ.sb (g.push S) = ℓ.sb S := by
  rw [add_comm, ← ℓ.sb_push_monic h.monic, Mor.push_pull, h.exact.range, ℓ.sb_push_add]

private theorem sb_split {f : Mor X Y} {g : Mor Y X} (h : f ≫ₐ g = aid _)
    (S : Sb X) {T : Sb Y} (ht : T ≤ g.pull ⊥) :
    ℓ.sb (f.push S ⊔ T) = ℓ.sb S + ℓ.sb T := by
  have hm : f.Monic := Mor.Monic.of_seq (g := g) (by rw [h, Mor.monic_iff_ker, Mor.ker_aid])
  have hb : f.push S ⊓ T = ⊥ := by
    refine le_bot_iff.mp ((inf_le_inf_left _ ht).trans ?_)
    rw [← Mor.push_inf_pull, ← Mor.seq_pull, h, Mor.aid_pull, inf_bot_eq, Mor.push_bot]
  have := ℓ.modular (f.push S) T
  rwa [hb, ℓ.sb_bot, add_zero, ℓ.sb_push_monic hm] at this

theorem sb_pieces {W : ι → C} (i : ∀ a, Mor (W a) Y) (p : ∀ a, Mor Y (W a))
    (diag : ∀ a, i a ≫ₐ p a = aid _)
    (off : ∀ a b, a ≠ b → i a ≫ₐ p b = 0)
    (s : Finset ι) (S : ∀ a, Sb (W a)) :
    ℓ.sb (s.sup fun a => (i a).push (S a)) = ∑ a ∈ s, ℓ.sb (S a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, sb_split ℓ (diag a), ih]
    refine Finset.sup_le fun b hb => ?_
    rw [← Mor.push_le_iff, ← Mor.seq_push, off b a (ne_of_mem_of_not_mem hb ha), Mor.zero_push]

end Length

end OAI.NumberTheory.Langlands
