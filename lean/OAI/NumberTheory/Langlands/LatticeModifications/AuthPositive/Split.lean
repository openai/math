module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic

/-!
# Subdivision

A characterization of the entire subdivision structure, using all contributions.
See `Splits`, `transfer`, and in particular the direct sum decomposition
(`column`, `split`, `orthogonal`, `total`).
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive

open scoped Ac

variable {M : Type*} [GeneralizedBooleanAlgebra M]
  {C : Ac} {V : C} {T : M → C}

structure Splits (β : ∀ a, M → Mor V (T a)) : Prop where
  add (a) : Mask.Add (β a)
  supp (a c) : β a (c ⊓ a) = β a c
  ext {a b} {f g : Mor (T a) (T b)} : (∀ c, β a c ≫ₐ f = β a c ≫ₐ g) → f = g
  connects (a b) : ∃ t : Mor (T a) (T b), ∀ c, β a c ≫ₐ t = β b (c ⊓ a)

/-- Transfer through common portion. In particular, projection or inclusion. -/
def transfer (β : ∀ a, M → Mor V (T a)) (a b : M) : Mor (T a) (T b) :=
  Mor.extendFamily (β a) (fun c => β b (c ⊓ a))

namespace Splits

variable {β : ∀ a, M → Mor V (T a)} (h : Splits β) {a b c : M}
include h

theorem send (a b c) : β a c ≫ₐ transfer β a b = β b (c ⊓ a) :=
  Classical.epsilon_spec (h.connects a b) c

theorem project (le : a ≤ b) (c) : β b c ≫ₐ transfer β b a = β a c := by
  rw [h.send, ← h.supp a (_ ⊓ b), inf_assoc, inf_of_le_right le, h.supp]

theorem column (le : a ≤ b) : β b b ≫ₐ transfer β b a = β a a := by
  rw [h.project le, ← h.supp a b, inf_of_le_right le]

theorem split (le : a ≤ b) : transfer β a b ≫ₐ transfer β b a = aid _ := by
  apply h.ext
  intro i
  rw [← Mor.seq_assoc, h.send, h.project le, h.supp, Mor.seq_aid]

theorem orthogonal (d : Disjoint a c) (b) :
    transfer β a b ≫ₐ transfer β b c = 0 := by
  apply h.ext
  intro i
  rw [← Mor.seq_assoc, h.send, h.send, ← h.supp c (_ ⊓ b),
    (d.mono_left (inf_le_left.trans inf_le_right)).eq_bot, (h.add c).bot, Mor.seq_zero]

theorem total (p : Finpartition a) :
    ∑ x ∈ p.parts, (transfer β a x ≫ₐ transfer β x a) = aid _ := by
  apply h.ext
  intro i
  rw [Mor.seq_aid, Mor.seq_sum]
  calc
    _ = ∑ x ∈ p.parts, β a (i ⊓ x) := Finset.sum_congr rfl fun x hx => by
      rw [← Mor.seq_assoc, h.project (p.le hx), h.send]
    _ = _ := (((h.add a).inf i).sum_parts p).trans (h.supp a i)

end Splits

theorem splits [Abel C] [Measured C] [LengthComplete C]
    {K : M → Sb V} {m : M → ℝ} {β : ∀ a, M → Mor V (T a)}
    (h : ∀ a, Assembly a K m (β a)) : Splits β where
  add a := (h a).add
  supp a c := by rw [inf_comm, (h a).supp]
  ext := (h _).ext
  connects a b := by
    have g := (h a).extend ((h b).cut (h b).anti a _ inf_le_right)
    exact ⟨_, fun c => (g c).trans (congrArg (β b) (inf_comm ..))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AuthPositive
