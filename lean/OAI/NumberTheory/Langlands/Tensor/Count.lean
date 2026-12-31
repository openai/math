module

public import OAI.NumberTheory.Langlands.Tensor.Format.Hist
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Counting sectors

Polynomial bound via whole-word histogram.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Polynomial bound for the number of values on words, by permutation invariance. -/
theorem card_range_perm_le {ι α β : Type*} [Finite ι] [Finite α]
    (f : (ι → α) → β) (h : ∀ j (e : Equiv.Perm ι), f (j ∘ e) = f j) :
    Nat.card (Set.range f) ≤ (Nat.card ι + 1) ^ Nat.card α := by
  let j := Set.rangeSplitting f
  let g : Set.range f → α → Fin (Nat.card ι + 1) := fun x a =>
    ⟨Nat.card {i // j x i = a}, Nat.lt_succ_of_le
        (Nat.card_le_card_of_injective _ Subtype.val_injective)⟩
  have hg : Function.Injective g := by
    intro x y hxy
    let e (a : α) : {i // j x i = a} ≃ {i // j y i = a} :=
      (Finite.equivFinOfCardEq (congrArg Fin.val (congrFun hxy a))).trans (Finite.equivFin _).symm
    apply Subtype.ext
    rw [← Set.apply_rangeSplitting, ← Set.apply_rangeSplitting f y]
    have ee : j y ∘ (Equiv.ofFiberEquiv e) = j x :=
      funext (Equiv.ofFiberEquiv_map e)
    change f (j x) = f (j y)
    rw [← ee, h]
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective g hg

theorem Format.card_sector_le {X α : Type} (A : Format X α) (ι : Type)
    [Finite ι] [Finite α] :
    Nat.card (Set.range (A.sector (ι := ι))) ≤ (Nat.card ι + 1) ^ Nat.card α :=
  card_range_perm_le _ fun _ e =>
    Format.sector_eq (fun x => ⟨e, fun _ => A.eqAt_refl x _⟩)

end OAI.NumberTheory.Langlands.Tensor
