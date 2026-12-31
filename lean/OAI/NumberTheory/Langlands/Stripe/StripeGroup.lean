module

public import OAI.NumberTheory.Langlands.Stripe

/-!
# Row kernels and column subgroups
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Stripe

variable {ι R : Type} [Fintype ι] [CommRing R] (κ : Type)

theorem rowKer_zero : rowKer κ (0 : ι → R) = ⊤ :=
  top_unique (fun _ _ _ ↦ zero_dotProduct _)

theorem rowKer_le_smul (r : ι → R) (a : R) :
    rowKer κ r ≤ rowKer κ (a • r) := by
  intro v h i
  rw [smul_dotProduct, h i, smul_zero]

theorem rowKer_inf_le_add (r s : ι → R) :
    rowKer κ r ⊓ rowKer κ s ≤ rowKer κ (r + s) := by
  intro v h i
  rw [add_dotProduct, h.1 i, h.2 i, add_zero]

def rowHom (r : ι → R) : (κ → ι → R) →+ (κ → R) where
  toFun v i := r ⬝ᵥ v i
  map_zero' := funext fun _ ↦ dotProduct_zero _
  map_add' _ _ := funext fun _ ↦ dotProduct_add ..

theorem rowKer_eq (r : ι → R) : rowKer κ r = (rowHom κ r).ker :=
  SetLike.ext fun _ ↦ funext_iff.symm

theorem index_rowKer_le [Finite κ] [Finite R] (r : ι → R) :
    (rowKer κ r).index ≤ Nat.card (κ → R) := by
  rw [rowKer_eq, AddSubgroup.index_ker]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

omit [Fintype ι]

theorem colSpan_zero : colSpan κ (0 : ι → R) = ⊥ := by
  refine bot_unique fun v h ↦ AddSubgroup.mem_bot.mpr (funext fun i ↦ ?_)
  simpa using h i

theorem colSpan_smul_le (r : ι → R) (a : R) :
    colSpan κ (a • r) ≤ colSpan κ r := by
  intro v h i
  obtain ⟨b, hb⟩ := h i
  exact ⟨b * a, by rw [hb, mul_smul]⟩

theorem colSpan_add_le (r s : ι → R) :
    colSpan κ (r + s) ≤ colSpan κ r ⊔ colSpan κ s := by
  intro v h
  choose a ha using h
  rw [AddSubgroup.mem_sup]
  exact ⟨fun i ↦ a i • r, fun i ↦ ⟨_, rfl⟩, fun i ↦ a i • s, fun i ↦ ⟨_, rfl⟩,
    funext fun i ↦ ((ha i).trans (smul_add ..)).symm⟩

theorem card_colSpan_le [Finite κ] [Finite R] (c : ι → R) :
    Nat.card (colSpan κ c) ≤ Nat.card (κ → R) := by
  refine Nat.card_le_card_of_surjective (fun a ↦ ⟨fun i ↦ a i • c, fun i ↦ ⟨_, rfl⟩⟩)
    (fun ⟨v, h⟩ ↦ ?_)
  choose a ha using (fun i ↦ h i)
  exact ⟨a, Subtype.ext (funext ha).symm⟩

end OAI.NumberTheory.Langlands.Stripe
