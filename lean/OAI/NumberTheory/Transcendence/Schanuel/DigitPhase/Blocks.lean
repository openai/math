module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ChangeOfLabels

/-!
# Map across a split interval

To compare above (or below) two-step states, test just one diagonal block.
Temperatures here use [0,1], enough for digital Register and FullRegister.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState
open scoped Alphabet

namespace DigitPhase.Blocks

variable {ι : Type*} {B : ScaledFamily ι} [StateSpace.Facts]
  {X Y X₁ X₂ Y₁ Y₂ : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
  [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
  [∀ i, AddCommGroup (X₁ i)] [∀ i, Alphabet (X₁ i)]
  [∀ i, AddCommGroup (X₂ i)] [∀ i, Alphabet (X₂ i)]
  [∀ i, AddCommGroup (Y₁ i)] [∀ i, Alphabet (Y₁ i)]
  [∀ i, AddCommGroup (Y₂ i)] [∀ i, Alphabet (Y₂ i)]

local notation "cold" => anchor B _ 0
local notation "hot" => anchor B _ 1

section pack

variable {f : ∀ i, X₁ i × X₂ i → Y₁ i × Y₂ i}

theorem map_above_iff
    (hf : Map f (pack cold hot) (pack cold hot))
    {x : LimitState B X₁} {y : LimitState B Y₁}
    (hx : cold ≤ x) (hy : y ≤ hot) :
    Map f (pack x hot) (pack y hot) ↔ Map (fun i p => (f i (p,0)).1) x y := by
  rw [map_from_pack hf.quasi, map_to_pack, map_to_pack]
  rcases (map_from_pack hf.quasi).mp hf with ⟨h,k⟩
  rcases map_to_pack.mp h with ⟨_,h⟩
  rcases map_to_pack.mp k with ⟨k,l⟩
  exact ⟨fun a => a.1.1, fun a =>
    ⟨⟨a,h.mono_left hx⟩, map_of_bounds k.quasi le_rfl hy, l⟩⟩

theorem map_below_iff
    (hf : Map f (pack cold hot) (pack cold hot))
    {x : LimitState B X₂} {y : LimitState B Y₂}
    (hx : cold ≤ x) (hy : y ≤ hot) :
    Map f (pack cold x) (pack cold y) ↔ Map (fun i p => (f i (0,p)).2) x y := by
  rw [map_from_pack hf.quasi, map_to_pack, map_to_pack]
  rcases (map_from_pack hf.quasi).mp hf with ⟨h,k⟩
  rcases map_to_pack.mp h with ⟨l,h⟩
  rcases map_to_pack.mp k with ⟨k,_⟩
  exact ⟨fun a => a.2.2, fun a =>
    ⟨⟨l,h.anti_right hy⟩, map_of_bounds k.quasi hx le_rfl,a⟩⟩

end pack

theorem map_in_coordinates
    {e : ∀ i, X i ≃ X₁ i} {d : ∀ i, Y i ≃ Y₁ i}
    (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (f : ∀ i, X i → Y i) (x : LimitState B X) (y : LimitState B Y) :
    Map f x y ↔
      Map (fun i p => d i (f i ((e i).symm p))) (relabel e x) (relabel d y) := by
  rw [map_from_relabel he, map_to_relabel hd]
  simp only [Equiv.symm_apply_apply]

end DigitPhase.Blocks

end OAI.NumberTheory.Transcendence.Schanuel
