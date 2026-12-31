module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.CountableInter
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Filter of batteries

Organizes requests of the form "after tensoring with some spectator of mass one".
An eventual property holds for all sufficiently divisible spectators of mass one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter

variable {A : Ac} [Tensor A]

/-- B contains W as tensor factor (up to isomorphism). -/
def FitsIn (W B : A) : Prop := ∃ X, Nonempty (IsoA (W ⊗ₒ X) B)

namespace FitsIn

theorem refl (W : A) : FitsIn W W := ⟨_, ⟨tRUnit W⟩⟩

theorem trans {W V B : A} (h : FitsIn W V) (h' : FitsIn V B) : FitsIn W B := by
  obtain ⟨X, ⟨i⟩⟩ := h
  obtain ⟨Y, ⟨j⟩⟩ := h'
  exact ⟨_, ⟨(tAssoc W X Y).symm.trans ((i.tensor (.refl Y)).trans j)⟩⟩

theorem left (X Y : A) : FitsIn X (X ⊗ₒ Y) := ⟨Y, ⟨.refl _⟩⟩

theorem right (X Y : A) : FitsIn Y (X ⊗ₒ Y) := ⟨X, ⟨tBraid Y X⟩⟩

end FitsIn

/-- Eventually divisible by every mass-one battery; eventually of mass one. -/
def batteryFilter (r : A → ℝ) : Filter A :=
  (⨅ W : {B // r B = 1}, 𝓟 {B | FitsIn W.val B}) ⊓ 𝓟 {B | r B = 1}

namespace batteryFilter

variable {r : A → ℝ}

theorem mass (r : A → ℝ) : ∀ᶠ B in batteryFilter r, r B = 1 :=
  mem_inf_of_right (mem_principal_self _)

theorem fits {W : A} (hW : r W = 1) : ∀ᶠ B in batteryFilter r, FitsIn W B :=
  mem_inf_of_left (mem_iInf_of_mem ⟨W, hW⟩ (mem_principal_self _))

variable (ho : r (tUnit A) = 1) (hm : ∀ X Y, r (X ⊗ₒ Y) = r X * r Y)
include ho hm

theorem mem_iff {s : Set A} : s ∈ batteryFilter r ↔
    ∃ W, r W = 1 ∧ ∀ B, FitsIn W B → r B = 1 → B ∈ s := by
  have : Nonempty {B // r B = 1} := ⟨⟨_, ho⟩⟩
  rw [batteryFilter, mem_inf_principal, mem_iInf_of_directed]
  · rw [Subtype.exists]
    simp only [mem_principal, exists_prop]
    rfl
  · rintro ⟨U, hu⟩ ⟨V, hv⟩
    exact ⟨⟨U ⊗ₒ V, by rw [hm, hu, hv, mul_one]⟩,
      principal_mono.mpr (fun _ => (FitsIn.left U V).trans),
      principal_mono.mpr (fun _ => (FitsIn.right U V).trans)⟩

theorem neBot : (batteryFilter r).NeBot := by
  refine neBot_iff.mpr fun h => ?_
  have hempty : ∅ ∈ batteryFilter r := by rw [h]; exact mem_bot
  obtain ⟨W, hW, he⟩ := (mem_iff ho hm).mp hempty
  exact he W (FitsIn.refl W) hW


theorem countable (h : ∀ W : ℕ → A, (∀ n, r (W n) = 1) →
    ∃ B, r B = 1 ∧ ∀ n, FitsIn (W n) B) :
    CountableInterFilter (batteryFilter r) := by
  refine ⟨fun S hc hs => ?_⟩
  rcases Set.eq_empty_or_nonempty S with rfl | hne
  · simp
  obtain ⟨s, rfl⟩ := hc.exists_eq_range hne
  choose W hm' hw using fun n => (mem_iff ho hm).mp (hs _ (Set.mem_range_self n))
  obtain ⟨B, hB, hb⟩ := h W hm'
  refine (mem_iff ho hm).mpr ⟨B, hB, fun V hV hv => ?_⟩
  rw [Set.sInter_range]
  exact Set.mem_iInter.mpr fun n => hw n V ((hb n).trans hV) hv

end batteryFilter
end OAI.NumberTheory.Langlands
