module

public import OAI.NumberTheory.Langlands.Stored.Active
public import Mathlib.Order.Filter.CountableInter

/-!
# Common tiny supports

Countably many conditions on the eventual tiny region can be combined
when the store is directed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open Filter

namespace Store

variable (S : Store)

theorem tiny_directed [DirectedStore S] {ι : Sort*} [Countable ι] (r : ι → S.Region)
    (hr : ∀ i, S.Tiny (r i)) : ∃ t, S.Tiny t ∧ ∀ i, r i ≤ t := by
  cases isEmpty_or_nonempty ι
  · exact ⟨⊥, S.tiny_bot, isEmptyElim⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat ι
    obtain ⟨t, ht, hu⟩ := DirectedStore.directed (S := S) (r ∘ f) (fun i => hr (f i))
    exact ⟨t, ht, hf.forall.mpr hu⟩

/-- Eventually for large tiny regions. -/
def tails : Filter S.Region where
  sets := {s | ∃ r, S.Tiny r ∧ ∀ t, S.Tiny t → r ≤ t → t ∈ s}
  univ_sets := ⟨⊥, S.tiny_bot, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨r, hr, h⟩ hst
    exact ⟨r, hr, fun t ht hrt => hst (h t ht hrt)⟩
  inter_sets := by
    rintro _ _ ⟨r, hr, h⟩ ⟨s, hs, g⟩
    exact ⟨_, hr.sup hs, fun t ht hle =>
      ⟨h t ht (le_sup_left.trans hle), g t ht (le_sup_right.trans hle)⟩⟩

theorem mem_tails (s) : s ∈ S.tails ↔ ∃ r, S.Tiny r ∧ ∀ t, S.Tiny t → r ≤ t → t ∈ s := Iff.rfl

instance : S.tails.NeBot := by
  constructor
  rw [Ne, ← empty_mem_iff_bot]
  rintro ⟨r, hr, h⟩
  exact h r hr le_rfl

instance [DirectedStore S] : CountableInterFilter S.tails where
  countable_sInter_mem T hT h := by
    choose r hr hrt using fun i : T => (S.mem_tails i).mp (h i i.property)
    have := hT.to_subtype
    obtain ⟨t, ht, hu⟩ := S.tiny_directed r hr
    exact ⟨t, ht, fun b hb htb a ha => hrt ⟨a, ha⟩ b hb ((hu _).trans htb)⟩

theorem eventually_tiny : ∀ᶠ r in S.tails, S.Tiny r :=
  ⟨⊥, S.tiny_bot, fun _ ht _ => ht⟩

variable {S}

theorem Tiny.eventually_le {r : S.Region} (hr : S.Tiny r) : ∀ᶠ t in S.tails, r ≤ t :=
  ⟨r, hr, fun _ _ h => h⟩

end Store

theorem Storage.eventually_supports {S : Store} {α : Type*} (A : Storage S α) (x : α) :
    ∀ᶠ r in S.tails, A.Supports r x := by
  obtain ⟨_, ht, h⟩ := A.exists_tiny x
  exact ht.eventually_le.mono fun _ => h.mono

theorem Stored.eventually_supports {S : Store} {N C : Ac} [Tensor N] {F : AF N C} {A : Active F}
    (D : Stored S A) {X Y} (f : Mor (F X) (F Y)) : ∀ᶠ r in S.tails, D.Supports r f :=
  (D.storage X Y).eventually_supports f

end OAI.NumberTheory.Langlands
