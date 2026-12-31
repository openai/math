module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Regular masks, their partitions, and finite additivity

A *mask* algebra in Paper 04 (and Paper 05) is often a generalized Boolean algebra of
relatively compact subsets with null boundary. Here we work on abstract generalized
Boolean algebras. The filter of subdivisions of `Ω` is just `Filter.atBot` on
`Finpartition Ω`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Mask

open Filter

variable {M G : Type*} [GeneralizedBooleanAlgebra M] [AddCommMonoid G]

/-- Finite additivity. -/
structure Add (f : M → G) : Prop where
  bot : f ⊥ = 0
  add ⦃x y : M⦄ : Disjoint x y → f (x ⊔ y) = f x + f y

variable {Ω : M}

/-- A mask decision is made by the partition. -/
def Decides (p : Finpartition Ω) (a : M) : Prop :=
  ∀ x ∈ p.parts, x ≤ a ∨ Disjoint x a

instance : IsCodirectedOrder (Finpartition Ω) := by
  classical exact inferInstance

variable {p q : Finpartition Ω} {a : M}

theorem Decides.mono (hq : Decides q a) (hp : p ≤ q) : Decides p a := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hp hx
  exact (hq y hy).imp hxy.trans (Disjoint.mono_left hxy)

theorem eventually_decides (Ω a : M) : ∀ᶠ p : Finpartition Ω in atBot, Decides p a := by
  classical
  let p : Finpartition (Ω ⊓ a) := Classical.ofNonempty
  refine eventually_atBot.mpr ⟨p.extendOfLE inf_le_left, fun _ h ↦ Decides.mono ?_ h⟩
  intro x hx
  rcases p.mem_parts_or_eq_sdiff_of_mem_extendOfLE _ hx with hx | rfl
  · exact Or.inl ((p.le hx).trans inf_le_right)
  · rw [sdiff_inf_self_left]
    exact Or.inr (le_sdiff.mp le_rfl).2

open Classical in
theorem decides_part (ha : a ∈ p.parts) : Decides p a :=
  fun x hx ↦ if h : x = a then Or.inl h.le else Or.inr (p.disjoint hx ha h)

namespace Add

variable {f : M → G} (hf : Add f)
include hf

theorem comp {H : Type*} [AddCommMonoid H] (g : G →+ H) : Add (fun x ↦ g (f x)) :=
  ⟨by rw [hf.bot, map_zero], fun _ _ h ↦ by rw [hf.add h, map_add]⟩

theorem inf (a : M) : Add (fun x ↦ f (a ⊓ x)) :=
  ⟨by rw [inf_bot_eq, hf.bot], fun _ _ h ↦
    by rw [inf_sup_left, hf.add ((h.mono_left inf_le_right).mono_right inf_le_right)]⟩

theorem sum {ι : Type*} {s : Finset ι} {x : ι → M} (hx : (s : Set ι).PairwiseDisjoint x) :
    ∑ i ∈ s, f (x i) = f (s.sup x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty, hf.bot]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sup_insert, hf.add]
      · rw [ih (fun _ hj _ hk ↦ hx (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk))]
      · exact Finset.disjoint_sup_right.mpr fun j hj ↦
          hx (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e ↦ hi (e ▸ hj))

theorem sum_parts (p : Finpartition Ω) : ∑ x ∈ p.parts, f x = f Ω :=
  (hf.sum p.disjoint).trans (congrArg f p.sup_parts)

theorem sum_filter [DecidablePred (· ≤ a)] (hp : Decides p a) :
    ∑ x ∈ p.parts with x ≤ a, f x = f (Ω ⊓ a) := by
  rw [Finset.sum_filter, inf_comm, ← (hf.inf a).sum_parts p]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  split
  · rename_i h
    rw [inf_of_le_right h]
  · rename_i h
    rw [((hp x hx).resolve_left h).symm.eq_bot, hf.bot]

theorem split (a b : M) : f a = f (a \ b) + f (a ⊓ b) :=
  ((congrArg f (sup_sdiff_inf a b)).symm).trans
    (hf.add ((le_sdiff.mp le_rfl).2.mono_right inf_le_right))

end Add
end OAI.NumberTheory.Langlands.Mask
