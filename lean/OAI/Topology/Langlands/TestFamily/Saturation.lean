module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Prod
import Mathlib.Order.Zorn

/-!
# Saturation under countable tests

A family of structures has relations (`see`) on a countable tuple
plus one more entry. We want a distinguished subset such that tests in
the last entry with parameters from this set can be reflected back:
even simultaneous arbitrary conjunctions, tested after
relation-preserving maps into other family members.

We achieve this from an ultralimit closure axiom, allowing that in
order to take a limit of points we need a bound (`fit`). The maps
must also preserve these bounds.

The structures in the family need not form a small set;
we only need a small set of bounds and tests.

Method: names are witness nodes at roots of well-founded request trees.
By Zorn choose a maximal implementable set of names closed under
dependencies. Pass to the target of a map and take a new witness;
it can be joined to any tuple of existing names by a request node
listing all tests it satisfies. By maximality the node is already
implemented. This gives reflection.
-/

@[expose] public section
noncomputable section

namespace OAI.Topology.Langlands

open Filter

/-- Data for saturation. -/
structure TestFamily (J : Type*) where
  X : J → Type
  Test : Type
  Tag : Type
  see (j : J) : Test → (ℕ → X j) → X j → Prop
  fit (j : J) : Tag → X j → Prop

namespace TestFamily

variable {J : Type*} (F : TestFamily J) {j k l : J}

structure Preserves (f : F.X j → F.X k) : Prop where
  fit t x : F.fit j t x → F.fit k t (f x)
  see p x y : F.see j p x y → F.see k p (fun i => f (x i)) (f y)

def Reflects (j : J) (s : Set (F.X j)) : Prop :=
  ∀ {k} (f : F.X j → F.X k), F.Preserves f →
    ∀ (x : ℕ → F.X j), (∀ i, x i ∈ s) →
    ∀ y : F.X k, ∃ z ∈ s, ∀ p, F.see k p (fun i => f (x i)) y → F.see j p x z

theorem preserves_id (j : J) : F.Preserves (id : F.X j → F.X j) :=
  ⟨fun _ _ => id, fun _ _ _ => id⟩

variable {F} in
theorem Preserves.comp {f : F.X j → F.X k} {g : F.X k → F.X l}
    (hg : F.Preserves g) (hf : F.Preserves f) :
    F.Preserves (g ∘ f) :=
  ⟨fun _ _ h => hg.fit _ _ (hf.fit _ _ h),
   fun _ _ _ h => hg.see _ _ _ (hf.see _ _ _ h)⟩

variable {F} in
theorem Reflects.image {s : Set (F.X j)} (hs : F.Reflects j s)
    {f : F.X j → F.X k} (hf : F.Preserves f) : F.Reflects k (f '' s) := by
  intro l g hg x hx y
  choose w hw he using hx
  obtain ⟨z, hz, h⟩ := hs _ (hg.comp hf) w hw y
  have he' : x = fun i => f (w i) := funext fun i => (he i).symm
  subst x
  exact ⟨_, ⟨z, hz, rfl⟩, fun p hp => hf.see _ _ _ (h p hp)⟩

structure Compact : Prop where
  start : Nonempty F.Tag ∧ ∃ j, ∀ t, ∃ x, F.fit j t x
  covers j x : ∃ t, F.fit j t x
  /-- For bounded points, ultralimit with same bound; each eventual test passes. -/
  lim {I : Type} (u : Ultrafilter I) (hu : ∃ d : I → ℕ, Tendsto d u atTop)
    (js : I → J) {A : Type} (t : A → F.Tag) (x : ∀ i, A → F.X (js i))
    (hx : ∀ i a, F.fit (js i) (t a) (x i a)) :
    ∃ (j : J) (y : A → F.X j), (∀ a, F.fit j (t a) (y a)) ∧
      ∀ p (a : ℕ → A) b,
        (∀ᶠ i in u, F.see (js i) p (fun n => x i (a n)) (x i b)) →
        F.see j p (fun n => y (a n)) (y b)

private inductive Slot
| base (t : F.Tag)
| node (t : F.Tag) (p : Set F.Test) (a : ℕ → Slot)

variable {F}

private def Slot.tag : F.Slot → F.Tag
| .base t | .node t _ _ => t

private structure Works (s : Set F.Slot) : Prop where
  sub {t p a} (h : Slot.node t p a ∈ s) (n : ℕ) : a n ∈ s
  run : ∃ (j : J) (x : F.Slot → F.X j), (∀ b, F.fit j b.tag (x b)) ∧
    ∀ t p a, Slot.node t p a ∈ s →
      ∀ q ∈ p, F.see j q (fun n => x (a n)) (x (.node t p a))

private theorem union_works (hK : F.Compact) (c : Set (Set F.Slot))
    (hc : ∀ s ∈ c, Works s) (hd : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    Works (⋃₀ c) where
  sub h n := by
    obtain ⟨s, hs, hs'⟩ := h
    exact ⟨s, hs, (hc s hs).sub hs' n⟩
  run := by
    let : Nonempty c := hne.to_subtype
    have : IsDirectedOrder c := by
      constructor
      intro x y
      obtain ⟨z, hz, h⟩ := hd.directedOn x x.2 y y.2
      exact ⟨⟨z, hz⟩, h⟩
    let l := (atTop : Filter c) ×ˢ (atTop : Filter ℕ)
    let u := Ultrafilter.of l
    choose j x hx hx' using fun i : c × ℕ => (hc _ i.1.2).run
    obtain ⟨j, y, hy, hl⟩ := hK.lim u
      ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le l)⟩ j Slot.tag x hx
    refine ⟨j, y, hy, ?_⟩
    rintro t p a ⟨s, hs, h⟩ q hq
    apply hl
    have hu : ∀ᶠ i : c × ℕ in u, (⟨s, hs⟩ : c) ≤ i.1 :=
      (tendsto_fst.mono_left (Ultrafilter.of_le l)).eventually (eventually_ge_atTop _)
    exact hu.mono fun i hi => hx' i _ _ _ (hi h) q hq

theorem Compact.exists_reflects (hK : F.Compact) :
    ∃ j s, F.Reflects j s ∧ s.Nonempty := by
  classical
  obtain ⟨⟨t⟩, j, h⟩ := hK.start
  have h₀ : Works ({.base t} : Set F.Slot) := by
    choose x hx using h
    refine ⟨?_, j, (fun b => x b.tag), fun b => hx _, ?_⟩ <;> rintro _ _ _ ⟨⟩
  obtain ⟨s, hsub, hs, hm⟩ := zorn_subset_nonempty {s : Set F.Slot | Works s}
    (fun c hc hd hne => ⟨_, union_works hK c (fun _ h => hc h) hd hne,
      fun _ hs => Set.subset_sUnion_of_mem hs⟩) _ h₀
  change Works s at hs
  have hne := (Set.singleton_nonempty _).mono hsub
  obtain ⟨j, x, hx, run⟩ := hs.run
  refine ⟨j, x '' s, ?_, hne.image _⟩
  intro k f hf v hv y
  choose a ha he using hv
  have hv' : v = fun n => x (a n) := (funext he).symm
  subst v
  obtain ⟨t, ht⟩ := hK.covers k y
  let p := {q | F.see k q (fun n => f (x (a n))) y}
  let b : F.Slot := .node t p a
  suffices hb : b ∈ s from
    ⟨x b, ⟨b, hb, rfl⟩, run t p a hb⟩
  by_contra hb
  suffices h' : Works (insert b s) from hb
    (hm h' (Set.subset_insert b s) (Set.mem_insert _ _))
  let z : F.Slot → F.X k := fun d => if d = b then y else f (x d)
  have old {d} (hd : d ∈ s) : z d = f (x d) :=
    ite_eq_right fun (e : d = b) => hb (e ▸ hd)
  refine ⟨?_, k, z, ?_, ?_⟩
  · rintro _ _ _ (e | hin) n
    · obtain ⟨h₁, h₂, h₃⟩ := Slot.node.inj e
      rw [h₃]
      exact .inr (ha n)
    · exact .inr (hs.sub hin n)
  · intro d
    unfold z
    split
    · subst d; exact ht
    · exact hf.fit _ _ (hx d)
  · rintro t' p' a' (e | hin) q hq
    · obtain ⟨h₁, h₂, h₃⟩ := Slot.node.inj e
      subst t' p' a'
      have ctx : (fun n => z (a n)) = _ := funext fun n => old (ha n)
      rw [ctx, show z b = y from ite_eq_left rfl]
      exact hq
    · have ctx : (fun n => z (a' n)) = _ := funext fun n => old (hs.sub hin n)
      rw [ctx, old hin]
      exact hf.see _ _ _ (run _ _ _ hin q hq)

end TestFamily
end OAI.Topology.Langlands
