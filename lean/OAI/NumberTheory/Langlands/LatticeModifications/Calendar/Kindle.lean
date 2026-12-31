module

public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Lithe
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Wick

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Trimmed firewood

The calendar has later (coarse) drawers with usable width and markers.
They remain after **countably** many inventories.
No width budget required on these *previous* uses!
They can even be of mixed roles/lanes.
The result is on a given leading lane.

Alongside:
* `Enamel` lemmas: physical days (fine stripes) ample capacity.
* `Touch.Budget.usage_cover`: common budget under countably many uses.
* Other refill lemmas for missions with extra auxiliary specs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calendar

open Supply Filter
open scoped Topology

open Touchdown

variable {I : Type} (U : UFrame I) (K : I → Kit) (F : Face)
  (l : I → Lane) (r : I → Set ℕ)

abbrev heap (l : I → Lane) (b j : I → ℕ) (i) :=
  (l i).cell (b i) (j i)
abbrev signal (b j : I → ℕ) (i) := (l i).marker F (b i) (j i)
abbrev kindler (b j : I → ℕ) (i) := (signal F l b j i).word

/-- Trimmed usage in a single drawer. The *whole* drawer does
not obey the absolute budget; it is inventory, every affordable
regular subinventory has eligibility (with face rule). -/
structure Kindles (b j : I → ℕ) (A : I → Tokens) : Prop where
  sub : ∀ᶠ i in U.f, A i ⊆ heap l b j i
  usage : Usage U K F r A
  budget : Budget U l A

open Finset in
theorem wick_mini {l : Lane} {b j} : Wick.pool (mini l b j) := by
  intro t e
  simp only [mini,Lane.makeCell,mem_union,mem_biUnion,mem_image,mem_range] at e
  rcases e with (⟨_,_,_,_,rfl⟩ | ⟨_,_,_,h,rfl⟩) | ⟨_,_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩
  · right; exact fun _ e => by cases e
  · left; exact decide_eq_true (h.trans_le (Wick.base l.n))
  · right; exact fun _ e => by cases e
  · right; exact fun _ e => by cases e

theorem wick_saves {l : Lane} {A} (s : Saves l A) : Wick.pool A :=
  let ⟨_,_,_,_,p⟩ := s
  wick_mini.mono p

structure Wood (b j : I → ℕ) : Prop where
  drawer : Drawer U K F l r b j
  marker : Kindles U K F l r b j (kindler F l b j)
  feed {A} :
    (∀ᶠ i in U.f, A i ⊆ heap l b j i ∧ (A i).Regular ∧ (A i).Fits F) →
    Tendsto (fun i => fee (A i) / pot (l i)) U.f (𝓝 0) →
      Kindles U K F l r b j A
  signed {y} : Wallet U F l y →
    ∃ A, Kindles U K F l r b j A ∧ ∀ᶠ i in U.f,
      Wick.pool (A i) ∧ (A i).Unmarked ∧ (A i).width = y i ∧
      (K i).Before (A i) (kindler F l b j i)
  plain {y} : Wallet U F l y → (∀ᶠ i in U.f, 0 ≤ y i) →
    ∃ A, Kindles U K F l r b j A ∧ ∀ᶠ i in U.f,
      (A i).Steps ∧ (A i).width = y i ∧
      (K i).Before (A i) (kindler F l b j i)

variable {U K F l r} {b j : I → ℕ}

theorem wood_drawer (g : Growing U l) (e : Lithe U l)
    (d : Drawer U K F l r b j) :
    Wood U K F l r b j := by
  have easy {A} (w : Usage U K F r A)
      (v : ∀ᶠ i in U.f, A i ⊆ mini (l i) (b i) (j i)) :
      Kindles U K F l r b j A :=
    ⟨v.mono (fun _ h => h.trans mini_sub),w,(budget_mini g e d).mono v⟩
  refine ⟨d,easy (d.marker g).1 (marker_mini d g),?_,?_,?_⟩
  · intro A h t
    have k := h.mono fun _ v => v.1
    exact ⟨k,d.usage k (h.mono fun _ v => v.2.2) (h.mono fun _ v => v.2.1),
      ⟨by
        filter_upwards [k,d.batch.le,d.role.le] with i k v w
        exact k.trans (Lane.cell_subset v w),t⟩⟩
  · intro y w
    obtain ⟨u,h⟩ := load_spec d w
    refine ⟨_,easy u (h.mono fun _ v => v.1),?_⟩
    filter_upwards [h] with i v
    exact ⟨wick_mini.mono v.1,v.2.1,v.2.2,Lane.unmarked_before (v.1.trans mini_sub) v.2.1 _ _ 0⟩
  · intro y w p
    obtain ⟨u,h⟩ := d.bar (Wallet.const g F.supports_zero) w (.of_forall fun _ => le_rfl) p
    refine ⟨_,easy u (bar_mini _ _ _ w),?_⟩
    filter_upwards [h] with i v
    exact ⟨Lane.bar_steps,v.2.trans (sub_zero _),
      Lane.unmarked_before v.1 (Lane.bar_steps).unmarked _ _ 0⟩

theorem kindle (g : Leading U K F l) (e : Lithe U l)
    (p : HasRole U r) (pumps : Inflating U K)
    {A : ℕ → I → Tokens}
    (inv : ∀ k, ∀ᶠ i in U.f, A k i ⊆ (K i).tokens)
    (s : ∀ k, BatchSpare U (A k)) :
    ∃ b j : I → ℕ, ∀ m : ℕ,
      let b' i := b i + m
      Wood U K F l r b' j ∧
      ∀ k, ∀ᶠ i in U.f,
        (A k i).nextBatch ≤ b' i ∧ (K i).Before (A k i) (heap l b' j i) := by
  obtain ⟨j,q,y⟩ := p.supply g.1
  obtain ⟨C,a,v,sub⟩ := pumps.buffered_cover inv s
  refine ⟨fun i => (C i).nextBatch,j,?_⟩
  intro m b
  have h : Pocket U l b :=
    (g.nextBatch a (.of_forall v)).add_const g.1 _
  refine ⟨wood_drawer g.1 e (g.drawer h q y),fun k => ?_⟩
  have after : ∀ᶠ i in U.f, (A k i).nextBatch ≤ b i :=
    (sub k).mono fun _ v => (Tokens.nextBatch_mono v).trans (Nat.le_add_right ..)
  exact after.and (g.later (inv k) (after.and h.le) q.le)

end OAI.NumberTheory.Langlands.LatticeModifications.Calendar
