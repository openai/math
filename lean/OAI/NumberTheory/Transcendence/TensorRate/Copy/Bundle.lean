module

public import OAI.NumberTheory.Transcendence.Tensor.Price

/-!
# Bundle formats

Families of shared labels. Adapted from `Tensor.Wires` and
`Tensor.Flat.Target`: arbitrary sites; flexible indexing/arity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open scoped Classical

/--
A finite family of shared labels. Label `j` on alphabet `A j` has
one port for each `i : P j`, at site `loc j i`. This includes labels
given by finite nonempty site sets and positive-integer sizes
(take the subtype of the site set for the port type, `Fin` for the
alphabet). Even repeats (several ports at the same location) are allowed.
-/
structure Bundle (S : Type) where
  J : Type
  P : J → Type
  A : J → Type
  loc : ∀ j, P j → S
  [finJ : Fintype J]
  [finP : ∀ j, Fintype (P j)]
  [finA : ∀ j, Fintype (A j)]
  [neP : ∀ j, Nonempty (P j)]
  [neA : ∀ j, Nonempty (A j)]

namespace Bundle

attribute [instance] finJ finP finA neP neA

variable {S : Type} (b : Bundle S)

/-- Indices: one letter at each port. -/
abbrev Index := ∀ j, b.P j → b.A j

def layout : Layout S b.Index :=
  Layout.pi fun j => Layout.shared (b.loc j) (b.A j)

/-- Ideal tensor: product of equality tensors. -/
def Y (K : Type) [CommSemiring K] : b.Index → K :=
  tpi fun j => shared (b.P j) (b.A j) K

/-- Site set of a label. -/
def ends (j : b.J) : Finset S := Finset.univ.image (b.loc j)

/-- Total label bits. -/
def load : ℝ := ∑ j, bits (b.A j)

/-- Total charge at the given width. -/
def charge (w : Finset S → ℝ) : ℝ :=
  ∑ j, w (b.ends j) * bits (b.A j)

/-- All endpoints within `s`. -/
def On (s : Finset S) : Prop := ∀ j i, b.loc j i ∈ s

/-- Equality tests pass. -/
def Agree (x : b.Index) : Prop := ∀ j i k, x j i = x j k

lemma rel (s : S) (x y : b.Index) :
    b.layout.rel s x y ↔ ∀ j i, s = b.loc j i → x j i = y j i := Iff.rfl

section
variable (K : Type) [CommSemiring K]

lemma Y_apply (x : b.Index) : b.Y K x = if b.Agree x then 1 else 0 := by
  split
  · rename_i h
    exact Finset.prod_eq_one fun j _ => ite_eq_left (h j)
  · rename_i h
    obtain ⟨j,h⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right h)

lemma unit : ∃ x, b.Y K x = 1 := by
  refine ⟨fun j _ => Classical.ofNonempty, ?_⟩
  rw [Y_apply, ite_eq_left]
  exact fun _ _ _ => rfl

lemma Y_ne [Nontrivial K] : b.Y K ≠ 0 := by
  obtain ⟨x,h⟩ := b.unit K
  intro e
  rw [e, Pi.zero_apply] at h
  exact zero_ne_one h

end

lemma coe_ends (j : b.J) : (b.ends j : Set S) = Set.range (b.loc j) := by
  ext
  simp [ends]

lemma mem_ends (j : b.J) (i : b.P j) : b.loc j i ∈ b.ends j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma ends_nonempty (j : b.J) : (b.ends j).Nonempty :=
  ⟨_,b.mem_ends j Classical.ofNonempty⟩

variable {b} {s : Finset S}

lemma On.ends (h : b.On s) (j : b.J) : b.ends j ⊆ s := by
  intro _ hm
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hm
  exact h j i

lemma On.supp (h : b.On s) : b.layout.supp ⊆ s := by
  rintro a ⟨x,y,n⟩
  by_contra m
  apply n
  intro j i e
  exact (m <| e ▸ h j i).elim

end Bundle
end OAI.NumberTheory.Transcendence.TensorRate
