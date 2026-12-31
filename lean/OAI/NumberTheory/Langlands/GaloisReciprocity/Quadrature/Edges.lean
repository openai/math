module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Blend

/-!
# Ratio counts for quadrature

Single-target and common quadrature. Use directed edges since
both a ratio and its inverse occur.
-/

@[expose] public section

noncomputable section

open Function
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature

variable {I : Type}

/-- Directed distinct pairs, closed under reversal. -/
structure Edges (I : Type) where
  points : Finset (I × I)
  ne {i j} : (i,j) ∈ points → i ≠ j
  flip {i j} : (i,j) ∈ points → (j,i) ∈ points

namespace Edges
variable (E : Edges I)

def ratio (u : I → Circle) (p : I × I) := u p.1 / u p.2

def Kills (u : I → Circle) {J : Type} [Fintype J] (w : J → ℝ) (m : J → ℤ) : Prop :=
  ∀ p ∈ E.points, pulse w m (ratio u p) = 0

theorem ratio_ne {u : I → Circle} (hu : Injective u) :
    ∀ p ∈ E.points, ratio u p ≠ 1 :=
  fun _ hp eq => E.ne hp (hu (div_eq_one.mp eq))

variable [Fintype I]
open scoped Classical

variable (I) in
def full : Edges I where
  points := Finset.univ.offDiag
  ne h := (Finset.mem_offDiag.mp h).2.2
  flip h := Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp h).2.2.symm⟩

theorem full_card : (full I).points.card = Fintype.card I * (Fintype.card I - 1) := by
  rw [Nat.mul_sub_left_distrib,mul_one]
  simp [full,Finset.offDiag_card]

def anchor (i : I) :=
  ((Finset.univ.erase i) ×ˢ ({i} : Finset I)) ∪
  (({i} : Finset I) ×ˢ (Finset.univ.erase i))

theorem anchor_mem {i j k : I} :
    (j,k) ∈ anchor i ↔ (j ≠ i ∧ k = i) ∨ (j = i ∧ k ≠ i) := by
  simp only [anchor,Finset.mem_union,Finset.mem_product,Finset.mem_erase,
    Finset.mem_univ,and_true,Finset.mem_singleton]

def single (i : I) : Edges I where
  points := anchor i
  ne h := by
    rcases anchor_mem.mp h with ⟨hne,rfl⟩|⟨rfl,hne⟩
    · exact hne
    · exact hne.symm
  flip h := by rw [anchor_mem] at *; tauto

theorem single_card (i : I) : (single i).points.card = 2 * (Fintype.card I - 1) := by
  unfold single anchor
  rw [Finset.card_union_of_disjoint]
  · simp [two_mul]
  rw [Finset.disjoint_left]
  rintro ⟨j,k⟩
  simp
  tauto

variable {u : I → Circle} {J : Type} [Fintype J] {w : J → ℝ} {m : J → ℤ}

theorem kills_full : (full I).Kills u w m ↔ ∀ i, Selects w m u i := by
  refine ⟨fun h i j ne => h (j,i) (by simp [full,ne]),?_⟩
  exact fun h _ hp => h _ _ ((full I).ne hp)

theorem kills_single {i : I} : (single i).Kills u w m ↔ Selects w m u i := by
  refine ⟨fun h j ne => h (j,i) (anchor_mem.mpr (.inl ⟨ne,rfl⟩)),?_⟩

  rintro h ⟨j,k⟩ hp
  rcases anchor_mem.mp hp with ⟨hne,rfl⟩|⟨rfl,hne⟩
  · exact h _ hne
  · exact pulse_flip (h _ hne)

end Edges

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
