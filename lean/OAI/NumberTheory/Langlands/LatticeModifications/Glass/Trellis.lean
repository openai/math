module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.PaletteBox
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Trellises of rays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open Filter
set_option autoImplicit false

variable {ι A : Type}

abbrev Seat (ι A : Type) := A × (ι → ℕ)

structure Trellis (ι A : Type) where
  localSet : Finset A
  teeth : A → ι → Finset ℕ

namespace Trellis

open scoped Classical

def trim (r : Trellis ι A) (s : Finset A) : Trellis ι A :=
  ⟨s, r.teeth⟩

def Counts (r : Trellis ι A) (n : A → ι → ℕ) : Prop :=
  ∀ a ∈ r.localSet, ∀ i, (r.teeth a i).card = n a i

variable [Fintype ι]

def seats (r : Trellis ι A) : Finset (Seat ι A) :=
  r.localSet.biUnion fun a => (Fintype.piFinset (r.teeth a)).image (Prod.mk a)

lemma mem_seats {r : Trellis ι A} {x} :
    x ∈ r.seats ↔ x.1 ∈ r.localSet ∧ ∀ i, x.2 i ∈ r.teeth x.1 i := by
  obtain ⟨a, n⟩ := x
  simp [seats]

lemma mono {r r' : Trellis ι A} (h : r.localSet ⊆ r'.localSet)
    (teeth : ∀ a ∈ r.localSet, ∀ i, r.teeth a i ⊆ r'.teeth a i) :
    r.seats ⊆ r'.seats := by
  simpa only [Finset.subset_iff, mem_seats] using fun x e =>
    And.intro (h e.1) (fun i => teeth _ e.1 i (e.2 i))

lemma sum {r : Trellis ι A} {n} (h : r.Counts n)
    (w : A → ℝ) :
    ∑ x ∈ r.seats, w x.1 = ∑ a ∈ r.localSet, (∏ i, (n a i : ℝ)) * w a := by
  rw [seats, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_image]
    · simp [h a ha]
    · intro x _ y _ e; exact Prod.mk.inj e |>.2
  · intro a _ b _ ne
    refine Finset.disjoint_left.mpr ?_
    intro x h₁ h₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨_, _, e⟩ := Finset.mem_image.mp h₂
    exact ne (Prod.mk.inj e).1.symm

lemma card {r : Trellis ι A} {n : ι → ℕ} (h : r.Counts fun _ => n) :
    (r.seats.card : ℝ) = r.localSet.card * ∏ i, (n i : ℝ) := by
  simpa using sum h (fun _ => 1)

def All (r : Trellis ι A) : Prop :=
  ∀ a, a ∈ r.localSet

lemma shrink {r : Trellis ι A} {n} (h : r.Counts n) {m}
    (hm : ∀ a ∈ r.localSet, m a ≤ n a) :
    ∃ r' : Trellis ι A, r'.localSet = r.localSet ∧ r'.seats ⊆ r.seats ∧ r'.Counts m := by
  choose! t st ct using fun a ha i =>
    Finset.exists_subsuperset_card_eq (Finset.empty_subset (r.teeth a i))
      (show (∅ : Finset ℕ).card ≤ m a i by simp)
      ((hm a ha i).trans_eq (h a ha i).symm)
  exact ⟨⟨_, t⟩, rfl, mono (by exact Finset.Subset.refl _) (fun a ha i => (ct a ha i).1),
    fun a ha i => (ct a ha i).2⟩

lemma palette {X : Type*} [Finite X] [Fintype A] (f : Seat ι A → X) (n : A → ι → ℕ) :
    ∃ p : A → X, ∃ r : Trellis ι A, r.All ∧ r.Counts n ∧ ∀ x ∈ r.seats, f x = p x.1 := by
  choose p t ct same using fun a => paletteBox (n a) (fun x => f (a, x))
  exact ⟨p, ⟨Finset.univ, t⟩, Finset.mem_univ, fun a _ => ct a,
    fun x hx => same x.1 _ (mem_seats.mp hx).2⟩

end Trellis

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
