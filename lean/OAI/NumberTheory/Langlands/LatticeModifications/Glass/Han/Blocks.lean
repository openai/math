module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han.Royalty
import Mathlib.Data.Nat.Pairing

/-!
# Buying a grid in blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han

set_option autoImplicit false

open Filter
open scoped Topology

open Finset

variable {I X : Type*}
abbrev Mesh (I X : Type*) := I → X → Finset ℕ

def Sized (l : Filter I) (stride : I → X → ℝ) (q : Mesh I X) (c : ℝ) :=
  ∀ x, Tendsto (fun i => #(q i x) / stride i x) l (𝓝 c)

def Tiles (q : Mesh I X) {Y : Type*} (s : Finset Y) (g : Y → Mesh I X) :=
  ∀ i (t : X → ℕ), (∀ x, t x ∈ q i x) → ∃ y ∈ s, ∀ x, t x ∈ g y i x

private def copy (q : Mesh I X) (s : X → Finset ℕ) : Mesh I X :=
  fun i x => (s x ×ˢ q i x).map Nat.pairEquiv.toEmbedding

private def group (q : Mesh I X) (y : X → ℕ) := copy q fun x => {y x}

variable {l : Filter I} {stride : I → X → ℝ}
  {q : Mesh I X} {s : X → Finset ℕ}

private lemma copy_sized {c} (h : Sized l stride q c) {k} (hs : ∀ x, #(s x) = k) :
    Sized l stride (copy q s) (k * c) := by
  intro x
  simpa only [copy, card_map, card_product, hs, Nat.cast_mul, mul_div_assoc] using
    (h x).const_mul (k : ℝ)

variable [Fintype X]

private lemma tiled [DecidableEq X] :
    Tiles (copy q s) (Fintype.piFinset s) (group q) := by
  intro i t ht
  simp only [copy, Finset.mem_map, mem_product] at ht
  choose p hp eq using ht
  exact ⟨fun x => (p x).1, Fintype.mem_piFinset.mpr fun x => (hp x).1,
    fun x => Finset.mem_map.mpr ⟨_, mem_product.mpr ⟨mem_singleton_self _, (hp x).2⟩, eq x⟩⟩

/-- To cover layer i, require size ratio z/score in each axis.
Charge groups at most rate × (group ratio)^d × fee. -/
theorem royalty_mesh {α : Type*} [Lattice α] [OrderBot α] [Ranked α]
    (n : ℕ) (Q : α) (D : ℝ → α) (U : Mesh I X → α)
    {δ : ℝ} (hd : 0 < δ) (rate z fee : ℝ)
    (block : ∃ q, Sized l stride q (z / scale n δ))
    (cost : ∀ q r, Sized l stride q r →
      gap (U q) Q ≤ rate * r ^ Fintype.card X * fee)
    (cover : ∀ i < n, ∀ q, Sized l stride q (z / score δ i) →
      ∀ (s : Finset (X → ℕ)) g r, (∀ y, Sized l stride (g y) r) → Tiles q s g →
      D (score δ i) ≤ s.sup (fun y => U (g y))) :
    royalty n (Fintype.card X) δ (fun t => gap (D t) Q) ≤
      rate * z ^ Fintype.card X * fee := by
  classical
  obtain ⟨q, hq⟩ := block
  have size (y) : Sized l stride (group q y) (z / scale n δ) := by
    simpa only [Nat.cast_one, one_mul, group] using
      copy_sized (s := fun x => {y x}) hq (fun _ => card_singleton _)
  refine royalty_le n Q D (fun y => U (group q y)) hd _ ?_ ?_
  · intro i hi s hs
    refine cover _ hi (copy q s) ?_ _ _ _ size tiled
    have e : z / score δ i = blocks n i * (z / scale n δ) := by
      rw [← mul_div_assoc]
      exact (div_eq_div_iff (score_pos hd i).ne' (scale_pos n hd).ne').mpr
        (by rw [← blocks_score hi.le]; ring)
    rw [e]
    exact copy_sized hq hs
  · intro y
    refine (cost _ _ (size y)).trans ?_
    rw [div_pow]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Han
