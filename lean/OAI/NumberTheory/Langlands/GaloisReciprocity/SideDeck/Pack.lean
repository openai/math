module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Packing in distributed masks

Finite rank additivity modulo a common cut. Needed both for gatherings
in arithmetic and for splitting on the abstract lens.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

variable {L : Type*} [Lattice L] [OrderBot L] [Ranked L]
  {ι : Type*} [Fintype ι]

/-- If each xᵢ is seen by a distributive mask killing the other xⱼ,
the xᵢ pack modulo a common cut y. -/
theorem pack {P : L → Prop}
    (join : ∀ ⦃a b⦄, P a → P b → P (a ⊔ b))
    {x : ι → L} {y z : L}
    (px : ∀ i, P (x i)) (py : P y) (hx : ∀ i, x i ≤ z) (hy : y ≤ z)
    (mark : ∀ i, ∃ m, x i ≤ m ∧ (∀ j, j ≠ i → x j ⊓ m = ⊥) ∧
      ∀ ⦃a b⦄, P a → P b → (a ⊔ b) ⊓ m = a ⊓ m ⊔ b ⊓ m) :
    ∑ i, (rk (x i) - rk (x i ⊓ y)) ≤ rk z - rk y := by
  classical
  choose m support kill distributive using mark
  have step (s : Finset ι) : ∃ a ≤ z, P a ∧ y ≤ a ∧ (∀ i ∉ s, a ⊓ m i ≤ y) ∧
      ∑ i ∈ s, (rk (x i) - rk (x i ⊓ y)) = rk a - rk y := by
    induction s using Finset.induction with
    | empty => exact ⟨y, hy, py, le_rfl, fun _ _ => inf_le_left, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, le, pa, ya, ha, eq⟩ := ih
      refine ⟨x i ⊔ a, sup_le (hx i) le, join (px i) pa, ya.trans le_sup_right,
        fun j hj => ?_, ?_⟩
      · simp only [Finset.mem_insert, not_or] at hj
        rw [distributive j (px i) pa, kill j i (Ne.symm hj.1), bot_sup_eq]
        exact ha j hj.2
      · have inf : x i ⊓ a = x i ⊓ y := le_antisymm
          (le_inf inf_le_left ((le_inf inf_le_right
            (inf_le_left.trans (support i))).trans (ha i hi)))
          (inf_le_inf le_rfl ya)
        rw [Finset.sum_insert hi, eq, ← inf]
        linarith [rk_sup_add_rk_inf (x i) a]
  obtain ⟨a, h, _, _, _, eq⟩ := step Finset.univ
  exact eq.trans_le (sub_le_sub (rk_mono h) le_rfl)

theorem full_pack [OrderTop L] (bot : rk (⊥ : L) = 0) (m : ι → L)
    (dist : ∀ i a b, (a ⊔ b) ⊓ m i = a ⊓ m i ⊔ b ⊓ m i)
    (apart : Pairwise fun i j => Disjoint (m i) (m j))
    (sum : ∑ i, rk (m i) = rk (⊤ : L)) (y : L) :
    ∑ i, rk (y ⊓ m i) = rk y := by
  have k {x : ι → L} {a b : L} (h : ∀ i, x i ≤ m i)
      (top : ∀ i, x i ≤ b) (le : a ≤ b) :=
    pack (P := fun _ => True) (by simp) (fun _ => trivial) trivial top le
      (fun i => ⟨m i, h i, fun j ne => ((apart ne).mono_left (h j)).eq_bot,
        fun _ _ _ _ => dist i _ _⟩)
  apply le_antisymm
  · simpa [bot] using k (x := fun i => y ⊓ m i) (fun _ => inf_le_right)
      (fun _ => inf_le_left) bot_le
  · have h := k (fun _ => le_rfl) (fun _ => le_top) (show y ≤ ⊤ from le_top)
    rw [Finset.sum_sub_distrib, sum, sub_le_sub_iff_left] at h
    simpa only [inf_comm _ y] using h

end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
