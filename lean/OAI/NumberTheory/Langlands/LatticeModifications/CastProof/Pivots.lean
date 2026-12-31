module

public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
public import Mathlib.LinearAlgebra.Pi
import OAI.NumberTheory.Langlands.Diagonals

/-!
# Column operations

Given a surjection from a sum of lines, consider pivots (subsets of the
columns yielding an isomorphism). Over a field, the lex first pivot is
characterized by zeros among the coefficients of non-pivot columns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof

variable {ι : Type}

/-- Lexicographic order: a pivot with 1 at the first differing bit
is considered *earlier*. -/
def Earlier {β : Type} [LinearOrder β] (s : ι ↪ β) (t u : Finset ι) : Prop :=
  ∃ j ∈ t, j ∉ u ∧ ∀ i, s i < s j → (i ∈ t ↔ i ∈ u)

section
variable {β : Type} [LinearOrder β] (s : ι ↪ β)

instance : IsStrictTotalOrder (Finset ι) (Earlier s) where
  irrefl _ := by rintro ⟨j, hj, n, -⟩; exact n hj
  trans := by
    rintro _ _ _ ⟨j, hj, nj, h⟩ ⟨k, hk, nk, g⟩
    rcases lt_trichotomy (s j) (s k) with l | e | l
    · exact ⟨j, hj, (g j l).not.mp nj, fun i m => (h i m).trans (g i (m.trans l))⟩
    · exact False.elim (nj (s.injective e ▸ hk))
    · exact ⟨k, (h k l).mpr hk, nk, fun i m => (h i (m.trans l)).trans (g i m)⟩
  trichotomous := by
    classical
    intro t u h g
    let d := t \ u ∪ u \ t
    ext i
    by_contra n
    have nd : d.Nonempty := ⟨i, by simp [d]; tauto⟩
    obtain ⟨j, hj, hmin⟩ := d.exists_min_image s nd
    have eq k (l : s k < s j) : k ∈ t ↔ k ∈ u := by
      have : k ∉ d := fun m => l.not_ge (hmin k m)
      simp [d] at this; tauto
    simp [d] at hj
    rcases hj with h' | h'
    · exact h ⟨j, h'.1, h'.2, eq⟩
    · exact g ⟨j, h'.1, h'.2, fun k l => (eq k l).symm⟩

end

namespace Columns
open Function

variable {D : ι → Type} [∀ i, AddCommGroup (D i)]
  {M : Type} [AddCommGroup M]

section
variable {R : Type} [CommRing R] [∀ i, Module R (D i)] [Module R M]
  (c : ∀ i, D i →ₗ[R] M)

def block (t : Finset ι) : (∀ i : t, D i) →ₗ[R] M :=
  ∑ i : t, (c i).comp (LinearMap.proj i)

lemma block_apply (t : Finset ι) (x) : block c t x = ∑ i : t, c i (x i) :=
  LinearMap.sum_apply ..

lemma block_single {t : Finset ι} [DecidableEq ↥t] (i : t) (x) :
    block c t (Pi.single i x) = c i x := by
  rw [block_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma col_mem {t : Finset ι} {i} (hi : i ∈ t) (x) :
    c i x ∈ (block c t).range := by
  classical
  exact ⟨_, block_single c ⟨i, hi⟩ x⟩

variable {c} {t : Finset ι} (h : Bijective (block c t))

def row (h : Bijective (block c t)) (i : t) : M →ₗ[R] D i :=
  (LinearMap.proj i).comp (LinearEquiv.ofBijective _ h).symm.toLinearMap

lemma row_block (i : t) (x) : row h i (block c t x) = x i :=
  congrFun ((LinearEquiv.ofBijective _ h).symm_apply_apply x) i

lemma total (x) : ∑ i : t, c i (row h i x) = x := by
  obtain ⟨y, rfl⟩ := h.2 x
  simp_rw [row_block]
  rw [block_apply]

lemma hit (i : t) (x) : row h i (c i x) = x := by
  classical
  rw [← block_single, row_block, Pi.single_eq_same]

lemma miss (i : t) {j} (hj : j ∈ t) (ne : i.val ≠ j) (x) : row h i (c j x) = 0 := by
  classical
  rw [← block_single c ⟨j, hj⟩, row_block, Pi.single_eq_of_ne]
  exact fun e => ne (congrArg Subtype.val e)

end

variable {K : Type} [Field K] [∀ i, Module K (D i)] [Module K M]
  {c : ∀ i, D i →ₗ[K] M} {t : Finset ι}
  (r : ∀ i, HasRank K (D i) 1)

include r

lemma width {n} (m : HasRank K M n) (h : Bijective (block c t)) : t.card = n := by
  simpa using ((HasRank.piLine (fun i : t => r i)).equiv (LinearEquiv.ofBijective _ h)).unique m

lemma replace (h : Surjective (block c t)) (i : t) (x) (hx : x i ≠ 0)
    (u : Finset ι) (hu : ∀ j : t, j ≠ i → j.val ∈ u) (hi : block c t x ∈ (block c u).range) :
    Surjective (block c u) := by
  intro y
  obtain ⟨v, rfl⟩ := h y
  obtain ⟨a, ea⟩ := (finrank_eq_one_iff_of_nonzero' _ hx).mp (r i).finrank (v i)
  apply (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ a hi)).mp
  rw [← map_smul, ← map_sub, block_apply]
  apply Submodule.sum_mem
  intro j _
  obtain rfl | ne := eq_or_ne j i
  · simp [ea]
  · exact col_mem c (hu j ne) _

lemma pivot (h : Surjective (block c t)) : ∃ u, Bijective (block c u) := by
  classical
  have p : ∃ n, ∃ u, Surjective (block c u) ∧ u.card = n := ⟨_, t, h, rfl⟩
  obtain ⟨u, hu, e⟩ := Nat.find_spec p
  refine ⟨u, (injective_iff_map_eq_zero _).mpr ?_, hu⟩
  intro x hx
  funext i
  by_contra ne
  have lt : (u.erase i).card < Nat.find p := e ▸ Finset.card_erase_lt_of_mem i.property
  exact Nat.find_min p lt ⟨_, replace r hu i x ne _
    (fun j w => Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr w, j.property⟩)
    (by simp [hx]), rfl⟩

lemma drop {β : Type} [LinearOrder β] {s : ι ↪ β}
    (h : Bijective (block c t))
    (first : ∀ u, u.card = t.card → Earlier s u t → ¬ Surjective (block c u))
    (i : t) (j : ι) (nj : j ∉ t) (lt : s j < s i) (y) :
    row h i (c j y) = 0 := by
  classical
  obtain ⟨x, hx⟩ := h.2 (c j y)
  rw [← hx, row_block]
  by_contra ne
  apply first (insert j (t.erase i)) _ _
    (replace r h.2 i x ne _ (fun k w => Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr w, k.property⟩))
      (hx.symm ▸ col_mem c (Finset.mem_insert_self ..) y))
  · rw [Finset.card_insert_of_notMem (by simp [nj]), Finset.card_erase_add_one i.property]
  · refine ⟨j, Finset.mem_insert_self .., nj, fun k l => ?_⟩
    simp [show k ≠ j from ne_of_apply_ne s l.ne, show k ≠ i from ne_of_apply_ne s (l.trans lt).ne]

lemma first {β : Type} [LinearOrder β] {s : ι ↪ β}
    (h : Bijective (block c t))
    (drop : ∀ (i : t) (j : ι), j ∉ t → s j < s i → ∀ y, row h i (c j y) = 0)
    (u) (e : Earlier s u t) : ¬ Bijective (block c u) := by
  obtain ⟨j, hj, nj, hjt⟩ := e
  intro hu
  obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp (r j).finrank
  apply b.ne_zero ()
  calc
    b () = row hu ⟨j, hj⟩ (c j (b ())) := (hit hu ⟨j, hj⟩ _).symm
    _ = 0 := by
      rw [← total h (c j _), map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      have ne : j ≠ i := fun e => nj (e.symm ▸ i.property)
      rcases lt_or_gt_of_ne (s.injective.ne ne) with l | l
      · simp [drop i j nj l]
      · exact miss hu ⟨j, hj⟩ ((hjt _ l).mpr i.property) ne _

end Columns
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
