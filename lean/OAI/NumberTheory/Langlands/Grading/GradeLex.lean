module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Prod.Lex
public import OAI.NumberTheory.Langlands.GradeBasic
public import OAI.NumberTheory.Langlands.SplitBuild
import Mathlib.Data.Finset.Max

/-!
# Refining a grading

Given gradings `G` from `X` to `Y` and `H` from `Y` to `Z`, with `H`
respecting the internal `G` grades (and transferring them to `T` on `Z`),
construct their lexicographic composite `G.lex H T h`.
On subobjects, grading by this refinement equals grading twice.

Also: element criterion for exhaustivity in the grading axioms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}

namespace Grading

open Finset

variable [Fintype ι] [LinearOrder ι]

/-- Constructor: cuts with the correct order; every nonzero element
has an initial form at some grade. -/
def ofHit (S : Split Y ι) (c : ι → RelA X Y)
    (range : ∀ i, (c i).range = S.block i)
    (mv : ∀ i, (c i).mulVal = ⊥)
    (step : ∀ i j, i < j → (c i).dom ≤ (c j).ker)
    (hit : ∀ x ≠ 0, ∃ i, ∃ y ≠ 0, c i x y) : Grading X Y ι where
  split := S
  cut := c
  range := range
  mulVal := mv
  ker j := by
    refine le_antisymm ?_ (Finset.sup_le fun i hi => step i j (mem_filter.mp hi).2)
    intro x hx
    by_cases h : x = 0
    · simp [h]
    obtain ⟨i, y, ne, hy⟩ := hit x h
    have lt : i < j := by
      by_contra! ge
      apply ne
      apply (c i).eq_of_mulVal_bot (mv i) hy
      rcases ge.eq_or_lt with rfl|lt
      · exact hx
      · exact step j i lt ((c j).ker_le_dom hx)
    exact le_sup (f := fun i => (c i).dom) (mem_filter.mpr ⟨mem_univ i, lt⟩) ⟨_, hy⟩
  total := by
    refine top_unique fun x _ => ?_
    by_cases h : x = 0
    · simp [h]
    obtain ⟨i, _, _, hy⟩ := hit x h
    exact le_sup (f := fun i => (c i).dom) (mem_univ i) ⟨_, hy⟩

theorem hit (G : Grading X Y ι) (x) (hx : x ≠ 0) : ∃ i, ∃ y ≠ 0, G.cut i x y := by
  classical
  let U i := (G.cut i).dom
  have pick (s : Finset ι) (h : x ∈ s.sup U) : ∃ i ∈ s, x ∈ U i := by
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact False.elim (hx (by simpa using h))
    · have le : s.sup U ≤ U (s.max' ne) :=
        Finset.sup_le fun _ hi => G.dom_mono (le_max' s _ hi)
      exact ⟨_, max'_mem _ _, le h⟩
  let s := univ.filter fun i => x ∈ U i
  have mem i : i ∈ s ↔ x ∈ U i := by simp [s]
  have hs : s.Nonempty := by
    obtain ⟨i, _, h⟩ := pick univ (by simp [U, total])
    exact ⟨_, (mem i).mpr h⟩
  let i := s.min' hs
  obtain ⟨y, hy⟩ := (mem i).mp (min'_mem _ _)
  refine ⟨i, y, ?_, hy⟩
  rintro rfl
  have h : x ∈ (G.cut i).ker := hy
  rw [G.ker] at h
  obtain ⟨j, lt, hj⟩ := pick _ h
  exact (mem_filter.mp lt).2.not_ge (min'_le _ _ ((mem j).mpr hj))

theorem Blockwise.comm {G : Grading X Y ι} {S : Split X κ} {T : Split Y κ}
    (h : G.Blockwise S T) (s) : (G.split.proj s).Blockwise T T :=
  fun t => ((h.maps t).blockwise s).symm

variable [Fintype κ] [LinearOrder κ]
variable (G : Grading X Y ι) (H : Grading Y Z κ)
variable (T : Split Z ι) (h : H.Blockwise G.split T)

/-- Lexicographic refinement. -/
def lex : Grading X Z (ι ×ₗ κ) :=
  .ofHit (T.cross H.split h.comm) (fun p => G.cut (ofLex p).1 ≫ᵣ H.cut (ofLex p).2)
    (by
      rintro ⟨i, j⟩
      change (G.cut i ≫ᵣ H.cut j).range = (T.cross H.split h.comm).block (i, j)
      rw [RelA.range_seq, G.range, Split.block_cross, ← h.block, H.grSub_inf_block])
    (fun _ => by simp [RelA.mulVal_seq, mulVal])
    (by
      intro p q lt
      rw [RelA.dom_seq, RelA.ker_seq]
      rcases Prod.Lex.lt_iff.mp lt with lo | ⟨e, lo⟩
      · rintro x ⟨y, _, hy⟩
        exact ⟨0, by simp, G.dom_le_ker lo ⟨_, hy⟩⟩
      · rw [e]
        exact RelA.push_mono _ (H.dom_le_ker lo))
    (by
      intro x hx
      obtain ⟨i, y, ny, gy⟩ := G.hit x hx
      obtain ⟨j, z, nz, hz⟩ := H.hit y ny
      exact ⟨toLex (i, j), z, nz, y, gy, hz⟩)

theorem cut_lex (i j) : (G.lex H T h).cut (toLex (i, j)) = G.cut i ≫ᵣ H.cut j := rfl

theorem block_lex (i j) :
    (G.lex H T h).split.block (toLex (i, j)) = T.block i ⊓ H.split.block j :=
  T.block_cross H.split h.comm i j

theorem map_fst_lex :
    (G.lex H T h).split.map (fun p => (ofLex p).1) = T :=
  T.cross_map_fst H.split h.comm

theorem map_snd_lex :
    (G.lex H T h).split.map (fun p => (ofLex p).2) = H.split :=
  T.cross_map_snd H.split h.comm

theorem grSub_lex (A) :
    (G.lex H T h).grSub A = H.grSub (G.grSub A) := by
  apply le_antisymm
  · rw [grSub_le]
    rintro ⟨i, j⟩
    change ((G.lex H T h).cut (toLex (i, j))).push _ ≤ _
    rw [cut_lex, RelA.seq_push]
    exact ((H.cut j).push_mono (G.le_grSub A i)).trans (H.le_grSub _ _)
  · refine (h.grSub (G.stable_grSub A)).le_of_block (fun i => ?_)
    have he : H.grSub (G.grSub A) ⊓ T.block i = H.grSub ((G.cut i).push A) := by
      rw [← G.grSub_inf_block]
      exact (h.inf_part (G.stable_grSub A) {i}).symm
    rw [he, grSub_le]
    intro j
    rw [← RelA.seq_push, ← cut_lex G H T h]
    exact (G.lex H T h).le_grSub _ _

end Grading
end OAI.NumberTheory.Langlands
