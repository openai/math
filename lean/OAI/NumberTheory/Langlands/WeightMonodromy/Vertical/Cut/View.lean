module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Layer
public import OAI.NumberTheory.Langlands.GradeSplit
import OAI.NumberTheory.Langlands.Grading.Copies
import OAI.NumberTheory.Langlands.IndependentLength
import OAI.NumberTheory.Langlands.Represent

/-!
# Viewing the survey after vertical grading

A survey splitting grades exactly. Forward collision at each layer thus supplies
an after-grading refinement; at an anchor, the layout (forgetting the place index)
still aligns with the original, on this same ambient object.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Finset
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} {ι : Type} [Fintype ι] {s : Desk D W}
  {κ : Type} [Fintype κ]

namespace Cut

variable (c : Cut s)

/-- Grade by layers, returning to this same ambient object. -/
def grade : Grading s.X s.X (Fin c.n) := c.split.grading

theorem rises_grade (U : Sb s.X) : c.Rises U (c.grade.grSub U) := by
  intro i
  rw [grade, Split.grading_grSub]
  exact Finset.le_sup (f := fun i => (c.split.proj {i}).push (U ⊓ c.split.part (Set.Iic i)))
    (mem_univ i)

theorem grade_le_stretch (U : Sb s.X) : c.grade.grSub U ≤ c.stretch U := by
  rw [grade, Split.grading_grSub]
  refine Finset.sup_le fun i _ => le_trans ?_ (c.proj_le_stretch U i)
  exact Mor.push_mono _ inf_le_left

variable (P : Survey s ι) (Q : Survey s κ)

theorem stable_dom (i) : P.split.Stable (c.grade.cut i).dom := by
  simpa [grade] using c.stable P i

/-- The splitting by the same indices after grading. -/
def view : Split s.X (V × ι) := c.grade.resplit P.split (c.stable_dom P)

theorem blockwise : c.grade.Blockwise P.split (c.view P) :=
  c.grade.blockwise_resplit _ (c.stable_dom P)

theorem copies : c.grade.Copies (len C) P.split.layout (c.view P).layout 0 :=
  (c.blockwise P).copies

theorem map_fst : (c.view P).map Prod.fst = (c.view Q).map Prod.fst := by
  refine Split.ext_block fun v => ?_
  rw [← ((c.blockwise P).map Prod.fst).block, ← ((c.blockwise Q).map Prod.fst).block,
    Survey.block_fst, Survey.block_fst]

theorem rises_view (v) (j) : c.Rises (P.split.block (v,j)) ((c.view P).block (v,j)) := by
  rw [← (c.blockwise P).block]
  exact c.rises_grade _

variable {c P Q}

theorem Slides.refines {δ : ℝ} {σ : V → ι → κ}
    (h : c.Slides P Q σ δ) :
    (c.view P).layout.Refines (len C) (c.view Q).layout
      (fun p => (p.1, σ p.1 p.2)) (2 * δ * len C s.X) := by
  apply Split.refines_of_overlap
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sub_le_comm, ← one_sub_mul, P.split.len_eq, Finset.mul_sum]
  apply sum_le_sum
  rintro ⟨v,j⟩ _
  exact h.overlap v j (c.rises_view P v j) (c.rises_view Q v _)

variable (c)

/-- Anchor alignment. -/
theorem anchor {ε : ℝ} (h : P.Anchor ε) :
    ((c.view P).map Prod.snd).layout.Aligns (len C) (P.split.map Prod.snd).layout
      (56 * (c.n * ε)) := by
  apply (c.balanced P h).aligns
  · intro j
    simpa [← ((c.blockwise P).map Prod.snd).block] using!
      (show _ ≤ c.hull P j from c.grade_le_stretch _)
  · intro j
    simpa using! (show _ ≤ c.hull P j from c.le_stretch _)
  · simp

end Cut
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
