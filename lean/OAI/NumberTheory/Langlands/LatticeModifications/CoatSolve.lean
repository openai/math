module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wash
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Tactic.Linarith

/-!
# Loss estimate for solving equations through specializations

Suppose a system records equations `f x ∈ V`, with `x ∈ U`. At another
reading of the system the variables occupy `sp U` and solution cut is
still a solution after specializing (though it needn't comprise all
solutions). Suppose also that an obstruction/differential bounds the
rank of the system by an exactness estimate. We bound loss in finding the
solution while prescribing some projection of the variables. By using
the obstruction inequality at base and rank semicontinuity, the final
loss bound uses just error terms at base and the homology-style deficit
at specialization.

Paper 5 wedge use: the projection is the new precursor column; remaining
variables include boundary columns. This lemma avoids following any
particular choice of lift of the desired solution through specializations:
generate the whole joint solution cut, then estimate rank after projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Combinatorics.Langlands

open scoped Ac

private theorem gap_mayer {α : Type*} [Lattice α] [Ranked α] (F Q L N : α) :
    gap F L + gap Q N ≤ gap Q L + (gap F Q + gap F N + gap L N) := by
  have h : gap F L ≤ gap F Q + gap F N + gap (Q ⊓ N) L :=
    le_trans (gap_triangle F (Q ⊓ N) L) (add_le_add (gap_inf₂_right ..) le_rfl)
  have k := gap_inf₂_right L Q N
  simp only [gap, inf_comm L] at k h ⊢
  linarith

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable {X Y Z : C} {X' Y' Z' : D}

namespace Wash

private theorem loss_base {A U : Sb X} (p : Mor X Y) (h : A ≤ U)
    {K : Sb X} (k : A ≤ K) :
    gap (p.push U) (p.push A) + gap (U ⊓ p.ker) K ≤ rk U - rk A := by
  have hlen (B : Sb X) : rk (p.push B) + rk (B ⊓ p.ker) = rk B :=
    (len C).sb_push_add p B
  have hle : A ⊓ p.ker ≤ (U ⊓ p.ker) ⊓ K :=
    le_inf (inf_le_inf_right _ h) (inf_le_left.trans k)
  rw [gap, inf_of_le_right (p.push_mono h), gap]
  linarith only [rk_mono hle, hlen U, hlen A]

/-- Loss in prescribing the projection plus charged rank of the equations
on the unprescribed part is at most the scaled rank of the system. -/
theorem solve_loss_add {w : Wash X X'} {v : Wash Y Y'} {f f'}
    (h : w.Follows v f f') (U : Sb X) (V : Sb Y) (p : Mor X' Z') :
    gap (p.push (w U)) (p.push (w (U ⊓ f.pull V))) +
        gap (f'.push (w U ⊓ p.ker)) (v V) ≤
      w.scale * gap (f.push U) V := by
  rw [f.gap_gc, show gap U _ = rk U - _ from rfl, mul_sub, ← w.rk_apply, ← w.rk_apply,
    f'.gap_gc (w U ⊓ p.ker)]
  exact loss_base p (w.monotone inf_le_left) ((w.monotone inf_le_right).trans (h.pull _))

private theorem system_bound (f : Mor X Y) (e : Mor Y Z) (U V Q W) :
    gap (f.push U) V + gap (e.push Q) W ≤ gap Q V +
      (gap (f.push U) Q + gap ((f ≫ₐ e).push U) W + gap (e.push V) W) := by
  rw [Mor.seq_push]
  simp only [e.gap_gc]
  exact gap_mayer ..

/-- With obstruction. The first two rank charges in the hypothesis are
through the penultimate map (`f'` on the unprescribed part) and next
map `e'`. In an exact complex of intervals, they sum to the entire
gap of the middle interval. Here ε allows estimation without requiring
literal complexes at this level. -/
theorem solve_loss {w : Wash X X'} {v : Wash Y Y'} {z : Wash Z Z'}
    (wv : w.scale = v.scale)
    {f f' e e'} (h : w.Follows v f f') (k : v.Follows z e e')
    (U : Sb X) {V Q : Sb Y} (vq : V ≤ Q) (W : Sb Z)
    {T' : D} (p : Mor X' T')
    (ε : ℝ)
    (hε : gap (v Q) (v V) ≤ gap (f'.push (w U ⊓ p.ker)) (v V) +
      gap (e'.push (v Q)) (z W) + ε) :
    gap (p.push (w U)) (p.push (w (U ⊓ f.pull V))) ≤ ε +
      w.scale * (gap (f.push U) Q + gap ((f ≫ₐ e).push U) W + gap (e.push V) W) := by
  have hd : gap (v Q) (v V) = w.scale * gap Q V := by
    rw [gap, gap, inf_of_le_right (v.monotone vq), inf_of_le_right vq, wv,
      v.rk_apply, v.rk_apply, mul_sub]

  have he : gap (e'.push (v Q)) (z W) ≤ w.scale * gap (e.push Q) W := by
    rw [e'.gap_gc, e.gap_gc, wv]
    exact (gap_anti_right (k.pull W) _).trans (v.gap_le ..)
  have hb := mul_le_mul_of_nonneg_left (system_bound f e U V Q W) w.scale_nonneg
  rw [mul_add, mul_add w.scale] at hb
  rw [hd] at hε
  linarith only [solve_loss_add h U V p, hb, hε, he]

end Wash

end OAI.NumberTheory.Langlands.LatticeModifications
