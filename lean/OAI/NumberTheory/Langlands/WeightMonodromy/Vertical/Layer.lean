module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Cut
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Balanced
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.Restrict
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.IndependentLength
import Mathlib.Tactic.Linarith

/-!
# Rays on cut layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Finset
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} {ι : Type} [Fintype ι]

namespace Cut

variable {s : Desk D W} (c : Cut s)

/-- Desk of a layer. -/
abbrev layer (i : Fin c.n) : Desk D W where
  x := s.x
  a := c.mixed i
  d := c.step • s.d
  valid := s.valid
  width := s.width
  degree := by rw [c.degree_mixed]; exact mul_nonneg c.step_pos.le s.degree
  nonneg v := mul_nonneg c.step_pos.le (s.nonneg v)
  dot := by rw [dot_smul, s.dot, c.degree_mixed]
  ordinary hv := s.ordinary (pos_of_mul_pos_right hv c.step_pos.le)

/-- Survey of a layer. -/
abbrev slice (i : Fin c.n) (P : Survey s ι) : Survey (c.layer i) ι where
  w := P.w
  hw := P.hw
  mask := P.mask
  short := P.short
  sheet hv := P.sheet (pos_of_mul_pos_right hv c.step_pos.le)
  total := P.total

/-- Shrinking to a layer. -/
def shrink (i : Fin c.n) : Mor s.X (c.layer i).X :=
  D.shrink s.x s.a s.x (c.mixed i)

theorem len_proj (i : Fin c.n) (U : Sb s.X) :
    (len C).sb ((c.split.proj {i}).push U) = (len C).sb ((c.shrink i).push U) := by
  have h := (len C).sb_push_add (c.split.proj {i}) U
  rw [c.ker_proj] at h
  exact add_right_cancel (h.trans ((len C).sb_push_add (c.shrink i) U).symm)

theorem proj_le_iff (i : Fin c.n) (U Z : Sb s.X) :
    (c.split.proj {i}).push U ≤ (c.split.proj {i}).push Z ↔
    (c.shrink i).push U ≤ (c.shrink i).push Z := by
  rw [Mor.push_le_iff, Mor.pull_push, c.ker_proj]
  exact ((Mor.push_le_iff (f := c.shrink i)).trans (by rw [Mor.pull_push]; rfl)).symm

/-- A ray through a prefix depth. -/
def part (P : Survey s ι) (w : ℝ) (v : V) (j : ι) (i : Fin c.n) :=
  P.beam w v j (c.mainD (i.val + 1) v)

variable (P : Survey s ι) {u : ℝ}

theorem part_le (hu : 0 ≤ u) (huw : u ≤ P.w) (v : V) (j : ι) (i : Fin c.n) :
    c.part P u v j i ≤ P.split.block (v,j) ⊓ c.split.part (Set.Iic i) := by
  refine le_inf (P.beam_le_block hu huw _ _ (c.mainD_le _ v)) ?_
  rw [part_Iic, lo,
    s.valid.floor_kernel s.width (le_add_of_nonneg_right (c.mainD_nonneg _))]
  apply le_sup_of_le (mem_univ v)
  rw [part, Survey.beam, Incidence.ray, Diagram.test, Mor.range_seq]
  exact Mor.push_le_range ..

/-- Projection of this piece amounts to reading just the single layer. -/
theorem push_part (hu : 0 ≤ u) {v : V} (hv : 0 < s.d v) (j : ι) (i : Fin c.n) :
    (c.shrink i).push (c.part P u v j i) =
      (c.slice i P).beam u v j ((c.layer i).d v) := by
  have he : s.a v + c.mainD (i.val + 1) v =
      c.mixed i v + (c.layer i).d v := by
    rw [mixed, c.floor_apply _ _ hv]
    change s.a v + c.t _ * s.d v = (s.a v + c.t _ * s.d v) + c.step * s.d v
    rw [t_succ, add_mul, add_assoc]
  rw [part, Survey.beam, shrink, Incidence.ray, s.valid.test_push v le_rfl s.width
    (c.le_mixed i) le_rfl hu (P.short j) le_rfl, he]
  rfl

/-- Containing ray when projecting an entire block, not just a prefix. -/
theorem push_block_le (v : V) (j : ι) (i : Fin c.n) :
    (c.shrink i).push (P.split.block (v,j)) ≤
      (c.slice i P).beam P.w v j (s.d v) := by
  rw [P.split_block, Survey.block, Survey.beam, shrink, Incidence.ray,
    s.valid.test_push v le_rfl s.width (c.le_mixed i) le_rfl P.hw (P.short j) le_rfl]
  exact s.valid.test_range_mono v s.width _ _ _ le_rfl
    (add_le_add (c.le_mixed i v) le_rfl) le_rfl

end Cut

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

/-!
## Sliding surveys after cutting

Compare two masks by a positive Frobenius shift at a vertical place. Through
the chosen fraction of the order, the forward collision applies on layers.
We retain this fraction of mass as overlap of the graded blocks.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Finset
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} {ι : Type} [Fintype ι]

namespace Cut

variable {s : Desk D W} (c : Cut s)

variable {κ : Type} [Fintype κ] (P : Survey s ι) (Q : Survey s κ)

/-- Positive Frobenius shift, layer by layer, with fractional order loss δ. -/
structure Slides (σ : V → ι → κ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  small : δ ≤ 1
  same : P.w = Q.w
  pair {v} : 0 < s.d v → ∀ j, W.Pair v (P.mask j) (Q.mask (σ v j))
  thin {v} : 0 < s.d v → ∀ j,
    c.step * s.d v ≤ δ * P.w * (Real.exp (Q.mask (σ v j)).left * W.L v)

/-- A block containing layer projections through the filtration prefixes. -/
def Rises (U Y : Sb s.X) : Prop :=
  ∀ i, (c.split.proj {i}).push (U ⊓ c.split.part (Set.Iic i)) ≤ Y

variable {c P Q} {δ : ℝ} {σ : V → ι → κ} (h : c.Slides P Q σ δ)

include h

namespace Slides

theorem lower : 0 ≤ (1 - δ) * P.w := mul_nonneg (sub_nonneg.mpr h.small) P.hw

theorem upper : (1 - δ) * P.w ≤ P.w :=
  mul_le_of_le_one_left P.hw (sub_le_self _ h.nonneg)

theorem beam_le_beam {v} (hv : 0 < s.d v) (j) (i : Fin c.n) :
    (c.slice i P).beam ((1 - δ) * P.w) v j ((c.layer i).d v) ≤
      (c.slice i Q).beam Q.w v (σ v j) ((c.layer i).d v) := by
  have ht : (c.layer i).a v + (c.layer i).d v - (c.layer i).a v ≤
      (Q.w - (1 - δ) * P.w) * (Real.exp (Q.mask (σ v j)).left * W.L v) := by
    rw [add_sub_cancel_left, ← h.same, sub_mul 1, one_mul, sub_sub_cancel]
    exact h.thin hv j
  obtain ⟨f, -, he⟩ := (s.valid.ordinary (s.ordinary hv)).forward
    (W.hub v s.x) h.lower (h.upper.trans h.same.le)
    (P.short j) (Q.short _) (h.pair hv j) ht
  rw [Survey.beam, Incidence.ray, Diagram.test]
  rw [← he s.width le_rfl, Mor.seq_assoc, Mor.range_seq]
  exact Mor.push_le_range ..

theorem part_le_part {v} (hv : 0 < s.d v) (j) (i : Fin c.n) :
    (c.split.proj {i}).push (c.part P ((1 - δ) * P.w) v j i) ≤
      (c.split.proj {i}).push (c.part Q Q.w v (σ v j) i) := by
  rw [c.proj_le_iff, c.push_part P h.lower hv, c.push_part Q Q.hw hv]
  exact h.beam_le_beam hv j i

theorem overlap (v) (j) {Y Z : Sb s.X}
    (hY : c.Rises (P.split.block (v,j)) Y)
    (hZ : c.Rises (Q.split.block (v, σ v j)) Z) :
    (1 - δ) * (len C).sb (P.split.block (v,j)) ≤ (len C).sb (Y ⊓ Z) := by
  set m := (1 - δ) * (len C).sb (P.split.block (v,j))
  rcases (show 0 ≤ s.d v from s.nonneg v).eq_or_lt with he|hv
  · simpa [m, P.split_block, P.len_block, ← he] using (len C).sb_nonneg (Y ⊓ Z)
  let T (i) := (c.split.proj {i}).push (c.part P ((1 - δ) * P.w) v j i)
  have hle : c.split.mix T ≤ Y ⊓ Z := by
    rw [Split.mix_le_iff]
    intro i
    refine inf_le_left.trans (le_inf (le_trans ?_ (hY i)) (le_trans ?_ (hZ i)))
    · exact Mor.push_mono _ (c.part_le P h.lower h.upper v j i)
    · exact (h.part_le_part hv j i).trans
        (Mor.push_mono _ (c.part_le Q Q.hw le_rfl v _ i))
  refine le_trans ?_ ((len C).sb_mono hle)
  have hmass (i) : (len C).sb (T i ⊓ c.split.block i) = c.step * m := by
    rw [inf_eq_left.mpr (show T i ≤ c.split.block i from Mor.push_le_range ..)]
    unfold T
    rw [c.len_proj, c.push_part P h.lower hv,
      (c.slice i P).len_beam h.lower h.upper]
    simp only [Pi.smul_apply, smul_eq_mul, m, P.split_block, P.len_block, mass]
    ring
  rw [c.split.len_mix]
  simp_rw [hmass]
  simp [← mul_assoc, c.mul_step]

end Slides

end Cut

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

/-!
## Anchor surveys

If the rank upper bound for every subset of labels holds down to smaller degrees,
then, after grouping by labels, the survey transfers nearly unchanged across the cut.
The hull contains the label blocks before and after grading and still forms a
balanced family. For this, in each layer we apply the rank bound after shrinking to
the mixed floor: the layer projection and the shrink have identical kernel.

Errors here are in original units and accumulate linearly in the layer count.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Finset
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} {ι : Type} [Fintype ι]

variable {s : Desk D W}

/-- Rank upper bound, per-layer error ε. -/
def Survey.Anchor (P : Survey s ι) (ε : ℝ) : Prop :=
  ∀ (b : V → ℝ), 0 ≤ W.degree b → W.degree b ≤ W.degree s.a →
    ∀ I : Finset ι,
      (len C).sb (I.sup fun j => Incidence.row D W s.x b P.w (P.mask j) s.d) ≤
        W.degree b * (∑ j ∈ I, mass P.w (P.mask j)) + ε

namespace Cut

variable (c : Cut s)

/-- Stretch a subobject by including all layer projections. -/
@[no_expose]
def stretch (U : Sb s.X) : Sb s.X :=
  c.split.mix fun i => (c.split.proj {i}).push U

theorem stretch_mono : Monotone c.stretch :=
  fun _ _ h => c.split.mix_mono (fun _ => Mor.push_mono _ h)

theorem le_stretch (U : Sb s.X) : U ≤ c.stretch U := by
  intro x hx i
  exact ⟨x, hx, rfl⟩

theorem proj_le_stretch (U : Sb s.X) (i) :
    (c.split.proj {i}).push U ≤ c.stretch U :=
  (le_inf le_rfl (Mor.push_le_range ..)).trans
    (c.split.le_mix (fun i => (c.split.proj {i}).push U) i)

theorem len_stretch (U : Sb s.X) :
    (len C).sb (c.stretch U) = ∑ i, (len C).sb ((c.shrink i).push U) := by
  rw [stretch, c.split.len_mix]
  refine sum_congr rfl fun i _ => ?_
  have he : (c.split.proj {i}).push U ≤ c.split.block i := Mor.push_le_range ..
  rw [inf_eq_left.mpr he, len_proj]

variable (P : Survey s ι)

/-- Hull by labels. -/
def hull (j : ι) : Sb s.X := c.stretch ((P.split.map Prod.snd).block j)

theorem push_label_le (j : ι) (i) :
    (c.shrink i).push ((P.split.map Prod.snd).block j) ≤
      Incidence.row D W s.x (c.mixed i) P.w (P.mask j) s.d := by
  rw [Split.block_map_snd, Mor.push_finset_sup]
  exact sup_mono_fun fun v _ => c.push_block_le P v j i

theorem mixed_le (i) : W.degree (c.mixed i) ≤ W.degree s.a := by
  have h : c.step ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast c.pos)
  rw [degree_mixed]
  exact mul_le_of_le_one_left s.degree h

theorem len_stretch_part {ε : ℝ} (h : P.Anchor ε) (I : Finset ι) :
    (len C).sb (c.stretch ((P.split.map Prod.snd).part I)) ≤
      (len C).sb ((P.split.map Prod.snd).part I) + c.n * ε := by
  set m := (len C).sb ((P.split.map Prod.snd).part I)
  rw [len_stretch]
  have he : m + c.n * ε = ∑ _i : Fin c.n, (c.step * m + ε) := by
    simp [← mul_assoc, c.mul_step]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  have hi := h (c.mixed i) (c.layer i).degree (c.mixed_le i) I
  have hm : m = W.degree s.a * ∑ j ∈ I, mass P.w (P.mask j) := by
    simp_rw [m, Split.len_part_finset, P.len_block_snd, mul_sum]
  rw [degree_mixed, mul_assoc, ← hm] at hi
  refine le_trans ((len C).sb_mono ?_) hi
  rw [Split.part_finset, Mor.push_finset_sup]
  exact sup_mono_fun fun j _ => c.push_label_le P j i

theorem balanced {ε : ℝ} (h : P.Anchor ε) :
    Incidence.Balanced (len C).sb (c.hull P)
      (fun j => (len C).sb ((P.split.map Prod.snd).block j)) (c.n * ε) where
  nonneg _ := (len C).sb_nonneg _
  total := by
    have he := h s.a s.degree le_rfl ∅
    simp at he
    rw [← Split.len_eq, Length.sb_top, sub_self, abs_zero]
    positivity
  error I := by
    rw [← Split.len_part_finset]
    have lo : (P.split.map Prod.snd).part I ≤ I.sup (c.hull P) := by
      rw [Split.part_finset]
      exact sup_mono_fun fun _ _ => c.le_stretch _
    have hi : I.sup (c.hull P) ≤ c.stretch ((P.split.map Prod.snd).part I) :=
      Finset.sup_le fun _ hj => c.stretch_mono (Split.block_le_part _ hj)
    rw [abs_of_nonneg (sub_nonneg.mpr ((len C).sb_mono lo))]
    exact sub_le_iff_le_add'.mpr (((len C).sb_mono hi).trans (c.len_stretch_part P h I))

end Cut

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
