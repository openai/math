module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Rays
public import OAI.NumberTheory.Langlands.LayoutSplit
import OAI.NumberTheory.Langlands.WinBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram.Valid.Restrict
import OAI.NumberTheory.Langlands.IndependentLength
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Vertical surveys by a sheet

Depths d ≥ 0 are chosen at ordinary places until the degree runs out. A simultaneous
sheet gives an internal split of the box, with blocks exactly ray ranges through these
depths, indexed by places × mask labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Finset
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G} {ι : Type} [Fintype ι]

/-- Box with verticals selected. -/
structure Desk (D : Diagram C V A G) (W : World V A G) where
  x : A → ℝ
  a : V → ℝ
  d : V → ℝ
  valid : D.Valid W
  width : 0 ≤ Restr.width x
  degree : 0 ≤ W.degree a
  nonneg : 0 ≤ d
  dot : W.dot d = W.degree a
  ordinary {v} : 0 < d v → v ∈ W.ordinary

variable (s : Desk D W)

abbrev Desk.X : C := D.box s.x s.a

/-- Surveying family of masks. -/
structure Survey (ι : Type) [Fintype ι] where
  w : ℝ
  hw : 0 ≤ w
  mask : ι → Band G
  short (i) : W.Short (mask i)
  sheet {v} : 0 < s.d v → W.Sheet v mask
  total : ∑ i, mass w (mask i) = width s.x

section
variable (W)
omit [Fintype A]

theorem degree_add (a b : V → ℝ) : W.degree (a + b) = W.degree a - W.dot b := by
  simp only [World.degree, World.dot, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem dot_smul (t : ℝ) (a : V → ℝ) : W.dot (t • a) = t * W.dot a := by
  rw [World.dot, World.dot, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

end

theorem Desk.degree_end : W.degree (s.a + s.d) = 0 := by
  rw [degree_add, s.dot, sub_self]

theorem Desk.shrink_ker_top : (D.shrink s.x s.a s.x (s.a + s.d)).ker = ⊤ := by
  apply (len_faithful C).sb_eq le_top
  rw [s.valid.len_floor_kernel s.width (le_add_of_nonneg_right s.nonneg) s.degree
    s.degree_end.ge, Length.sb_top, s.valid.len_box s.width, s.degree_end, sub_zero,
    max_eq_left s.degree]

namespace Survey

variable {s} (P : Survey s ι)

/-- Partial or full ray. -/
def beam (w : ℝ) (v : V) (i : ι) (t : ℝ) : Sb s.X :=
  Incidence.ray D W s.x s.a w (P.mask i) v t

/-- Full blocks. -/
def block (p : V × ι) : Sb s.X := P.beam P.w p.1 p.2 (s.d p.1)

theorem sup_beam (v : V) {t : ℝ} (ht : 0 ≤ t) (hd : t ≤ s.d v) :
    (univ.sup fun i => P.beam P.w v i t) =
      (D.read v s.x s.a (s.a v) (s.a v + t)).range := by
  have hlt : s.a v ≤ s.a v + t := le_add_of_nonneg_right ht
  simp_rw [beam, Incidence.ray, Diagram.test, Mor.range_seq]
  rw [← Mor.push_finset_sup]
  suffices (univ.sup fun i =>
      (((D.loc v).emit (W.hub v s.x) P.w (P.mask i) s.x).seg
        (s.a v) (s.a v + t)).range) = ⊤ by rw [this, Mor.push_top]
  apply (len_faithful C).sb_eq le_top
  rw [Length.sb_top, ((s.valid.basic v).slab s.width).len hlt]
  rcases ht.eq_or_lt with he|hs
  · refine le_antisymm ?_ ?_
    · rw [← ((s.valid.basic v).slab s.width).len hlt, ← Length.sb_top]
      exact (len C).sb_mono le_top
    · rw [add_sub_cancel_left, ← he, zero_mul]
      exact Length.sb_nonneg ..
  · have hd' := hs.trans_le hd
    rw [(s.valid.ordinary (s.ordinary hd')).sheet s.width rfl P.hw P.mask P.short
      (P.sheet hd') hlt, P.total, min_self]
    ring

theorem sup_block (v : V) :
    (univ.sup fun i => P.block (v, i)) =
      (D.read v s.x s.a (s.a v) ((s.a + s.d) v)).range :=
  P.sup_beam v (s.nonneg v) le_rfl

theorem total_block : univ.sup P.block = ⊤ := by
  apply top_unique
  rw [← s.shrink_ker_top, s.valid.floor_kernel s.width (le_add_of_nonneg_right s.nonneg)]
  apply Finset.sup_le
  intro v _
  rw [← P.sup_block]
  exact Finset.sup_le fun i _ => le_sup (mem_univ _)

/-- Sum of masses remains convenient with smaller orders. -/
theorem sum_mass (w : ℝ) :
    (∑ p : V × ι, W.n p.1 * s.d p.1 * mass w (P.mask p.2)) =
      W.degree s.a * ∑ i, mass w (P.mask i) := by
  rw [Fintype.sum_prod_type, ← s.dot, World.dot, sum_mul]
  simp_rw [mul_sum]

theorem len_box :
    len C s.X = ∑ p : V × ι, W.n p.1 * s.d p.1 * mass P.w (P.mask p.2) := by
  rw [sum_mass, P.total, Desk.X, s.valid.len_box s.width, max_eq_left s.degree, mul_comm]

theorem len_jet (w : ℝ) (hw : 0 ≤ w) (v : V) (i : ι) :
    len C ((D.loc v).jet (W.hub v s.x) w (P.mask i) (s.a v) (s.a v + s.d v)) =
      W.n v * s.d v * mass w (P.mask i) := by
  rw [((s.valid.basic v).jet _ hw (P.short i)).len
    (le_add_of_nonneg_right (s.nonneg v))]
  ring

theorem len_block (p : V × ι) :
    (len C).sb (P.block p) = W.n p.1 * s.d p.1 * mass P.w (P.mask p.2) := by
  refine (len C).sb_eq_of_big_sup (A := P.block)
    (B := fun p => W.n p.1 * s.d p.1 * mass P.w (P.mask p.2)) ?_ ?_ _
  · intro p
    rw [← P.len_jet P.w P.hw]
    exact (len C).rk_le_src _
  · rw [P.total_block, Length.sb_top, P.len_box]

/-- The exact, ungraded split by place and mask. -/
@[no_expose]
def split : Split s.X (V × ι) :=
  Split.ofIndependent P.block <| Split.independent_of_len P.total_block (by
    simp_rw [P.len_block]
    exact P.len_box.ge)

theorem split_block (p : V × ι) : P.split.block p = P.block p := by
  unfold split
  exact Split.block_ofIndependent ..

theorem block_monic (v : V) (i : ι) :
    (D.test v s.x s.a (W.hub v s.x) P.w (P.mask i) (s.a v) (s.a v + s.d v)).Monic := by
  apply (len_faithful C).monic_of_rk
  rw [P.len_jet _ P.hw]
  exact P.len_block (v,i)

variable {u : ℝ}

theorem send_test (hu : 0 ≤ u) (huw : u ≤ P.w) (v : V) (i : ι) (l t : ℝ) :
    ((D.loc v).send (W.hub v s.x) u (P.mask i) (W.hub v s.x) P.w (P.mask i)).seg l t ≫ₐ
      D.test v s.x s.a (W.hub v s.x) P.w (P.mask i) l t =
      D.test v s.x s.a (W.hub v s.x) u (P.mask i) l t := by
  rw [Diagram.test, ← Mor.seq_assoc, ← Mor.seg_seq,
    (s.valid.basic v).send_emit s.width le_rfl le_rfl hu huw le_rfl (P.short i),
    Diagram.test]

theorem len_beam (hu : 0 ≤ u) (huw : u ≤ P.w) (v : V) (i : ι) :
    (len C).sb (P.beam u v i (s.d v)) = W.n v * s.d v * mass u (P.mask i) := by
  rw [← P.len_jet _ hu, beam, Incidence.ray, ← P.send_test hu huw]
  apply (len C).rk_monic
  exact ((s.valid.basic v).send_mono _ hu huw le_rfl (P.short i) _ _).seq (P.block_monic v i)

theorem beam_le_block (hu : 0 ≤ u) (huw : u ≤ P.w) (v : V) (i : ι)
    {t : ℝ} (ht : t ≤ s.d v) :
    P.beam u v i t ≤ P.split.block (v,i) := by
  rw [P.split_block, beam, Incidence.ray, ← P.send_test hu huw, Mor.range_seq]
  exact le_trans (Mor.push_le_range ..)
    (s.valid.test_range_mono v s.width _ _ _ le_rfl (by gcongr) le_rfl)

/-- Compatibility with prefixes of all depths. -/
theorem stable {f : V → ℝ} (hf : 0 ≤ f) (hd : f ≤ s.d) :
    P.split.Stable (D.shrink s.x s.a s.x (s.a + f)).ker := by
  rw [s.valid.floor_kernel s.width (le_add_of_nonneg_right hf)]
  refine Split.Stable.finset_sup fun v _ => ?_
  rw [Pi.add_apply, ← P.sup_beam v (hf v) (hd v)]
  exact Split.Stable.finset_sup fun i _ =>
    P.split.stable_of_le_block _ (P.beam_le_block P.hw le_rfl v i (hd v))

theorem block_fst (v : V) :
    (P.split.map Prod.fst).block v =
      (D.read v s.x s.a (s.a v) ((s.a + s.d) v)).range := by
  simp_rw [Split.block_map_fst, P.split_block, P.sup_block]

theorem block_snd (i : ι) :
    (P.split.map Prod.snd).block i =
      Incidence.row D W s.x s.a P.w (P.mask i) s.d := by
  simp_rw [Split.block_map_snd, P.split_block]
  rfl

theorem len_block_snd (i : ι) :
    (len C).sb ((P.split.map Prod.snd).block i) = W.degree s.a * mass P.w (P.mask i) := by
  simp_rw [Split.len_block_map_snd, P.split_block, P.len_block, ← sum_mul]
  rw [← s.dot]
  rfl

end Survey
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
