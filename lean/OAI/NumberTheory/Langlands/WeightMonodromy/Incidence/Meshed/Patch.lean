module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Masks
public import OAI.NumberTheory.Langlands.WeightMonodromy.Slab
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.BandGrid

/-!
# Mesh bounds via patches

A basic mesh condition used throughout the incidence engine.
Gap (or rank) upper bounds presume a small patch; for arbitrary
sets divide into bins. Two patch applications:

* slab injectivity, for order up to width divided by log-prime;
* joint RR estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {V A G L ι : Type} {R : ℝ}

namespace Meshed

/-- Internal mesh condition at envelope R. More cells allowed,
to afford refinements in the proof. -/
structure Neat (Q : Meshed L ι) (R : ℝ) : Prop extends good : Q.Good where
  lo : -R ≤ Q.I.lo
  hi : Q.I.hi ≤ R
  fine : Q.Fine (1 / 16)
  count : (Nat.card ι : ℝ) ≤ exp (1000 * R)

/-- A patch: all selected cells in an interval of length Δ. -/
def Patch (Q : Meshed L ι) (s : Finset Q.Vert) (Δ : ℝ) : Prop :=
  ∃ a : ℝ, ∀ z ∈ s, Q.seg z ≤ ⟨a, a + Δ⟩

variable {Q : Meshed L ι}

lemma Neat.R_pos (h : Q.Neat R) : 0 < R := by
  have hs : Q.I.lo < Q.I.hi := h.pos
  linarith only [hs, h.lo, h.hi]

lemma Neat.mono (h : Q.Neat R) {R'} (hr : R ≤ R') : Q.Neat R' :=
  ⟨h.good, (neg_le_neg hr).trans h.lo, h.hi.trans hr, h.fine,
    h.count.trans (exp_le_exp.mpr (by gcongr))⟩

lemma Neat.horiz [Finite L] (h : Q.Neat R) : Q.horiz ≤ 2 * R :=
  h.horiz_le.trans (by rw [Seg.span]; linarith only [h.hi, h.lo])

lemma Quality.neat (h : Q.Quality R (1 / 16)) (hg : Q.toSide.Good)
    (lo : -R ≤ Q.I.lo) (hi : Q.I.hi ≤ R) : Q.Neat R := by
  have hs : Q.I.lo < Q.I.hi := hg.pos
  exact ⟨h.good hg, lo, hi, h.fine, h.count.trans (exp_le_exp.mpr (by linarith))⟩

variable {s : Finset Q.Vert} {Δ : ℝ}

lemma Patch.mono (h : Q.Patch s Δ) {Δ'} (hle : Δ ≤ Δ') :
    Q.Patch s Δ' :=
  let ⟨a, ha⟩ := h
  ⟨a, fun z hz => (ha z hz).trans ⟨le_rfl, add_le_add le_rfl hle⟩⟩

lemma Good.patch (h : Q.Good) (s) : Q.Patch s Q.I.span :=
  ⟨_, fun z _ => (h.seg_le z).trans
    ⟨le_rfl, (add_sub_cancel _ _).ge⟩⟩

section bins

variable {X : Type*} [Lattice X] [OrderBot X] [Ranked X]

lemma Neat.gap_via_patch (h : Q.Neat R)
    {Y Z : Q.Vert → X} {m : Q.Vert → ℝ} {e : ℝ}
    (he : 0 ≤ e)
    (hg : ∀ t ⊆ s, t.Nonempty → Q.Patch t (1 / 10) →
      gap (t.sup Y) (t.sup Z) ≤ ∑ i ∈ t, m i + e) :
    gap (s.sup Y) (s.sup Z) ≤ ∑ i ∈ s, m i + (64 * R + 1) * e := by
  let x i := 32 * ((Q.seg i).lo + R)
  let k i := ⌊x i⌋₊
  let S := s.image k
  let t n := s.filter (k · = n)
  have hx (i) : x i ∈ Set.Icc 0 (64 * R) := by
    unfold x
    have hi : (Q.seg i).lo < (Q.seg i).hi := h.seg_pos i
    constructor
    · linarith only [h.lo, (h.seg_le i).1]
    · linarith only [hi, h.hi, (h.seg_le i).2]
  have hs : (S.card : ℝ) ≤ 64 * R + 1 := by
    have sub : S ⊆ range (⌊64 * R⌋₊ + 1) := by
      intro n hn
      obtain ⟨i, _, rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.lt_add_one_iff.mpr (Nat.floor_mono (hx i).2))
    apply (Nat.cast_le.mpr (card_le_card sub)).trans
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le (by linarith only [h.R_pos])) le_rfl
  have hp (n) : Q.Patch (t n) (1 / 10) := by
    refine ⟨n / (32 : ℝ) - R, ?_⟩
    intro i hi
    rw [← (mem_filter.mp hi).2]
    have hsp := h.fine.seg_span i
    rw [Seg.span] at hsp
    have hl := Nat.floor_le (hx i).1
    have hr := Nat.lt_floor_add_one (x i)
    dsimp [x] at hl hr
    constructor <;> dsimp [k, x] <;> linarith only [hsp, hl, hr]
  have hun (Y : Q.Vert → X) :
      s.sup Y = S.sup (fun n => (t n).sup Y) := by
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (Finset.sup_le fun n _ => sup_mono (filter_subset ..))
    exact le_sup_of_le (mem_image_of_mem k hi) (le_sup (mem_filter.mpr ⟨hi, rfl⟩))
  rw [hun, hun]
  apply (gap_finset_sup_sup_le ..).trans
  calc
    _ ≤ ∑ n ∈ S, ((∑ i ∈ t n, m i) + e) := by
      refine sum_le_sum fun n hn => hg _ (filter_subset ..) ?_ (hp n)
      obtain ⟨i, hi, heq⟩ := mem_image.mp hn
      exact ⟨i, mem_filter.mpr ⟨hi, heq⟩⟩
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_fiberwise_of_maps_to]
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hs he)
      · exact fun i hi => mem_image_of_mem _ hi

end bins

variable {lab : G → L} {W : World V A G}

lemma Patch.masks (h : Q.Patch s Δ) (lab : G → L) :
    ∃ a, ∀ z ∈ s, mask lab Q z ≤ Band.Ico a (a + Δ) :=
  let ⟨a, ha⟩ := h
  ⟨a, fun z hz _ hp => Seg.mem_mono (ha z hz) hp.1⟩

lemma Patch.span (h : Q.Patch s Δ) (hΔ : 0 ≤ Δ) (lab : G → L) :
    (s.sup (mask lab Q)).span ≤ Δ := by
  by_cases he : s.sup (mask lab Q) = ⊥
  · simpa [he]
  obtain ⟨a, ha⟩ := h.masks lab
  simpa [Band.span] using sub_le_sub (Band.right_le he (Finset.sup_le ha))
    (Band.le_left he (Finset.sup_le ha))

lemma Good.span (h : Q.Good) (lab : G → L) (s : Finset Q.Vert) :
    (s.sup (mask lab Q)).span ≤ Q.I.span :=
  (h.patch s).span h.pos.span_pos.le lab

lemma Good.right (h : Q.Good) (hl : UniformLabels lab) (hs : s.Nonempty) :
    (s.sup (mask lab Q)).right ∈ Set.Icc Q.I.lo Q.I.hi := by
  obtain ⟨z, hz⟩ := hs
  have he := ne_bot_of_le_ne_bot (hl.mask_ne h z) (le_sup hz)
  have hle : s.sup (mask lab Q) ≤ Band.Ico Q.I.lo Q.I.hi :=
    Finset.sup_le fun z _ _ hp => Seg.mem_mono (h.seg_le z) hp.1
  exact ⟨(Band.le_left he hle).trans (Band.left_lt_right he).le, Band.right_le he hle⟩

lemma Neat.short (h : Q.Neat R) (hl : UniformLabels lab)
    (hw : 1 / 10 ≤ W.span) (z : Q.Vert) : W.Short (mask lab Q z) := by
  rw [World.Short, hl.span_mask h.good]
  exact (h.fine.seg_span z).trans ((by norm_num : (1 / 16 : ℝ) ≤ 1 / 10).trans hw)

variable {C : Ac} [Abel C] [Measured C]

lemma Neat.rank_via_patch (h : Q.Neat R) {X : C} {Y : Q.Vert → Sb X} {m : Q.Vert → ℝ}
    {e : ℝ} (he : 0 ≤ e)
    (hg : ∀ t ⊆ s, t.Nonempty → Q.Patch t (1 / 10) →
      rk (t.sup Y) ≤ ∑ i ∈ t, m i + e) :
    rk (s.sup Y) ≤ ∑ i ∈ s, m i + (64 * R + 1) * e := by
  simpa [gap, Sb.rk_bot] using
    (h.gap_via_patch (Y := Y) (Z := fun _ => ⊥) (m := m) (s := s) he
      (by simpa [gap, Sb.rk_bot] using hg))

variable [Fintype V] [Fintype A] {D : Diagram C V A G} {x : A → ℝ} {w : ℝ}

lemma Neat.inject [Finite G] [Nonempty G] (h : Q.Neat R) (hl : UniformLabels lab)
    (d : D.Valid W) (hW : 1 / 10 ≤ W.span) (hx : 0 ≤ width x) (hw : 0 ≤ w)
    {v} (hv : v ∈ W.ordinary) (hv' : 0 < W.L v) (hfit : w * W.L v ≤ width x)
    (hp : Q.Patch s (W.L v)) :
    SlabInject D W x w s (mask lab Q) v := by
  obtain ⟨a, ha⟩ := hp.masks lab
  exact d.slab_inject hx hw hv hv' hfit (by linarith only [hW])
    (fun i _ => h.short hl hW i) ha (fun _ _ _ _ => h.disjoint_mask lab)

lemma Neat.rr [Finite G] (h : Q.Neat R) (hl : UniformLabels lab)
    (d : D.Valid W) {B : Budget G} (bd : D.Bounded W B) (hW : 1 / 10 ≤ W.span)
    (hx : 0 ≤ width x) {a} (ha : 0 ≤ W.degree a) (hw : 0 < w) {t} (ht : 0 ≤ t)
    {e} (he : 0 ≤ e)
    (hb : ∀ r : Finset Q.Vert, r.Nonempty → ∃ f ≤ e,
      B (width x) (W.degree a) (W.dot t) w (r.sup (mask lab Q)) f) :
    rk (s.sup (vertex D W x a lab w Q t)) ≤
      ∑ i ∈ s, (width x * Q.cost w i + W.degree a * Q.breadth w i) + (64 * R + 1) * e := by
  refine h.rank_via_patch he fun r _ hr hp => ?_
  obtain ⟨f, hf, hf'⟩ := hb r hr
  have hs : W.Short (r.sup (mask lab Q)) := (hp.span (by norm_num) lab).trans hW
  apply le_trans (rk_mono (Finset.sup_le
    (fun i hi => d.row_mono hx hw.le le_rfl (le_sup hi) hs le_rfl)))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hl.mass_sup_mask h.good,
    ← hl.cost_sup_mask h.good]
  exact (bd.row_rank hx ha ht hw hs hf').trans (add_le_add le_rfl hf)

end Meshed
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
