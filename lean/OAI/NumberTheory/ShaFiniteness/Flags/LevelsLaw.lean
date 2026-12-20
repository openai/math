module

public import OAI.NumberTheory.ShaFiniteness.Flags.Levels
public import OAI.NumberTheory.ShaFiniteness.Flags.Spread
import OAI.NumberTheory.ShaFiniteness.Flags.Coalesce

/-!
# Grids: jumps and law

Layer-pairing formula; distributional support; common grids for
finite families of simple flags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory

variable {X : Type*} [Flags X]

namespace Levels
variable (g : Levels)

lemma iUnion_Ioc :
    (⋃ i : Fin g.n, Ioc (g i.castSucc) (g i.succ)) = Ioc g.lo g.hi :=
  subset_antisymm (iUnion_subset fun _ => Ioc_subset_Ioc (g.lo_le _) (g.le_hi _))
    fun _ h => mem_iUnion.mpr (g.exists_Ioc h.1 h.2)

lemma integral_eq {f : ℝ → ℝ} {a : Fin g.n → ℝ}
    (h : ∀ (i : Fin g.n), ∀ t ∈ Ioc (g i.castSucc) (g i.succ), f t = a i) :
    (∫ t in Ioc g.lo g.hi, f t) = ∑ i, g.jump i * a i := by
  rw [← g.iUnion_Ioc, integral_iUnion_fintype (fun _ => measurableSet_Ioc)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn f (fun _ => a i) _
          from fun t ht => h i t ht),
      setIntegral_const, Real.volume_real_Ioc, ← jump, max_eq_left (g.jump_pos i).le]
    rfl
  · rw [pairwise_disjoint_on]
    exact fun _ _ h => Ioc_disjoint_Ioc_of_le (g.strictMono.monotone h)
  · intro i
    exact (integrable_const (a i)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (h i t ht).symm)

namespace Supports
variable [CutTheory X] {g} {x : X}

lemma spread_eq (h : g.Supports x) {f : Obj X → ℝ} (hf : f ⊥ = 0) :
    spread f x = g.lo * f ⊤ + ∑ i, g.jump i * f (cut x (g i.succ)) := by
  rw [h.simple.spread_eq hf h.cap]
  congr 1
  apply g.integral_eq
  intro i t ht
  rw [h.gap i ht.1 ht.2]

lemma len_eq (h : g.Supports x) :
    len x = g.lo * rate X + ∑ i, g.jump i * len (cut x (g i.succ)) := by
  rw [← spread_len, h.spread_eq len_bot, ← total_obj]
  rfl

lemma pair_eq [ScoreTheory X] (h : g.Supports x) (y : X) :
    pair x y = g.lo * len y + ∑ i, g.jump i * pair (ind (cut x (g i.succ))) y := by
  rw [← spread_pair, h.spread_eq (by simp)]
  simp

lemma pair_ind_eq [ScoreTheory X] (h : g.Supports x) (a : Obj X) :
    pair x (ind a) = g.lo * len a + ∑ i, g.jump i * len (cut x (g i.succ) ⊓ a) := by
  simp only [h.pair_eq, len_ind, pair_ind]
end Supports

/-- Index of last point not above `t`, after clipping. -/
def index (t : ℝ) : Fin (g.n+1) :=
  ({i | g i ≤ max g.lo t} : Finset _).max' ⟨0, by simp⟩

lemma le_index {i} {t} : i ≤ g.index t ↔ g i ≤ max g.lo t :=
  ⟨fun h => (g.strictMono.monotone h).trans (Finset.mem_filter.mp
    (show g.index t ∈ ({i | g i ≤ max g.lo t} : Finset _) from Finset.max'_mem ..)).2,
    fun h => Finset.le_max' _ i (by simpa using h)⟩

/-- Score after clipping and rounding down. -/
def snap (t : ℝ) : ℝ := g (g.index t)

lemma snap_mem (t) : g.snap t ∈ range g := mem_range_self _

lemma lo_le_snap (t) : g.lo ≤ g.snap t := g.lo_le _

lemma snap_le_hi (t) : g.snap t ≤ g.hi := g.le_hi _

lemma le_snap_iff (i : Fin g.n) {s t} (l : g i.castSucc < s) (r : s ≤ g i.succ) :
    s ≤ g.snap t ↔ g i.succ ≤ t := by
  calc
    s ≤ g.snap t ↔ g i.succ ≤ g.snap t :=
      ⟨fun h => g.succ_le (l.trans_le h), fun h => r.trans h⟩
    _ ↔ _ := by
      rw [snap, g.strictMono.le_iff_le, le_index, le_max_iff,
        or_iff_right (not_le.mpr ((g.lo_le _).trans_lt (g.lt_succ i)))]

lemma monotone_snap : Monotone g.snap :=
  fun _ _ h => g.strictMono.monotone (g.le_index.mpr
    ((g.le_index.mp le_rfl).trans (by gcongr)))

variable [CutTheory X] {D : Set X} {x : X}

lemma round_mem [ScoreTheory X] (h : MaxFlat D) (hx : x ∈ D) : g.round x ∈ D := by
  apply h.of_cuts
  exact (g.supports_round x).cases_cut h.patch.top_mem h.patch.bot_mem
    fun i => by rw [cut_round]; exact h.cut_mem hx _

lemma round_score {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw D μ c)
    (hx : x ∈ D) (hy : g.round x ∈ D) :
    ∀ᵐ ω ∂μ, ω (g.round x) = g.snap (ω x) := by
  have e (t : ℝ) : ∀ᵐ ω ∂μ, t ≤ ω (g.round x) ↔ t ≤ g.snap (ω x) := by
    have k := h.seen_cut hy t
    cases t using g.cases with
    | lo l =>
      rw [(g.supports_round x).lo l] at k
      filter_upwards [h.seen_top.symm.trans k] with ω hw using
        iff_of_true ((Iff.of_eq hw).mp (mem_univ ω)) (l.trans (g.lo_le_snap _))
    | hi l =>
      rw [(g.supports_round x).hi l] at k
      filter_upwards [k.symm.trans h.seen_bot] with ω hw using
        iff_of_false (fun hm => (Iff.of_eq hw).mp hm) (not_le.mpr ((g.snap_le_hi _).trans_lt l))
    | gap i l r =>
      rw [(g.supports_round x).gap i l r, cut_round] at k
      filter_upwards [k.symm.trans (h.seen_cut hx _)] with ω hw using
        (Iff.of_eq hw).trans (g.le_snap_iff i l r).symm
  filter_upwards [ae_all_iff.mpr fun q : ℚ => e q] with ω hw
  apply le_antisymm <;> by_contra! lt <;> obtain ⟨q,l,r⟩ := exists_rat_btwn lt
  · exact l.not_ge ((hw q).mp r.le)
  · exact l.not_ge ((hw q).mpr r.le)

variable {g}

lemma Supports.score_mem (p : g.Supports x) {μ : Measure (X → ℝ)} {c : ℝ}
    (h : ScoreLaw D μ c) (hx : x ∈ D) : ∀ᵐ ω ∂μ, ω x ∈ range g := by
  have e := g.round_score h hx (p.round.symm ▸ hx)
  rw [p.round] at e
  exact e.mono fun ω h => h.symm ▸ g.snap_mem _

lemma Supports.ae_mem [ScoreTheory X] (p : g.Supports x) :
    ∀ᵐ t ∂displ 0 x, t ∈ range g := by
  obtain ⟨D,hd,hx,_⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,h⟩ := hd.scores
  rw [← show μ.map (fun ω => ω x) = displ 0 x by simpa using h.map_eval hx]
  rw [ae_map_iff]
  · exact p.score_mem h hx
  · exact (measurable_pi_apply x).aemeasurable
  · exact (finite_range g.val).measurableSet

lemma supports_of_ae (h : ∀ᵐ t ∂displ 0 x, t ∈ range g) :
    g.Supports x := by
  intro s t hst
  have e : len (cut x s) = len (cut x t) := by
    simp only [← tail_displ]
    apply measureReal_congr
    filter_upwards [h] with r hr
    obtain ⟨i,rfl⟩ := hr
    exact propext (hst i)
  rcases le_total s t with k|k
  · exact (eq_of_len_eq (antitone_cut x k) e.symm).symm
  · exact eq_of_len_eq (antitone_cut x k) e

lemma exists_range {S : Set ℝ} (hs : S.Finite) (hn : S.Nonempty) : ∃ g : Levels, range g = S := by
  let := hs.fintype
  have := hn.coe_sort
  obtain ⟨n, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := S)).ne'
  let e := Fintype.orderIsoFinOfCardEq S hk
  refine ⟨⟨n, fun i => e i, e.strictMono⟩, subset_antisymm (range_subset_iff.mpr
    (fun i => (e i).property)) (fun x hx => ⟨e.symm ⟨x,hx⟩, ?_⟩)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)

end Levels

variable [CutTheory X] [ScoreTheory X]

lemma Simple.levels {x : X} (h : Simple x) : ∃ g : Levels, g.Supports x := by
  obtain ⟨S, hs⟩ := h.finite_displ
  obtain ⟨g, hg⟩ := Levels.exists_range (S.finite_toSet.insert 0) (insert_nonempty ..)
  exact ⟨g, Levels.supports_of_ae (by rw [hg]; exact hs.mono fun _ => Or.inr)⟩

lemma exists_common_levels {ι : Type*} [Finite ι] {x : ι → X} (h : ∀ i, Simple (x i)) :
    ∃ g : Levels, ∀ i, g.Supports (x i) := by
  choose f hf using fun i => (h i).levels
  obtain ⟨g, hg⟩ := Levels.exists_range
    ((finite_iUnion fun i => finite_range (f i)).insert 0) (insert_nonempty ..)
  exact ⟨g, fun i => (hf i).mono (by
    rw [hg]
    exact (subset_iUnion (fun j => range (f j)) i).trans (subset_insert ..))⟩

end OAI.NumberTheory.ShaFiniteness
