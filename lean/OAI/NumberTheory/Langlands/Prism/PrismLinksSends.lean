module

public import OAI.NumberTheory.Langlands.Prism.PrismLinks
public import OAI.NumberTheory.Langlands.LimitLid
public import OAI.NumberTheory.Langlands.ScoreLimit
import OAI.NumberTheory.Langlands.BT.Dimmer.DimmerRestrict
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Specialization through restriction or caps

Lower-bound direction, using only generation by strips. In particular
we can work under a score-limit relation without imposing upper
tail moments.
-/

namespace OAI.NumberTheory.Langlands.Prism
open BT Filter Topology

section

variable {L M X Y : Type*}
  [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
  [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y] {o : X} {p : Y}
  [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y] [CompleteSpace Y]
  {P : Prism L o} {Q : Prism M p} {e : M → L} {d : BT.Dimmer o p}

public lemma Dims.restrict_strip (h : Dims P Q e d) (a b : ℝ) (v : M) :
    d.restrict (P.strip a b (e v)) = Q.strip a b v := by
  unfold strip
  split
  case isTrue hab =>
    let f : Frame := ⟨a, ⟨_, hab⟩⟩
    change d.restrict (f.make (P.rect f.w (e v))) = f.make (Q.rect f.w v)
    rw [d.restrict_make, ← h, d.pull_emb]
  · rw [d.restrict_shift, d.restrict_base]

public lemma Dims.le_restrict (h : Dims P Q e d)
    {f g x y} (hf : P.Sends f x) (hg : Q.Sends g y)
    (hle : ∀ b, e (g.ge b) ≤ f.ge b) :
    y ≤ d.restrict x := by
  have := BTMetric.topologicalLattice X
  have := BTMetric.orderClosedTopology Y
  have ht : Tendsto (fun t => d.restrict (x ⊔ chop o x t)) atTop (𝓝 (d.restrict x)) := by
    apply (d.continuous_restrict.tendsto x).comp
    simpa using (tendsto_const_nhds (x := x)).sup_nhds (tendsto_chop o x)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun t =>
    le_sup_left.trans ((hg (-t)).2 ?_))
  rintro _ ⟨b,rfl⟩
  dsimp only
  rw [← h.restrict_strip]
  refine d.monotone_restrict ((le_trans ?_ ((hf (-t)).1 (Set.mem_range_self b))).trans
    (sup_le_sup le_rfl (le_chop ..)))
  unfold strip
  split
  · exact shift_mono (P.rect_mono _ (hle b)) le_rfl
  · exact le_rfl

end

variable {I : Type*} {U : UFrame I} {c : I → ℝ}
  {L : I → Type*} {M : Type*} {X : I → Type*} {Y : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [CompleteLattice M] [Ranked M]
  [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
  [Lattice Y] [Ranked Y] [BT Y] {o : ∀ i, X i} {p : Y}
  {P : ∀ i, Prism (L i) (o i)} {Q : Prism M p} {R : RankLimit U L c M}
  {T : BTLimit U o c p} {f : ∀ i, Score (L i)} {x : ∀ i, X i}

private lemma strip_frames (a b)
    (v : ∀ i, L i) :
    StdBound U o (fun i => (P i).strip a b (v i)) := by
  unfold strip
  by_cases hab : 0 < b - a
  · simp only [dite_eq_left hab]
    let f : Frame := ⟨a, ⟨_, hab⟩⟩
    exact ⟨f, .of_forall fun i => Frame.has_make ((P i).rect f.w (v i))⟩
  · simp only [dite_eq_right hab]
    exact (StdBound.self ..).shift a

public lemma Limits.lim_strip (h : Limits P Q R T) (a b) (v) :
    T.lim (fun i => (P i).strip a b (v i)) = Q.strip a b (R v) := by
  unfold strip
  by_cases hab : 0 < b - a
  · simp only [dite_eq_left hab]
    let f : Frame := ⟨a, ⟨_, hab⟩⟩
    exact (T.lim_make f (fun i => (P i).rect f.w (v i))).trans (congrArg f.make (h _ _))
  · simp only [dite_eq_right hab]
    exact T.lim_scalar a

private lemma Limits.strip_cap (h : Limits P Q R T)
    (hf : ∀ᶠ i in U.f, (P i).Sends (f i) (x i))
    {t b} (ht : 0 ≤ t) (hb : b ≤ t) :
    Q.strip 0 b (R (fun i => (f i).ge b)) ≤ T.cap t x := by
  rw [← h.lim_strip]
  refine T.mono (strip_frames ..) (.lid o ht x) ?_
  filter_upwards [hf] with i hi
  refine le_inf (((hi 0).1 (Set.mem_range_self b)).trans ?_) ?_
  · rw [shift_zero, sup_comm]
  · unfold strip
    split
    · rw [shift_zero]
      apply le_trans (RankIcc.upper _)
      exact shift_mono_right _ (by simpa)
    · exact shift_mono_right _ ht

variable [CutOK M] {g : Score M} {y : Y}

private lemma floor_bot (Q : Prism M p) (w) : (Q.rect w ⊥).val.val = p := by
  refine (eq_of_le_of_rk_ge (Q.rect w ⊥).val.lower ?_).symm
  have h := BTWin.len_eq (Q.rect w ⊥)
  rw [rk_rect, rk_bot, mul_zero] at h
  exact (sub_eq_zero.mp h.symm).le

private lemma Limits.le_shift_cap (h : Limits P Q R T)
    (hf : ∀ᶠ i in U.f, (P i).Sends (f i) (x i))
    (hg : Q.Sends g y) (hs : R.HasScore f g)
    {t : ℝ} (ht : 0 ≤ t) (hbound : g ≤ .constant t)
    {ε : ℝ} (he : 0 < ε) :
    y ≤ shift (T.cap t x) ε := by
  apply le_sup_left.trans ((hg ε).2 ?_)
  rintro _ ⟨b,rfl⟩
  dsimp only
  unfold strip
  split
  · apply shift_mono_left
    by_cases hb : b ≤ t
    · have hl := h.strip_cap hf ht ((sub_le_self b he.le).trans hb)
      simp only [strip, sub_zero] at hl
      rw [dite_eq_left (by assumption), shift_zero] at hl
      apply le_trans _ hl
      have mono {u v : PosReal} (heq : u.val = v.val) {y z} (h : y ≤ z) :
          (Q.rect u y).val.val ≤ (Q.rect v z).val.val := by
        cases Subtype.ext heq
        exact Q.rect_mono u h
      exact mono (sub_zero _).symm ((g.ge_le_gt (sub_lt_self b he)).trans (hs.lower _))
    · have hbot := Score.le_def.mp hbound b
      rw [Score.ge_constant, ite_eq_right hb] at hbot
      rw [bot_unique hbot, floor_bot]
      exact (T.cap_mem ht _).1
  · exact shift_mono_left _ (T.cap_mem ht _).1

public lemma Limits.inf_le_cap (h : Limits P Q R T)
    (hf : ∀ᶠ i in U.f, (P i).Sends (f i) (x i))
    (hg : Q.Sends g y) (hs : R.HasScore f g) (hb : g.Bounded)
    {t} (ht : 0 ≤ t) :
    y ⊓ shift p t ≤ T.cap t x := by
  obtain ⟨a,b,_,hb⟩ := hb
  have ht' := ht.trans (le_max_left t b)
  rw [T.cap_clip (le_max_left _ b) ht']
  refine inf_le_inf ?_ le_rfl
  suffices gap y (shift (T.cap (max t b) x) 0) = 0 by
    rwa [shift_zero, gap_eq_zero] at this
  apply tendsto_nhds_unique
    ((continuous_gap_shift y (T.cap (max t b) x)).continuousWithinAt
      (s := Set.Ioi 0) (x := 0))
  exact tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun ε he =>
    (gap_eq_zero.mpr (h.le_shift_cap hf hg hs ht'
      (hb.trans (Score.constant_mono (le_max_right ..))) he)).symm)

end OAI.NumberTheory.Langlands.Prism
