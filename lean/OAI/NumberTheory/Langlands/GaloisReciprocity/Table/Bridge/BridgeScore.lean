module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bridge
public import OAI.NumberTheory.Langlands.Biscore.Biscore
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Topology.Algebra.Group.Order
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Transfer of compound score identities
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Bridge

open RankMetric Filter MeasureTheory

/-! Strict sum cuts as joins, closed sum cuts as meets. -/
section

open Set
variable {M : Type*} [CompleteLattice M] [Ranked M] [CutOK M] (f g : Score M) (t : ℝ)

lemma add_gt :
    (f+g).gt t = ⨆ q : ℚ, f.gt q ⊓ g.gt (t-q) := by
  have a := f.realizes_fst g
  have b := f.realizes_snd g
  rw [← (a.add b).cut_gt]
  have e : {w : ℝ × ℝ | t < w.1 + w.2} =
      ⋃ q : ℚ, {w | ↑q < w.1} ∩ {w | t-↑q < w.2} := by
    ext w
    simp only [mem_ofPred, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨q,l,r⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr h)
      exact ⟨q,r,by linarith⟩
    · rintro ⟨_,_,_⟩; linarith
  rw [e, Grid.cut_iUnion _ (fun _ => (a.event_gt _).inter (b.event_gt _))]
  refine iSup_congr fun q => ?_
  rw [Grid.cut_inter _ (a.event_gt _) (b.event_gt _), a.cut_gt, b.cut_gt]

lemma add_ge :
    (f+g).ge t = ⨅ q : ℚ, f.ge q ⊔ g.ge (t-q) := by
  have a := f.realizes_fst g
  have b := f.realizes_snd g
  rw [← (a.add b).cut_ge]
  have e : {w : ℝ × ℝ | t ≤ w.1 + w.2} =
      ⋂ q : ℚ, {w | ↑q ≤ w.1} ∪ {w | t-↑q ≤ w.2} := by
    ext w
    simp only [mem_ofPred, mem_iInter, mem_union]
    constructor
    · intro h q; by_cases l : ↑q ≤ w.1
      · exact Or.inl l
      exact Or.inr (by linarith)
    · intro h
      by_contra! l
      obtain ⟨q,_,_⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr l)
      cases h q <;> linarith
  rw [e, Grid.cut_iInter _ (fun _ => (a.event_ge _).union (b.event_ge _))]
  refine iInf_congr fun q => ?_
  rw [Grid.cut_union _ (a.event_ge _) (b.event_ge _), a.cut_ge, b.cut_ge]

end

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [CompleteLattice M] [Ranked M]

attribute [local instance] Ranked.metricSpace

variable (T : Bridge L M)

/-- The family F transports to f. -/
structure Carries (F : ∀ i, Score (L i)) (f : Score M) : Prop where
  low (t) : T.Low (fun i => (F i).gt t) (f.gt t)
  high (t) : T.High (fun i => (F i).ge t) (f.ge t)

include T in
lemma inhabited [CutOK M] : Nonempty I := by
  by_contra he
  have z := T.rk_ge (t:=1) T.bot (fun i => (he ⟨i⟩).elim)
  rw [rk_bot] at z
  exact not_le_of_gt zero_lt_one z

namespace Carries

variable {T} {F G : ∀ i, Score (L i)} {f g : Score M}

lemma le (h : T.Carries F f) (k : T.Carries G g) (e : ∀ i, F i ≤ G i) : f ≤ g := by
  intro t
  rw [g.ge_eq]
  refine le_iInf₂ fun s st => (f.ge_le_gt st).trans ?_
  exact (h.low s).le (k.high s) (fun i => ((F i).gt_le_ge s).trans (e i s))

lemma eq (h : T.Carries F f) (k : T.Carries G g) (e : ∀ i, F i = G i) : f = g :=
  le_antisymm (h.le k fun _ => (e _).le) (k.le h fun _ => (e _).ge)

variable [CutOK M]

lemma of_ge (h : ∀ t, T.Has (fun i => (F i).ge t) (f.ge t)) : T.Carries F f where
  high t := (h t).high
  low t := by
    rw [Score.gt, iSup_subtype']
    exact low_iSup fun s => (h s).low.weaken (fun _ => Score.ge_le_gt _ s.property)

lemma zero (T : Bridge L M) : T.Carries (fun _ => 0) 0 := by
  apply of_ge
  intro t
  simp only [Score.zero_def, Score.ge_constant]
  split
  · exact T.top
  · exact T.bot

variable [∀ i, CutOK (L i)]

lemma add (h : T.Carries F f) (k : T.Carries G g) :
    T.Carries (fun i => F i + G i) (f+g) where
  low t := by
    rw [add_gt]
    exact low_iSup fun q => ((h.low q).inf (k.low (t-q))).weaken (fun i => by
      rw [add_gt]; exact le_iSup_of_le q le_rfl)
  high t := by
    rw [add_ge]
    exact high_iInf fun q => ((h.high q).sup (k.high (t-q))).weaken (fun i => by
      rw [add_ge]; exact iInf_le_of_le q le_rfl)

omit [∀ i, CutOK (L i)] in
lemma scale (h : T.Carries F f) (a) :
    T.Carries (fun i => (F i).scale a) (f.scale a) := by
  rcases lt_or_ge 0 a with ha | ha
  · constructor
    · simpa only [Score.gt_scale _ ha] using (fun t => h.low (t/a))
    · simpa only [Score.ge_scale _ ha] using (fun t => h.high (t/a))
  simp only [Score.scale_neg_or_zero _ ha]
  exact zero _

lemma law (h : T.Carries F f) {μ} (e : ∀ i, (F i).law = μ) : f.law = μ := by
  let i := T.inhabited.some
  rw [← e i]
  apply Measure.ext_of_Ici
  intro t
  rw [← ofReal_measureReal (μ:=f.law), ← ofReal_measureReal (μ:=(F i).law),
    f.law_real_Ici, (F i).law_real_Ici]
  congr 1
  refine le_antisymm ?_ ((h.high t).rk_ge (fun j => by
    rw [← Score.law_real_Ici, ← Score.law_real_Ici, e i, e j]))
  apply le_of_tendsto_of_tendsto' (continuous_rk.continuousAt.tendsto.comp (f.tendsto_gt_left t))
    (continuous_rk.continuousAt.tendsto.comp ((F i).tendsto_gt_left t))
  exact fun s => (h.low s).rk_le (fun j => by
    rw [Function.comp_apply, ← Score.law_real_Ioi, ← Score.law_real_Ioi, e i, e j])

end Carries

variable [CutOK M] [∀ i, CutOK (L i)]

structure Both (P : ∀ i, Biscore (L i)) (p : Biscore M) : Prop where
  pos : T.Carries (fun i => (P i).pos) p.pos
  neg : T.Carries (fun i => (P i).neg) p.neg

variable {T} {P Q : ∀ i, Biscore (L i)} {p q : Biscore M}

lemma Both.respects (h : T.Both P p) {F f} (k : T.Carries F f)
    (e : ∀ i, (P i).Respects (F i)) : p.Respects f := by
  have d (a b) : f.gt a ≤ f.ge a ⊓ p.pos.ge b ⊔ f.ge a ⊓ p.neg.ge (-b) :=
    (k.low a).le (((k.high a).inf (h.pos.high b)).sup ((k.high a).inf (h.neg.high (-b))))
      fun i => ((F i).gt_le_ge a).trans (((e i a b).symm.le).trans
        (sup_le_sup le_rfl (inf_le_inf le_rfl ((P i).neg.gt_le_ge _))))
  intro a b
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_const_nhds.inf_nhds (p.pos.tendsto_ge_left b)).sup_nhds
      (tendsto_const_nhds.inf_nhds ((p.neg.tendsto_ge_right _).comp tendsto_neg_nhdsLT)))
  intro s
  exact le_of_tendsto_of_tendsto' (f.tendsto_gt_left a)
    (((f.tendsto_ge_left a).inf_nhds tendsto_const_nhds).sup_nhds
      ((f.tendsto_ge_left a).inf_nhds tendsto_const_nhds)) (fun t => d t s)

lemma Both.comm (h : T.Both P p) (k : T.Both Q q)
    (e : ∀ i, (P i).Comm (Q i)) : p.Comm q :=
  ⟨h.respects k.pos (fun i => (e i).1), h.respects k.neg (fun i => (e i).2)⟩

lemma exists_matching {X : Type*} [CompleteLattice X] [Ranked X] [CutOK X]
    (F : Score X) (x : ℝ → M) (m : Antitone x) (e : ∀ t, rk (x t) = rk (F.ge t))
    (top : rk (⊤ : M) = rk (⊤ : X)) : ∃ f : Score M, f.ge = x := by
  refine ⟨⟨x, ?_, ?_, ?_⟩,rfl⟩
  · intro t
    apply eq_of_le_of_rk_ge (le_iInf₂ fun _ h => m h.le)
    rw [e]
    apply ge_of_tendsto (continuous_rk.continuousAt.tendsto.comp (F.tendsto_ge_left t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rk_mono (iInf₂_le s hs)).trans_eq (e s)
  · apply eq_of_le_of_rk_ge le_top
    rw [top]
    apply le_of_tendsto (continuous_rk.continuousAt.tendsto.comp F.tendsto_ge_atBot)
    exact .of_forall fun t => (e t).symm.trans_le (rk_mono (le_iSup x t))
  · symm
    apply eq_of_le_of_rk_ge bot_le
    rw [rk_bot, ← rk_bot (α := X)]
    apply ge_of_tendsto (continuous_rk.continuousAt.tendsto.comp F.tendsto_ge_atTop)
    exact .of_forall fun t => (rk_mono (iInf_le x t)).trans_eq (e t)

lemma exists_score {F : ∀ i, Score (L i)} (x : ℝ → M)
    (h : ∀ t, T.Has (fun i => (F i).ge t) (x t))
    (e : ∀ i j, (F i).law = (F j).law)
    (top : ∀ i, rk (⊤ : M) = rk (⊤ : L i)) :
    ∃ f, T.Carries F f ∧ f.ge = x := by
  let i := T.inhabited.some
  have m : Antitone x := fun _ _ l => T.le (h _) (h _) (fun _ => Score.ge_antitone _ l)
  have r (t) : rk (x t) = rk ((F i).ge t) := by
    have r (j) : rk ((F j).ge t) = rk ((F i).ge t) := by
      rw [← Score.law_real_Ici, ← Score.law_real_Ici, e j i]
    exact le_antisymm (T.rk_le (h t) fun j => (r j).le) (T.rk_ge (h t) fun j => (r j).ge)
  obtain ⟨f,rfl⟩ := exists_matching (F i) x m r (top i)
  exact ⟨f,.of_ge h,rfl⟩

end Bridge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
