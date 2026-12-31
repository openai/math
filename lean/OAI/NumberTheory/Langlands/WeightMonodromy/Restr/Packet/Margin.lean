module

public import OAI.NumberTheory.Langlands.Space
public import OAI.NumberTheory.Langlands.Grid.Cogrid
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.PairOverlap
import OAI.NumberTheory.Langlands.Grid.CogridDistrib
import OAI.NumberTheory.Langlands.IsRamp.RampLaw
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Geometry of profiles within the anchor margin

On their order ideal the mark is an exact lattice embedding. Cues
under one fitting envelope are co-gridded. Equal-order cues on bands
have pair equal to 1/3 of the overlap mass.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Fold Set

variable {K P : GField} {r : Request K P} {s : Press r}
  {W : ℝ} {x y : StepProfile K.G}
  (hs : s.Law)

include hs

lemma Press.Law.mark_mono (W) : Monotone (s.ink.mark W) :=
  fun _ _ h => sup_eq_right.mp (by rw [← hs.paint.join, sup_eq_right.mpr h])

namespace FitsPeak
variable [OrbitLaw]

lemma rk_mark (hx : FitsPeak s W x) : rk (s.ink.mark W x) = x.mass :=
  (hs.paint.paints s.star).len (by rw [hs.phase]; exact hx.cost hs)

lemma left (h : FitsPeak s W (x ⊔ y)) : FitsPeak s W x := h.mono hs le_sup_left
lemma right (h : FitsPeak s W (x ⊔ y)) : FitsPeak s W y := h.mono hs le_sup_right

lemma mark_inf (h : FitsPeak s W (x ⊔ y)) :
    s.ink.mark W (x ⊓ y) = s.ink.mark W x ⊓ s.ink.mark W y := by
  apply eq_of_le_of_rk_ge (le_inf (hs.mark_mono W inf_le_left) (hs.mark_mono W inf_le_right))
  have e := rk_sup_add_rk_inf (s.ink.mark W x) (s.ink.mark W y)
  rw [← hs.paint.join,h.rk_mark hs,(h.left hs).rk_mark hs,(h.right hs).rk_mark hs,
    ← x.mass_sup_add_inf y] at e
  rw [((h.left hs).mono hs inf_le_left).rk_mark hs]
  exact (add_left_cancel e).le

lemma apart (h : FitsPeak s W (x ⊔ y)) (hd : Disjoint x y) :
    s.ink.mark W x ⊓ s.ink.mark W y = ⊥ := by
  rw [← h.mark_inf hs,hd.eq_bot]
  exact hs.paint.zero _

omit hs [OrbitLaw] in
private lemma down (x : StepProfile K.G) {u : ℝ} (hu : u ≤ 1) : x.scale u ≤ x :=
  (StepProfile.scale_mono le_rfl hu).trans x.scale_one.le

lemma ramp (h : FitsPeak s W x) : IsRamp (s.ink.stroke W x) x.mass := by
  refine ⟨fun _ _ _ _ hu => hs.mark_mono W (StepProfile.scale_mono le_rfl hu), ?_⟩
  intro t ht
  rw [Ink.stroke,(h.mono hs (down _ ht.2)).rk_mark hs,StepProfile.mass_scale,
    max_eq_left ht.1,mul_comm]

lemma ge (h : FitsPeak s W x) (t : ℝ) :
    (s.ink.cue W x).ge t = if t ≤ 0 then ⊤ else s.ink.mark W (x.scale (1-t)) := by
  rw [Ink.cue]
  split
  · apply top_unique
    refine le_trans ?_ ((Score.ramp_nonneg _) t)
    simp [Score.ge_constant,Score.zero_def, *]
  · rcases le_or_gt t 1 with ht|ht
    · simpa only [sub_sub_cancel] using!
        (h.ramp hs).ge (t:=1-t) ⟨by linarith,by linarith⟩
    · rw [show x.scale (1-t) = 0 from by ext; simp [ht.le],hs.paint.zero]
      apply bot_unique
      simpa [Score.gt_ramp_one] using (Score.ramp (s.ink.stroke W x)).ge_le_gt ht

lemma gt (h : FitsPeak s W x) {t : ℝ} (ht : 0 ≤ t) :
    (s.ink.cue W x).gt t = s.ink.mark W (x.scale (1-t)) := by
  rcases le_or_gt t 1 with h1|h1
  · rw [Ink.cue]
    simpa only [sub_sub_cancel] using!
      (h.ramp hs).gt (t:=1-t) ⟨by linarith,by linarith⟩
  · rw [show x.scale (1-t) = 0 from by ext; simp [h1.le],hs.paint.zero]
    apply bot_unique
    simpa [Ink.cue,Score.gt_ramp_one] using (s.ink.cue W x).gt_antitone h1.le

lemma support (h : FitsPeak s W x) : (s.ink.cue W x).gt 0 = s.ink.mark W x := by
  simp [h.gt hs]

lemma grid (h : FitsPeak s W x) {ι : Type} [Finite ι]
    (F : ι → Score (Sb (s.R.gen (s.tile W))))
    (hF : ∀ i, ∃ z ≤ x, F i = s.ink.cue W z) : Grid.Cogrid F := by
  refine Grid.Cogrid.of_levels (fun z => s.ink.mark W (x ⊓ z)) ?_ ?_ ?_
  · intro a b
    rw [inf_sup_left,hs.paint.join]
  · intro a b
    rw [← (h.mono hs (sup_le inf_le_left inf_le_left)).mark_inf hs]
    congr 1; ac_rfl
  intro i t
  obtain ⟨z,hz,eq⟩ := hF i
  rw [eq,(h.mono hs hz).ge hs]
  split
  · exact Or.inr rfl
  · refine Or.inl ⟨z.scale (1-t), ?_⟩
    dsimp only
    rw [inf_eq_right.mpr ((down _ (by linarith)).trans hz)]

omit [OrbitLaw] in
lemma cue_sup : s.ink.cue W (x ⊔ y) = s.ink.cue W x ⊔ s.ink.cue W y := by
  rw [Ink.cue,Ink.cue,Ink.cue,← Score.ramp_sup]
  congr 1
  funext t
  simp only [Ink.stroke,Pi.sup_apply, ← hs.paint.join]
  congr 1
  ext
  simp
  exact mul_max_of_nonneg _ _ (le_max_right ..)

lemma cue_inf (h : FitsPeak s W (x ⊔ y)) :
    s.ink.cue W (x ⊓ y) = s.ink.cue W x ⊓ s.ink.cue W y := by
  ext t : 2
  rw [Score.ge_inf,((h.left hs).mono hs inf_le_left).ge hs,(h.left hs).ge hs,(h.right hs).ge hs]
  split
  · simp
  rename_i ht
  have ha : 1-t ≤ 1 := by linarith
  rw [← (h.mono hs (sup_le_sup (down _ ha) (down _ ha))).mark_inf hs]
  congr 1
  ext
  simp
  exact mul_min_of_nonneg _ _ (le_max_right ..)

lemma apart_cue (h : FitsPeak s W (x ⊔ y)) (hd : Disjoint x y) :
    (s.ink.cue W x).gt 0 ⊓ (s.ink.cue W y).gt 0 = ⊥ := by
  rw [(h.left hs).support hs,(h.right hs).support hs,h.apart hs hd]

lemma cue_add (h : FitsPeak s W (x ⊔ y)) (hd : Disjoint x y) :
    s.ink.cue W (x ⊔ y) = s.ink.cue W x + s.ink.cue W y := by
  rw [cue_sup hs]
  exact Score.sup_of_apart (Score.ramp_nonneg _) (Score.ramp_nonneg _) (h.apart_cue hs hd)

lemma pair_zero (h : FitsPeak s W (x ⊔ y)) (hd : Disjoint x y) :
    (s.ink.cue W x).pair (s.ink.cue W y) = 0 :=
  Score.pair_of_apart (Score.ramp_nonneg _) (Score.ramp_nonneg _) (h.apart_cue hs hd)

variable {I J : Band K.G} {w : ℝ}

private lemma agree (h : FitsPeak s W (I.profile w ⊔ J.profile w)) (t : ℝ) (ht : 0 < t) :
    (s.ink.cue W (I.profile w)).gt t ⊓ (s.ink.cue W (J.profile w)).gt 0 ≤
      (s.ink.cue W (J.profile w)).gt t := by
  rw [(h.left hs).gt hs ht.le,(h.right hs).support hs,(h.right hs).gt hs ht.le,
    ← (h.mono hs (sup_le_sup (down _ (by linarith)) le_rfl)).mark_inf hs]
  apply hs.mark_mono
  intro u g
  simp only [StepProfile.inf_apply,StepProfile.scale_apply,Band.profile_apply]
  split_ifs <;> simp [mul_nonneg]

lemma pair (h : FitsPeak s W (I.profile w ⊔ J.profile w)) :
    (s.ink.cue W (I.profile w)).pair (s.ink.cue W (J.profile w)) =
      ((I ⊓ J).profile w).mass / 3 := by
  rw [Score.pair_overlap _ _ (h.agree hs) (agree hs (by rwa [sup_comm])),
    ← h.cue_inf hs,Band.profile_inf]
  · exact (((h.left hs).mono hs inf_le_left).ramp hs).pair_self
  all_goals exact Score.ramp_nonneg _

lemma lower_pair (hx : FitsPeak s W x) (hy : FitsPeak s W y)
    {u : ℝ} (h : x ≤ y.scale u) :
    (s.ink.cue W x).mean * (1-u) ≤ (s.ink.cue W y).pair (s.ink.cue W x) := by
  refine Score.footprint_bound (g:=s.ink.cue W x) (f:=s.ink.cue W y)
    (Score.ramp_nonneg _) (Score.ramp_bounded _).l2
    (Score.ramp_bounded _).l2 ?_
  rw [hx.support hs,hy.ge hs,sub_sub_cancel]
  split
  · exact le_top
  exact hs.mark_mono W h

lemma rank_direct {ι : Type} [Fintype ι] (z : ι → StepProfile K.G)
    (h : FitsPeak s W (∑ i, z i)) (hd : Pairwise fun i j => Disjoint (z i) (z j)) :
    rk (⨆ i, s.ink.mark W (z i)) = ∑ i, rk (s.ink.mark W (z i)) := by
  have e (S : Finset ι) : s.ink.mark W (S.sup z) = S.sup fun i => s.ink.mark W (z i) := by
    classical
    induction S using Finset.induction with
    | empty => simpa using! hs.paint.zero W
    | insert i S _ ih => simp [hs.paint.join,ih]
  have hi (i) : z i ≤ ∑ i, z i := Finset.single_le_sum
    (fun _ _ => zero_le) (Finset.mem_univ i)
  have hh := h.mono hs (show Finset.univ.sup z ≤ _ from Finset.sup_le (fun _ _ => hi _))
  have e' := e Finset.univ
  rw [Finset.sup_eq_iSup (β := Sb _)] at e'
  simp only [Finset.mem_univ,iSup_true] at e'
  rw [← e',hh.rk_mark hs,StepProfile.mass_finset_sup (f := z) (fun _ _ _ _ ne => hd ne)]
  exact Finset.sum_congr rfl (fun i _ => ((h.mono hs (hi i)).rk_mark hs).symm)

end FitsPeak
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
