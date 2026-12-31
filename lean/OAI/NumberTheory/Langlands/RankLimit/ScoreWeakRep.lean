module

public import OAI.NumberTheory.Langlands.ScoreRep
import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.MeasureTheory.Langlands.WeakScaled.WeakIntegral
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Limits of scores with bounded second moments

A weaker notion than `Rep`: second moments need only stay bounded. Here we give existence.
-/

@[expose] public section

open Filter hiding map_top
open MeasureTheory Set Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [CompleteLattice M] [Ranked M]
  {R : RankLimit U L c M}

/-- Weak representative: bounded second moments plus convergence on levels.
Not a reference to a linear weak topology. -/
structure WeakRep (R : RankLimit U L c M) (f : ∀ i, Score2 (L i)) (F : Score2 M) : Prop where
  hasScore : R.HasScore (fun i => f i) F
  sl2Bounded : U.SL2Bounded c f

variable {f g : ∀ i, Score2 (L i)} {F G : Score2 M}

lemma WeakRep.unique (hf : R.WeakRep f F) (hg : R.WeakRep f G) : F = G :=
  Score2.toScore_injective (hf.hasScore.unique hg.hasScore)

lemma Rep.weak (hf : R.Rep f F) : R.WeakRep f F :=
  ⟨hf.hasScore, hf.sl2Bounded⟩

variable [∀ i, CutOK (L i)] [CutOK M]

private lemma tail (H : Score2 M) (t : ℝ) (ht : 1 ≤ t) :
    t * rk (H.ge t) ≤ H.pair H ∧ t * (rk (⊤ : M) - rk (H.ge (-t))) ≤ H.pair H := by
  have h : 0 ≤ t := zero_le_one.trans ht
  have both (s : Set ℝ) (hs : ∀ x ∈ s, t ≤ |x|) :
      t * H.law.real s ≤ H.pair H := by
    rw [Score.pair_self_eq_integral]
    have hi : Integrable (fun x => x^2) H.law := H.l2
    refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall (fun x => sq_nonneg x)) hi t)
    apply mul_le_mul_of_nonneg_left _ h
    refine measureReal_mono (fun x hx => show t ≤ x^2 from ?_)
    exact (show t ≤ t^2 by nlinarith).trans (sq_le_sq.mpr ((abs_of_nonneg h).le.trans (hs x hx)))
  have upper := both (Ici t) (fun x hx => le_trans hx (le_abs_self x))
  have lower := both (Ici (-t))ᶜ (fun x hx =>
    (le_neg.mpr (lt_of_not_ge (show ¬-t ≤ x from hx)).le).trans (neg_le_abs x))
  rw [Score.law_real_Ici] at upper
  rw [measureReal_compl measurableSet_Ici, Score.law_real_Ici, Score.law_real_univ] at lower
  exact ⟨upper, lower⟩

private lemma nonpos {x C : ℝ} (h : ∀ t : ℝ, 1 ≤ t → t * x ≤ C) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨t,ht⟩ := exists_gt (max 1 (C/x))
  have h' := max_lt_iff.mp ht
  exact (h t h'.1.le).not_gt ((div_lt_iff₀ hx).mp h'.2)

lemma hasScore_of_sl2Bounded (R : RankLimit U L c M) (hf : U.SL2Bounded c f) :
    R.HasScore (fun i => f i) (R.score (fun i => f i)) := by
  obtain ⟨C, he⟩ := hf
  apply R.hasScore_iff.mpr
  let x t := R (fun i => (f i).ge t)
  change (⨆ t, x t) = ⊤ ∧ (⨅ t, x t) = ⊥
  constructor
  · refine eq_of_le_of_rk_ge le_top (sub_nonpos.mp (nonpos (C := C) ?_))
    intro t ht
    have hm := rk_mono (le_iSup x (-t))
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) (zero_le_one.trans ht)).trans ?_
    have lim := R.tendsto_rk ⊤
    rw [map_top] at lim
    refine le_of_tendsto ((lim.sub (R.tendsto_rk (fun i => (f i).ge (-t)))).const_mul t) ?_
    filter_upwards [he, R.nonneg] with i hi hc
    rw [← mul_sub, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (tail (f i) t ht).2 hc).trans hi
  · symm
    refine eq_of_le_of_rk_ge bot_le ?_
    rw [rk_bot]
    apply nonpos (C := C)
    intro t ht
    have hm := rk_mono (iInf_le x t)
    refine (mul_le_mul_of_nonneg_left hm (zero_le_one.trans ht)).trans ?_
    refine le_of_tendsto ((R.tendsto_rk (fun i => (f i).ge t)).const_mul t) ?_
    filter_upwards [he, R.nonneg] with i hi hc
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (tail (f i) t ht).1 hc).trans hi

lemma HasScore.lower_moment {S : Score M} (h : R.HasScore (fun i => f i) S)
    {a : ℝ} (ha : ∀ᶠ i in U.f, c i * (f i).pair (f i) ≤ a) :
    S.L2 ∧ S.pair S ≤ a := by
  simp_rw [Score.pair_self_eq_integral] at ha ⊢
  exact h.weak_law.lower (continuous_id.pow 2) sq_nonneg (fun i => (f i).l2) ha.frequently

lemma HasScore.l2 {S : Score M} (h : R.HasScore (fun i => f i) S)
    (hf : U.SL2Bounded c f) : S.L2 := by
  obtain ⟨_, ha⟩ := hf
  exact (h.lower_moment ha).1

/-- A limit in `Score2`, under uniform second moment bound. -/
noncomputable def weakScore (R : RankLimit U L c M) (hf : U.SL2Bounded c f) : Score2 M :=
  ⟨_, (R.hasScore_of_sl2Bounded hf).l2 hf⟩

lemma weakRep (R : RankLimit U L c M) (hf : U.SL2Bounded c f) :
    R.WeakRep f (R.weakScore hf) :=
  ⟨R.hasScore_of_sl2Bounded hf, hf⟩

lemma exists_weakRep (R : RankLimit U L c M) (hf : U.SL2Bounded c f) :
    ∃ F, R.WeakRep f F :=
  ⟨_, R.weakRep hf⟩

open BoundedContinuousFunction

/-- Convergence of second moments in the range bounded case. -/
lemma HasScore.moment_bounded {f : ∀ i, Score (L i)} {F : Score M}
    (hf : R.HasScore f F) (hb : U.SBounded f) :
    Tendsto (fun i => c i * (f i).pair (f i)) U.f (𝓝 (F.pair F)) := by
  obtain ⟨a,b,h⟩ := hb
  let C := max (-a) b
  let q := ofNormedAddCommGroup (fun x : ℝ => min (x^2) (C^2))
    ((continuous_id.pow 2).min continuous_const) (C^2) (fun x => by
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right ..)
  have eq (m : Measure ℝ) (hm : ∀ᵐ x ∂m, x ∈ Icc a b) :
      (∫ x, q x ∂m) = ∫ x, x^2 ∂m := by
    apply integral_congr_ae
    filter_upwards [hm] with x hx
    have hC : |x| ≤ C :=
      abs_le.mpr ⟨(neg_le.mpr (le_max_left ..)).trans hx.1, hx.2.trans (le_max_right ..)⟩
    exact min_eq_left (sq_le_sq.mpr (hC.trans (le_abs_self _)))
  rw [Score.pair_self_eq_integral, ← eq F.law (Score.ae_mem_iff.mpr (hf.inRange h))]
  refine (hf.weak_law.integral_bcf q).congr' ?_
  filter_upwards [h] with i hi
  rw [Score.pair_self_eq_integral, eq _ (Score.ae_mem_iff.mpr hi)]

lemma HasScore.rep_bounded (hf : R.HasScore (fun i => f i) F)
    (hb : U.SBounded (fun i => (f i).toScore)) :
    R.Rep f F :=
  ⟨hf, hf.moment_bounded hb⟩

lemma exists_rep_bounded (R : RankLimit U L c M) (hb : U.SBounded (fun i => (f i).toScore)) :
    ∃ F, R.Rep f F := by
  have h := R.hasScore hb
  exact ⟨⟨_, (h.bounded hb).l2⟩, h.rep_bounded hb⟩

end OAI.NumberTheory.Langlands.RankLimit
