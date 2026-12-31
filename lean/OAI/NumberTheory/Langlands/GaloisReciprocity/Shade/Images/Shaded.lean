module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shade
public import OAI.NumberTheory.Langlands.CellFrame.Blend
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Two readings of the wound slot of a clip
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Pressure _root_.MeasureTheory ProbabilityTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

open Filter Topology
open scoped RankMetric

namespace Shade.Images

variable {M : Type} [CompleteLattice M] [Ranked M] [MetricSpace M] [RankMetric M]

private lemma gap {m y z : M} {q : ℝ → M} (hy : y ≤ m) (hc : Continuous q)
    (ha : Tendsto q atBot (𝓝 ⊥)) (hb : Tendsto q atTop (𝓝 m))
    (h : ∀ t, y ≤ q t ∨ q t ≤ z) : y ≤ z := by
  have g : IsClosed {t | y ≤ q t} := isClosed_le continuous_const hc
  have g' : IsClosed {t | q t ≤ z} := isClosed_le hc continuous_const
  by_cases hl : ∀ t, y ≤ q t
  · exact (ge_of_tendsto' ha hl).trans bot_le
  by_cases hr : ∀ t, q t ≤ z
  · exact hy.trans (le_of_tendsto' hb hr)
  obtain ⟨u,hu⟩ := not_forall.mp hl
  obtain ⟨v,hv⟩ := not_forall.mp hr
  obtain ⟨_,_,a,b⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ g g'
    (fun t _ => h t) ⟨v, trivial,(h v).resolve_right hv⟩ ⟨u,trivial,(h u).resolve_left hu⟩
  exact le_trans a b


variable {s : Shade L} {f : ℝ → ℝ} {R : ℝ} {x : Score2 L}

lemma excl (h : s.Images x f R) (c : ℝ) :
    s.frame {j | c < s.y j} = ⨆ t, ⨆ (_ : c < f t), x.ge t := by
  rw [← s.frame.gt_point, ← Shade.point, h.point,x.gt_map]

variable {U : ℝ → M} {e : L → M}

omit [Ranked L] [CutOK L] [Ranked M] [MetricSpace M] [RankMetric M] in
private lemma frame_le (hU : Antitone U) (ht : e ⊤ = ⊥)
    (dist : ∀ c A B,
      U c ⊓ e (s.frame (A ∩ B)) ≤ (U c ⊓ e (s.frame A)) ⊔ (U c ⊓ e (s.frame B)))
    (c : ℝ) (A : Set s.I) (hA : ∀ j ∈ A, s.y j ≤ c) :
    U c ⊓ e (s.frame Aᶜ) ≤ ⨆ j, U (s.y j) ⊓ e (s.frame.other j) := by
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty => simp [ht]
  | @insert j A _ _ ih =>
    rw [Set.insert_eq, Set.compl_union]
    refine (dist ..).trans (sup_le ?_ (ih fun _ m => hA _ (Set.mem_insert_of_mem _ m)))
    exact le_iSup_of_le j (inf_le_inf (hU (hA _ (Set.mem_insert _ _))) le_rfl)

variable [MetricSpace L] [RankMetric L]

private lemma ge_cts (x : Score2 L) [NullSingletonClass x.law] : Continuous x.ge := by
  rw [continuous_iff_continuousAt]
  intro t
  have e : x.gt t = x.ge t := by
    refine eq_of_le_of_rk_ge (x.gt_le_ge _) ?_
    rw [← x.law_real_Ici, ← x.law_real_Ioi,measureReal_def,measureReal_def,
      measure_congr Ioi_ae_eq_Ici]
  rw [continuousAt_iff_continuous_left_right, ← continuousWithinAt_Iio_iff_Iic,
    ← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,ContinuousWithinAt]
  exact ⟨x.tendsto_ge_left _, e ▸ x.tendsto_ge_right _⟩

lemma wound (h : s.Images x f R) [NullSingletonClass x.law]
    (hU : Antitone U)
    (he : Antitone e) (ht : e ⊤ = ⊥) (hb : e ⊥ = ⊤) (hc : Continuous e)
    (dist : ∀ c A B,
      U c ⊓ e (s.frame (A ∩ B)) ≤ (U c ⊓ e (s.frame A)) ⊔ (U c ⊓ e (s.frame B))) :
    (⨆ j, U (s.y j) ⊓ e (s.frame.other j)) =
      ⨆ t, U (f t) ⊓ e (x.ge t) := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    have ct : Continuous (fun x => U (s.y j) ⊓ x) := continuous_const.inf continuous_id
    apply gap (q := fun t => U (s.y j) ⊓ e (x.ge t)) inf_le_left
      (continuous_const.inf (hc.comp (ge_cts x)))
    · simpa [Function.comp_def,ht] using (ct.tendsto _).comp
        ((hc.tendsto _).comp x.tendsto_ge_atBot)
    · simpa [Function.comp_def,hb] using (ct.tendsto _).comp
        ((hc.tendsto _).comp x.tendsto_ge_atTop)
    intro t
    rcases lt_or_ge (s.y j) (f t) with hy|hy
    · left
      refine inf_le_inf le_rfl (he ?_)
      apply le_trans (b := s.frame {i | s.y j < s.y i})
      · rw [h.excl]
        exact le_iSup₂_of_le t hy le_rfl
      · exact s.frame.mono fun i (hi : s.y j < s.y i) (e : i = j) =>
          hi.ne (congrArg _ e.symm)
    · right
      exact le_iSup_of_le t (inf_le_inf (hU hy) le_rfl)
  · refine iSup_le fun t => ?_
    have g := frame_le hU ht dist (f t) {j | f t < s.y j}ᶜ (fun _ h => not_lt.mp h)
    rw [compl_compl,h.excl] at g
    refine le_trans (inf_le_inf le_rfl (he ?_)) g
    exact iSup₂_le fun t' he => x.ge_antitone (h.mono.reflect_lt he).le

end Shade.Images
end OAI.NumberTheory.Langlands.GaloisReciprocity
