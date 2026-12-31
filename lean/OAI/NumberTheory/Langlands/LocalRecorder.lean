module

public import OAI.NumberTheory.Langlands.Recording.RecorderAPI
import OAI.NumberTheory.Langlands.Recording.Record.RecordReread
import OAI.NumberTheory.Langlands.Score.NormalizedD1
import OAI.NumberTheory.Langlands.RankHom.NormalizedMap
import OAI.NumberTheory.Langlands.Score.WidthSupport

/-! # Drift in the split case -/

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Score
open MeasureTheory

public lemma abs_sub_nmean_le_nd2 {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score L} (hf : F.L2) (hg : G.L2) :
    |F.nmean - G.nmean| ≤ F.nd2 G := by
  refine le_trans ?_ (nd1_le_nd2 hf hg)
  rw [nd1_eq_integral, nmean_eq_integral, nmean_eq_integral,
    ← (F.fst_nlaw G).map_eq, ← (F.snd_nlaw G).map_eq,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable measurable_id'.aestronglyMeasurable]
  have h : Integrable Prod.fst (F.npairLaw G) :=
    (F.fst_nlaw G).integrable_comp_of_integrable hf.l1.nlaw
  have k : Integrable Prod.snd (F.npairLaw G) :=
    (F.snd_nlaw G).integrable_comp_of_integrable hg.l1.nlaw
  rw [← integral_sub h k]
  exact abs_integral_le_integral_abs

end Score

namespace Recording.Record

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]

lemma sum_le_nd2 {T : Type} [Fintype T] (X Y : T → C)
    {G : ∀ t, Score (Sb (X t ⊗ₒ Y t))} {F : ∀ t, Score (Sb (X t))}
    (hg : ∀ t, (G t).L2) (hf : ∀ t, (F t).L2) :
    ∑ t, bipro.share (fun t => X t ⊗ₒ Y t) t * ((G t).nmean - (F t).nmean)^2 ≤
      (Score.direct G).nd2 (Score.direct (fun t => (F t).cylinder (Y t))) ^ 2 := by
  rw [Score.nd2_direct_sq hg (fun t => (hf t).cylinder _)]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases ((len C).nonneg (Y t)).eq_or_lt with h|h
  · simp [bipro.share, len_tObj, ← h]
  · refine mul_le_mul_of_nonneg_left ?_ (bipro.share_nonneg ..)
    have e : ((F t).cylinder (Y t)).nmean = (F t).nmean :=
      ((tRight_scales (Y t)).rankHom (X t)).nmean_mapScore h _
    rw [← e]
    exact sq_le_sq.mpr ((Score.abs_sub_nmean_le_nd2 (hg t) ((hf t).cylinder _)).trans
      (le_abs_self _))

attribute [local instance_reducible] target

variable {I S L R : Type} [Fintype I] [Finite S] [Finite L] [LinearOrder L]
  [Fintype R] [LinearOrder R]
  {X : S → C} {p : S → Equiv.Perm I} {A : Room I C} {P : A.PairLayers L}
  {r : Label S I L R} {F : Score (Sb (bipro X))}

lemma drift_of_near (hf : F.L2) (hr : Ordered r) {δ : ℝ}
    (hg : ∀ z, (grade p P r F z).L2) (e : Room.Splitting P)
    (hn : ((coords X p r e).score (F.cylinder A.slot)).nd2
      (Score.direct (grade p P r F)) ≤ δ) :
    Drift p P hr F δ := by
  intro _ o
  refine le_trans ?_ (pow_le_pow_left₀ (Score.nd2_nonneg ..)
    ((grid_nd2 e o hr hf hg).trans hn) 2)
  rw [Score.nd2_direct_sq (fun z => (hg z).reread _)
    (fun _ => (Score.l2_direct _).mpr fun _ => (hf.head _ _).cylinder _)]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [weight, (len C).iso (coords X p r e)]
  exact mul_le_mul_of_nonneg_left
    (sum_le_nd2 _ _ ((hg z).head _) (fun a => hf.head o a.1.1))
    (bipro.share_nonneg (stack X p P r) z)

end Recording.Record

public theorem Recording.hasLocalRecorder : Recording.HasLocalRecorder where
  drift hf _ _ _ hr hd he hc := by
    obtain ⟨hg,e,hn⟩ := Recording.Record.near hf hr hd he hc
    exact Recording.Record.drift_of_near hf hr hg e hn

end OAI.NumberTheory.Langlands
