module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.AngleDefs
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Uniform square tightness helpers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Approx

open _root_.Filter MeasureTheory GaloisReciprocity GaloisReciprocity.Gr
open scoped Topology

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {U : UFrame I}
  {Y D E : ∀ i, Score2 (L i)}

theorem tame (hD : Approx U D) (hm : MassOne U L) : Tame U D := by
  obtain ⟨B, hb⟩ := hD 1 zero_lt_one
  refine ⟨1 + |B|, ?_⟩
  filter_upwards [hm, hb] with i hm ⟨F, hf, hd⟩
  refine (dist_triangle _ F _).trans (add_le_add hd.le ?_)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq,
    Score.pair_self_eq_integral]
  have e : ∫ _, B ^ 2 ∂F.law = B ^ 2 := by
    rw [integral_const, Score.law_real_univ, hm, one_smul]
  rw [← e]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [Score.ae_mem_iff.mpr hf] with t ht
  exact sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self _))

theorem add (hD : Approx U D) (hE : Approx U E) : Approx U (D + E) := by
  intro ε hε
  obtain ⟨A, ha⟩ := hD _ (half_pos hε)
  obtain ⟨B, hb⟩ := hE _ (half_pos hε)
  use A + B
  filter_upwards [ha, hb] with i ⟨F, hf, hd⟩ ⟨G, hg, he⟩
  refine ⟨F + G, by rw [neg_add]; exact hf.add hg, ?_⟩
  simpa [Score2.coneAdd_eq] using (dist_coneAdd_le ..).trans_lt (add_lt_add hd he)

theorem of_bounded {B : ℝ} (h : ∀ᶠ i in U.f, (D i).InRange (-B) B) : Approx U D :=
  fun _ hε => ⟨B, h.mono fun i hi => ⟨D i, hi, by simpa⟩⟩

theorem zero :
    Approx U (fun i => (0 : Score2 (L i))) :=
  of_bounded (B := 0) (.of_forall fun _ => by rw [neg_zero]; exact ⟨le_rfl, le_rfl⟩)

theorem scale (hD : Approx U D) (t : ℝ) : Approx U (fun i => (D i).scale t) := by
  rcases le_or_gt t 0 with ht|ht
  · have e : (fun i => (D i).scale t) = fun _ => 0 :=
      funext fun _ => Score2.toScore_injective (Score.scale_neg_or_zero _ ht)
    rw [e]
    exact zero
  intro ε hε
  obtain ⟨B, hb⟩ := hD _ (div_pos hε ht)
  use t * B
  filter_upwards [hb] with i ⟨F, hf, hd⟩
  refine ⟨F.scale t, by rw [← mul_neg]; exact hf.scale ht.le, ?_⟩
  rw [Score2.dist_eq, Score2.toScore_scale, Score2.toScore_scale, Score.d2_scale _ _ ht.le]
  exact (lt_div_iff₀' ht).mp hd

theorem near (hD : Approx U D) (he : Tendsto (fun i => dist (E i) (D i)) U.f (𝓝 0)) :
    Approx U E := by
  intro ε hε
  obtain ⟨B, hb⟩ := hD _ (half_pos hε)
  use B
  filter_upwards [hb, he.eventually (gt_mem_nhds (half_pos hε))] with i ⟨F, hf, hd⟩ he
  exact ⟨F, hf, (dist_triangle _ (D i) _).trans_lt (by simpa using add_lt_add he hd)⟩

private theorem fourth_tail (B x : ℝ) (hb : 0 < B) :
    (max (min x B) (-B) - x) ^ 2 ≤ x ^ 4 / B ^ 2 := by
  by_cases hx : |x| ≤ B
  · rw [min_eq_left (abs_le.mp hx).2, max_eq_left (abs_le.mp hx).1, sub_self, zero_pow (by decide)]
    positivity
  rw [le_div_iff₀ (sq_pos_of_pos hb), show x ^ 4 = x ^ 2 * x ^ 2 by ring]
  refine mul_le_mul (sq_le_sq.mpr ?_) (sq_le_sq.mpr ?_) (sq_nonneg _) (sq_nonneg _)
  · grind
  · rw [abs_of_pos hb]; exact le_of_not_ge hx

theorem of_fourth {C : ℝ}
    (h : ∀ᶠ i in U.f, Integrable (fun x => x ^ 4) (D i).law ∧
      ∫ x, x ^ 4 ∂(D i).law ≤ C) : Approx U D := by
  intro ε hε
  have hz : Tendsto (fun B : ℝ => C / B ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨B, hB, htail⟩ := ((eventually_gt_atTop 0).and
    (hz.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  use B
  filter_upwards [h] with i ⟨ih, il⟩
  refine ⟨(D i).clip (-B) B, Score.inRange_clip (D i).toScore (by linarith), ?_⟩
  rw [dist_comm, Score2.dist_eq, Score2.toScore_clip, Score.d2_clip_eq, Real.sqrt_lt' hε]
  refine lt_of_le_of_lt ?_ htail
  refine le_trans ?_ (div_le_div_of_nonneg_right il (sq_nonneg _))
  rw [← integral_div]
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (ih.div_const _)
    (.of_forall fun x => fourth_tail B x hB)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Approx
