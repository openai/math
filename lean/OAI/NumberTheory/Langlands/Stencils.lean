module

public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Finite stencils for a sum of scores

The cut of a sum at a continuity point admits a rank-accurate finite lattice stencil
in cuts of the two scores. We give the *uniform* approximation form used for travelling
markers and pricing their levels.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

theorem Score2.gap_ge_le_dist_sq (X Y : Score2 L) {s t δ : ℝ} (hδ : 0 ≤ δ) (h : t + δ ≤ s) :
    gap (X.ge s) (Y.ge t) * δ ^ 2 ≤ dist X Y ^ 2 := by
  have r := X.realizes_fst Y
  have u := X.realizes_snd Y
  rw [← r.cut_ge, ← u.cut_ge, Grid.gap_cut _ (r.event_ge s) (u.event_ge t), dist_eq,
    Score.d2_sq_eq_integral, ← Score.law_pairGrid]
  let E := {p : ℝ × ℝ | s ≤ p.1} \ {p | t ≤ p.2}
  have hE : MeasurableSet E := (r.event_ge s).meas.diff (u.event_ge t).meas
  have i := ((r.memLp X.l2).sub (u.memLp Y.l2)).integrable_sq
  suffices ∫ p in E, δ ^ 2 ∂(X.pairGrid Y).law ≤
      ∫ p, (p.1 - p.2)^2 ∂(X.pairGrid Y).law by
    simpa only [setIntegral_const, smul_eq_mul] using this
  rw [← integral_indicator hE]
  apply integral_mono ((integrable_const _).indicator hE) i
  intro p
  change E.indicator _ p ≤ (p.1 - p.2)^2
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp]
    obtain ⟨hs : s ≤ p.1, ht : ¬ t ≤ p.2⟩ := hp
    exact pow_le_pow_left₀ hδ (by linarith) _
  · rw [indicator_of_notMem hp]
    exact sq_nonneg _

namespace Stencil

open Combinatorics.Langlands

omit [Ranked L] [CutOK L] in
/-- A finite join of upper rectangles of two score level maps. -/
def read (S : Finset (ℝ × ℝ)) (x y : ℝ → L) : L :=
  S.sup fun p ↦ x p.1 ⊓ y p.2

private theorem exists_mesh {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    ∃ v : Finset ℝ, ∀ r ∈ Icc a b, ∃ s ∈ v, s < r ∧ r < s + δ := by
  let U (s : ℝ) := Ioo s (s + δ)
  have h : Icc a b ⊆ ⋃ s, U s := fun r _ =>
    mem_iUnion.mpr ⟨r - δ / 2, by constructor <;> linarith⟩
  obtain ⟨v, hv⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) h
  exact ⟨v, fun r hr => by
    obtain ⟨s, hs, hs'⟩ := mem_iUnion₂.mp (hv hr)
    exact ⟨s, hs, hs'⟩⟩

universe u

private theorem mesh_stencil {δ : ℝ} (hδ : 0 < δ) (t a b : ℝ) :
    ∃ S : Finset (ℝ × ℝ), ∀ {M : Type u} [CompleteLattice M] [Ranked M] [CutOK M]
      (X Y : Score M),
      read S X.ge Y.ge ≤ (X + Y).ge (t + δ) ∧
      (X + Y).ge (t + 4 * δ) ≤ read S X.ge Y.ge ⊔ (X.ge a ⊔ Y.ge b) := by
  obtain ⟨v, hv⟩ := exists_mesh hδ (t + 3 * δ - b) a
  let f (s : ℝ) := (s, t + 2 * δ - s)
  refine ⟨v.image f, ?_⟩
  intro M _ _ _ X Y
  constructor
  · refine le_trans ?_ ((X + Y).gt_le_ge _)
    rw [Score.gt_add]
    refine Finset.sup_le ?_
    intro p hp
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp
    exact le_iSup₂_of_le (f s) (by dsimp [f]; linarith) le_rfl
  · refine ((X + Y).ge_le_gt (show t + 3 * δ < _ by linarith)).trans ?_
    rw [Score.gt_add]
    refine iSup₂_le fun p hp => ?_
    rcases le_or_gt a p.1 with hx|hx
    · exact le_sup_of_le_right (le_sup_of_le_left (inf_le_left.trans (X.ge_antitone hx)))
    rcases le_or_gt b p.2 with hy|hy
    · exact le_sup_of_le_right (le_sup_of_le_right (inf_le_right.trans (Y.ge_antitone hy)))
    obtain ⟨s, hs, hs₁, hs₂⟩ := hv p.1 ⟨by linarith, hx.le⟩
    refine le_sup_of_le_left ?_
    apply le_trans _ (Finset.le_sup (Finset.mem_image_of_mem f hs))
    exact inf_le_inf (X.ge_antitone hs₁.le) (Y.ge_antitone (by dsimp [f]; linarith))

private theorem gap_ge_ge (X : Score L) {s t : ℝ} (hst : s ≤ t) :
    gap (X.ge s) (X.ge t) = X.law.real (Ici s \ Ici t) := by
  rw [gap, inf_eq_right.mpr (X.ge_antitone hst), measureReal_sdiff (Ici_subset_Ici.2 hst)
    measurableSet_Ici, Score.law_real_Ici, Score.law_real_Ici]

private theorem error {t a b δ : ℝ} (hδ : 0 < δ) (X Y W : Score2 L)
    (z : L) (h₁ : z ≤ (X + Y).ge (t + δ))
    (h₂ : (X + Y).ge (t + 4 * δ) ≤ z ⊔ (X.ge a ⊔ Y.ge b)) :
    rdist (W.ge t) z ≤
      W.law.real (Icc t (t + 5 * δ)) + 2 * (dist (X + Y) W ^ 2 / δ ^ 2)
        + rk (X.ge a) + rk (Y.ge b) := by
  have hd : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hz : gap z (W.ge t) ≤ _ :=
    (gap_mono_left h₁ _).trans ((le_div_iff₀ hd).2 ((X + Y).gap_ge_le_dist_sq W hδ.le le_rfl))
  have ht : gap (W.ge (t + 5 * δ)) ((X + Y).ge (t + 4 * δ)) ≤ _ :=
    (le_div_iff₀ hd).2 (W.gap_ge_le_dist_sq (X + Y) hδ.le (by linarith))
  rw [dist_comm] at ht
  rw [rdist]
  apply le_trans (add_le_add ((gap_triangle _ (W.ge (t + 5 * δ)) _).trans (add_le_add_right
    (gap_triangle _ ((X+Y).ge (t + 4 * δ)) _) _)) hz)
  have hz' : gap ((X+Y).ge (t + 4 * δ)) z ≤ rk (X.ge a) + rk (Y.ge b) := by
    apply (gap_mono_left h₂ _).trans
    simpa [gap] using (gap_sup₂ z (X.ge a ⊔ Y.ge b) z (⊥ ⊔ ⊥)).trans
      (add_le_add le_rfl (gap_sup₂ ..))
  rw [gap_ge_ge _ (by linarith)]
  have hw : W.law.real (Ici t \ Ici (t + 5 * δ)) ≤ W.law.real (Icc t (t + 5 * δ)) :=
    measureReal_mono (fun _ hp => ⟨hp.1, le_of_not_ge hp.2⟩)
  linarith only [hz', ht, hw]

private theorem window (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
      μ.real (Icc t (t + 5 * δ)) < ε ∧ η ^ 2 / δ ^ 2 < ε := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Icc μ t)
  rw [ENNReal.toReal_zero] at h
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a, ha, ha'⟩ := (hp.and
    (h.mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hε))).exists
  let δ := a / 5
  have i : μ.real (Icc t (t + 5 * δ)) < ε := by
    rw [show 5 * δ = a from by dsimp [δ]; ring]
    exact lt_of_le_of_lt (measureReal_mono (Icc_subset_Icc (sub_le_self _ ha.le) le_rfl)) ha'
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, Real.sqrt (ε / 2) * δ, hd, by positivity, i, ?_⟩
  rw [mul_pow, mul_div_cancel_right₀ _ (by positivity), Real.sq_sqrt (by positivity)]
  linarith

private theorem tail (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, ∀ {M : Type u} [CompleteLattice M] [Ranked M] [CutOK M]
      (X : Score2 M), dist X 0 ≤ B → rk (X.ge a) ≤ ε := by
  let δ := Real.sqrt ((B ^ 2 + 1) / ε)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨1 + δ, ?_⟩
  intro M _ _ _ X hX
  have h := (X.gap_ge_le_dist_sq 0 (t := 1) hd.le le_rfl).trans
    (pow_le_pow_left₀ dist_nonneg hX _)
  apply le_of_mul_le_mul_right _ (show 0 < δ ^ 2 by positivity)
  have q : ε * δ^2 = B^2 + 1 := by
    rw [show δ^2 = _ from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hε.ne']
  rw [q]
  rw [show (0 : Score2 M).ge 1 = ⊥ by change (Score.constant (L := M) 0).ge 1 = _; simp] at h
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  simpa [gap] using h

/-- First choose a distance tolerance η, before setting any bound on the summands.
Useful e.g. when extracting linear terms as differences of graph projectors. -/
theorem exists_stencil (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ B : ℝ,
      ∃ S : Finset (ℝ × ℝ), ∀ {M : Type u} [CompleteLattice M] [Ranked M] [CutOK M]
        {X Y W : Score2 M}, dist X 0 ≤ B → dist Y 0 ≤ B → W.law = μ →
        dist (X + Y) W ≤ η → rdist (W.ge t) (read S X.ge Y.ge) < ε := by
  have h : 0 < ε / 5 := by positivity
  obtain ⟨δ, η, hd, hp, hδ, hη⟩ := window μ t h
  refine ⟨η, hp, fun B => ?_⟩
  obtain ⟨a, ha⟩ := tail B h
  obtain ⟨S, hS⟩ := mesh_stencil hd t a a
  refine ⟨S, ?_⟩
  intro M _ _ _ X Y W hx hy hw hi
  obtain ⟨h₁, h₂⟩ := hS X.toScore Y.toScore
  apply lt_of_le_of_lt (error hd X Y W _ h₁ h₂)
  rw [hw]
  have hb := (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hi _) (sq_nonneg _)).trans_lt hη
  linarith only [hb, hδ, ha X hx, ha Y hy]

theorem continuous_level (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {M : Type u} [CompleteLattice M] [Ranked M] [CutOK M]
      {X Y : Score2 M}, X.law = μ → Y.law = μ → dist X Y ≤ η →
        rdist (X.ge t) (Y.ge t) < ε := by
  obtain ⟨δ, η, hd, hp, hδ, hη⟩ := window μ t (show 0 < ε / 4 by positivity)
  refine ⟨η, hp, ?_⟩
  intro M _ _ _ X Y hx hy hi
  have suff (X Y : Score2 M) (hx : X.law = μ) (hi : dist X Y ≤ η) :
      gap (X.ge t) (Y.ge t) < ε / 2 := by
    apply lt_of_le_of_lt (gap_triangle _ (X.ge (t + δ)) _)
    rw [gap_ge_ge _ (by linarith), hx]
    have a : Ici t \ Ici (t + δ) ⊆ Icc t (t + 5 * δ) := fun _ hp =>
      ⟨hp.1, (le_of_not_ge hp.2).trans (by linarith)⟩
    have hw' := lt_of_le_of_lt (measureReal_mono (μ := μ) a) hδ
    have hq := ((le_div_iff₀ (sq_pos_of_pos hd)).2
      ((X.gap_ge_le_dist_sq Y (t := t) hd.le le_rfl).trans
        (pow_le_pow_left₀ dist_nonneg hi 2))).trans_lt hη
    linarith only [hw', hq]
  rw [rdist, ← add_halves ε]
  exact add_lt_add (suff X Y hx hi) (suff Y X hy (dist_comm X Y ▸ hi))

end Stencil
end OAI.NumberTheory.Langlands
