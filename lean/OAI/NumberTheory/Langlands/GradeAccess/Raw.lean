module

public import OAI.NumberTheory.Langlands.GradeAccess.GradeAccessScore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
public import OAI.NumberTheory.Langlands.GradeAccess.GradeAccessFactor
import OAI.NumberTheory.Langlands.RankMono.RankMonoEquality
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# The universal (selection-independent) velocity rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess

open Combinatorics.Langlands

open Filter MeasureTheory GaloisReciprocity Gr
open scoped _root_.Topology

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {M : Type} [CompleteLattice M] [Ranked M]
  {U : UFrame I}
  {g : GradeAccess L M} {n : I → ℕ} {c : ∀ i, RankStair (n i) (L i)}
  {D E : ∀ i, Score2 (L i)}

section
omit [CompleteLattice M] [Ranked M] [∀ i, CutOK (L i)]
theorem Entry.isVel (S : g.Entry U 1) {F} (hF : S.lim.Rep D F) :
    GradeLimit.IsVel g.gut D (S.into.mapScore2 F) := by
  intro t
  rw [← S.through, RankMono.toScore_mapScore2, RankMono.ge_mapScore, RankMono.gt_mapScore]
  exact ⟨S.into.monotone (hF.hasScore.lower t), S.into.monotone (hF.hasScore.upper t)⟩

theorem Entry.vel (S : g.Entry U 1) {F} (hF : S.lim.Rep D F) :
    g.vel D = S.into.mapScore2 F :=
  (S.isVel hF).vel_eq

end

namespace Valid

variable [VelocityKit] (h : g.Valid U c 1)
include h

theorem isVel (hD : Bins.Approx U D) : GradeLimit.IsVel g.gut D (g.vel D) := by
  obtain ⟨S⟩ := h.entry
  obtain ⟨F, hF⟩ := (VelocityKit.rep S.lim).has hD
  rw [S.vel hF]
  exact S.isVel hF

theorem tendsto_law_vel (hD : Bins.Approx U D) :
    Tendsto (fun i => asFinite (D i).law) U.f (𝓝 (asFinite (g.vel D).law)) := by
  obtain ⟨S⟩ := h.entry
  obtain ⟨F, hF⟩ := (VelocityKit.rep S.lim).has hD
  have eq : asFinite (g.vel D).law = asFinite F.law := by
    apply Subtype.ext
    rw [S.vel hF]
    change (S.into.mapScore F).law = F.law
    simp [RankMono.law_mapScore, S.scale]
  rw [eq]
  exact (VelocityKit.rep S.lim).law hF

theorem tendsto_self_vel (hD : Bins.Approx U D) :
    Tendsto (fun i => (D i).pair (D i)) U.f (𝓝 ((g.vel D).pair (g.vel D))) := by
  obtain ⟨S⟩ := h.entry
  obtain ⟨F, hF⟩ := (VelocityKit.rep S.lim).has hD
  rw [S.vel hF, RankMono.toScore_mapScore2, RankMono.pair_self, S.scale, one_mul]
  exact (VelocityKit.rep S.lim).pair hF hF

theorem dist_vel_le (hD : Bins.Approx U D) (hE : Bins.Approx U E)
    {r : ℝ} (hb : ∀ s > r, ∀ᶠ i in U.f, dist (D i) (E i) ≤ s) :
    dist (g.vel D) (g.vel E) ≤ r := by
  obtain ⟨S⟩ := h.entry
  obtain ⟨F, hF⟩ := (VelocityKit.rep S.lim).has hD
  obtain ⟨G, hG⟩ := (VelocityKit.rep S.lim).has hE
  rw [S.vel hF, S.vel hG]
  refine (S.into.dist_le F G).trans ?_
  rw [S.scale, Real.sqrt_one, one_mul]
  exact le_of_forall_gt_imp_ge_of_dense fun s hs =>
    le_of_tendsto ((VelocityKit.rep S.lim).dist hF hG) (hb s hs)

/-- Pairing gain, with exactness in the equality case. -/
theorem vel_gain (hD : Bins.Approx U D) (hE : Bins.Approx U E)
    {r : ℝ} (hb : ∀ s < r, ∀ᶠ i in U.f, s ≤ (D i).pair (E i)) :
    r ≤ (g.vel D).pair (g.vel E) ∧
    ((g.vel D).pair (g.vel E) = r →
      g.vel (D + E) = g.vel D + g.vel E ∧
      Tendsto (fun i => asFinite ((D i).pairLaw (E i))) U.f
        (𝓝 (asFinite ((g.vel D).pairLaw (g.vel E))))) := by
  obtain ⟨S⟩ := h.entry
  obtain ⟨F, hF⟩ := (VelocityKit.rep S.lim).has hD
  obtain ⟨G, hG⟩ := (VelocityKit.rep S.lim).has hE
  rw [S.vel hF, S.vel hG]
  have ll : r ≤ S.into.scale * F.pair G := by
    rw [S.scale, one_mul]
    exact le_of_forall_lt_imp_le_of_dense fun s hs =>
      ge_of_tendsto ((VelocityKit.rep S.lim).pair hF hG) (hb s hs)
  have rr := S.into.pair_le F.l2 G.l2
  refine ⟨ll.trans rr, fun he => ?_⟩
  have eq := le_antisymm (he.le.trans ll) rr
  constructor
  · rw [S.vel ((VelocityKit.rep S.lim).add hF hG)]
    exact S.into.mapScore2_add_of_pair eq
  · have hue := (S.into.pair_mapScore_iff F.l2 G.l2).mp eq
    have hl : asFinite ((S.into.mapScore2 F).pairLaw (S.into.mapScore2 G)) =
        asFinite (F.pairLaw G) := by
      apply Subtype.ext
      change (S.into.mapScore F).pairLaw (S.into.mapScore G) = F.pairLaw G
      simp [S.into.pairLaw_mapScore hue, S.scale]
    rw [hl]
    exact (VelocityKit.rep S.lim).pairLaw hF hG

omit [VelocityKit] in
theorem vel_zero : g.vel (fun _ => 0) = 0 := by
  apply GradeLimit.IsVel.vel_eq
  intro t
  have e : g.gut (fun i => (0 : Score2 (L i)).ge t) = (0 : Score2 g.Raw).ge t := by
    simp only [Score2.toScore_zero, Score.zero_def, Score.ge_constant]
    by_cases ht : t ≤ 0
    · simp only [ht, ite_true]; exact h.gut_top
    · simp only [ht, ite_false]; exact h.gut_bot
  rw [e]
  exact ⟨Score.gt_le_ge .., le_rfl⟩

theorem vel_scale (hD : Bins.Approx U D) (a : ℝ) :
    g.vel (fun i => (D i).scale a) = (g.vel D).scale a := by
  rcases le_or_gt a 0 with ha|ha
  · rw [show (g.vel D).scale a = 0 from Score2.toScore_injective (Score.scale_neg_or_zero _ ha),
      ← h.vel_zero]
    congr 1
    exact funext fun i => Score2.toScore_injective (Score.scale_neg_or_zero _ ha)
  · apply GradeLimit.IsVel.vel_eq
    intro t
    simp only [Score2.toScore_scale, Score.ge_scale _ ha, Score.gt_scale _ ha]
    exact h.isVel hD _

theorem vel_congr (hD : Bins.Approx U D) (he : ∀ᶠ i in U.f, E i = D i) :
    g.vel E = g.vel D := by
  apply GradeLimit.IsVel.vel_eq
  intro t
  rw [h.congr (y := fun i => (D i).ge t) (he.mono fun i hi => by rw [hi])]
  exact h.isVel hD _

/-- General threshold bracket (in particular handles moving levels). -/
theorem vel_bracket (hD : Bins.Approx U D) (x : ∀ i, L i) {t : ℝ}
    (hl : ∀ s > t, ∀ᶠ i in U.f, (D i).ge s ≤ x i)
    (hr : ∀ s < t, ∀ᶠ i in U.f, x i ≤ (D i).ge s) :
    (g.vel D).gt t ≤ g.gut x ∧ g.gut x ≤ (g.vel D).ge t := by
  constructor
  · rw [Score.gt_eq]
    exact iSup₂_le fun s hs => (h.isVel hD s).1.trans (h.mono (hl s hs))
  · rw [Score.ge_eq]
    exact le_iInf₂ fun s hs => (h.mono (hr s hs)).trans (h.isVel hD s).2

open Set in
omit [VelocityKit] h in
private theorem no_atom {N : Type} [CompleteLattice N] [Ranked N] [CutOK N]
    (F : Score N) {t : ℝ} (h : F.law {t} = 0) : F.gt t = F.ge t := by
  apply eq_of_le_of_rk_ge (F.gt_le_ge t)
  rw [← Score.law_real_Ici, ← Score.law_real_Ioi, ← Ioi_union_left,
      measureReal_union _ (measurableSet_singleton _)]
  · simp [measureReal_def, h]
  · simp

theorem ge_vel (hD : Bins.Approx U D) {t : ℝ} (ht : (g.vel D).law {t} = 0) :
    (g.vel D).ge t = g.gut (fun i => (D i).ge t) :=
  le_antisymm ((no_atom _ ht).ge.trans (h.isVel hD t).1) (h.isVel hD t).2

theorem read_play [CutOK M] (hD : Bins.Approx U D) (hr : g.Ready (g.vel D))
    {t : ℝ} (ht : (g.vel D).law {t} = 0) :
    g.Read (fun i => (D i).ge t) ((g.play D).ge t) := by
  rw [Read, ← h.ge_vel hD ht]
  exact hr.write t

end Valid

end OAI.NumberTheory.Langlands.GradeAccess
