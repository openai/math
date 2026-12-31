module

public import OAI.NumberTheory.Langlands.LayoutScore
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RelA.Distance
import OAI.NumberTheory.Langlands.Score.Crossing

/-!
# Comparing flags transported across a relation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}

variable [Measured C]

namespace RelA

theorem dist_push_left (R R' : RelA X Y) (A : Sb X) :
    dist (R.push A) (R'.push A) ≤ R.dist₁ (len C) R' := by
  rw [Sb.dist_eq]
  exact R.sbDist_push_left ..

theorem dist_push_right (R : RelA X Y) (A A' : Sb X) :
    dist (R.push A) (R.push A') ≤ dist A A' :=
  add_le_add (gap_push ..) (gap_push ..)

theorem dist_push_bot (R : RelA X Y) :
    dist (R.push ⊥) ⊥ ≤ R.defect (len C) := by
  simpa [Sb.dist_eq, Length.sbDist] using R.mulVal_le_defect (len C)

theorem dist_push_top (R : RelA X Y) :
    dist (R.push ⊤) ⊤ ≤ R.defect (len C) := by
  refine le_trans ?_ (R.tgt_le_defect _)
  simp only [Sb.dist_eq, push_top, Length.sbDist, sup_top_eq, inf_top_eq, Length.sb_top, rank]
  linarith [(len C).sb_nonneg R.mulVal]

theorem dist_push_push (R : RelA X Y) (A : Sb X) :
    dist (R.flip.push (R.push A)) A ≤ R.defect (len C) := by
  rw [Sb.dist_eq]; exact R.sbDist_pull_push ..

variable [LengthComplete C]

/-- All cuts close after transport (in both directions). -/
structure Conveys (R : RelA X Y) (F : Score2 (Sb X)) (G : Score2 (Sb Y)) (δ : ℝ) : Prop where
  fwd t : dist (R.push (F.ge t)) (G.ge t) ≤ δ
  rev t : dist (R.flip.push (G.ge t)) (F.ge t) ≤ δ

variable {R : RelA X Y} {F G : Score2 (Sb X)} {F' G' : Score2 (Sb Y)} {δ ε : ℝ}

theorem Conveys.nonneg (h : R.Conveys F F' δ) : 0 ≤ δ :=
  dist_nonneg.trans (h.fwd 0)

theorem Conveys.mono (h : R.Conveys F F' δ) (hδε : δ ≤ ε) : R.Conveys F F' ε :=
  ⟨fun t => (h.fwd t).trans hδε, fun t => (h.rev t).trans hδε⟩

theorem Conveys.flip (h : R.Conveys F F' δ) : R.flip.Conveys F' F δ :=
  ⟨h.rev, by simpa using h.fwd⟩

theorem Conveys.seq {S : RelA Y Z} {F'' : Score2 (Sb Z)}
    (h : R.Conveys F F' δ) (h' : S.Conveys F' F'' ε) :
    (R ≫ᵣ S).Conveys F F'' (δ + ε) := by
  constructor
  · intro t
    rw [seq_push]
    exact (dist_triangle ..).trans (add_le_add
      ((dist_push_right ..).trans (h.fwd t)) (h'.fwd t))
  · intro t
    rw [flip_seq, seq_push, add_comm]
    exact (dist_triangle ..).trans (add_le_add
      ((dist_push_right ..).trans (h'.rev t)) (h.rev t))

theorem Conveys.of_fwd (h : ∀ t, dist (R.push (F.ge t)) (F'.ge t) ≤ δ) :
    R.Conveys F F' (δ + R.defect (len C)) := by
  constructor
  · exact fun t => (h t).trans (le_add_of_nonneg_right (defect_nonneg ..))
  · intro t
    refine (dist_triangle ..).trans (add_le_add ?_ (R.dist_push_push _))
    rw [dist_comm]
    exact (dist_push_right ..).trans (h t)

theorem Conveys.change (h : R.Conveys F F' δ) (R' : RelA X Y) :
    R'.Conveys F F' (R.dist₁ (len C) R' + δ) := by
  rw [dist₁_comm]
  constructor
  · exact fun t => (dist_triangle ..).trans (add_le_add (dist_push_left ..) (h.fwd t))
  · rw [← dist₁_flip]
    exact fun t => (dist_triangle ..).trans (add_le_add (dist_push_left ..) (h.rev t))

theorem conveys_constant (R : RelA X Y) (a : ℝ) :
    R.Conveys (.constant a) (.constant a) (R.defect (len C)) := by
  constructor
  · intro t
    simp only [Score2.toScore_constant, Score.ge_constant]
    split
    · exact dist_push_top ..
    · exact dist_push_bot ..
  · rw [← defect_flip]
    intro t
    simp only [Score2.toScore_constant, Score.ge_constant]
    split
    · exact dist_push_top ..
    · exact dist_push_bot ..

theorem conveys_zero (R : RelA X Y) : R.Conveys 0 0 (R.defect (len C)) :=
  R.conveys_constant _

theorem Conveys.gap_le (h : R.Conveys F F' δ) (h' : R.Conveys G G' ε) (s t : ℝ) :
    gap (F'.ge s) (G'.ge t) ≤ gap (F.ge s) (G.ge t) + (δ + ε) := by
  rw [add_left_comm]
  refine (gap_triangle _ (R.push (F.ge s)) _).trans (add_le_add ?_ ?_)
  · refine (gap_le_rdist ..).trans ?_
    rw [rdist_comm]
    exact h.fwd s
  · exact (gap_triangle ..).trans (add_le_add (gap_push ..)
      ((gap_le_rdist ..).trans (h'.fwd t)))

variable {B : ℝ}

theorem Conveys.dist_sq_le (h : R.Conveys F F' δ) (h' : R.Conveys G G' ε) (hB : 0 ≤ B)
    (hf' : F'.InRange (-B) B) (hg' : G'.InRange (-B) B) :
    dist F' G' ^ 2 ≤ dist F G ^ 2 + 8 * B ^ 2 * (δ + ε) := by
  rw [← one_mul (dist F G ^ 2)]
  refine Score.d2_sq_le_of_gap_add zero_le_one hB (add_nonneg h.nonneg h'.nonneg)
    F.l2 G.l2 hf' hg' (fun _ _ _ _ _ => ?_) (fun _ _ _ _ _ => ?_)
  · rw [one_mul]
    exact h.gap_le h' ..
  · rw [one_mul, add_comm δ]
    exact h'.gap_le h ..

theorem Conveys.dist_sq (h : R.Conveys F F' δ) (h' : R.Conveys G G' ε) (hB : 0 ≤ B)
    (hf : F.InRange (-B) B) (hg : G.InRange (-B) B)
    (hf' : F'.InRange (-B) B) (hg' : G'.InRange (-B) B) :
    |dist F' G' ^ 2 - dist F G ^ 2| ≤ 8 * B ^ 2 * (δ + ε) := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨h.dist_sq_le h' hB hf' hg', h.flip.dist_sq_le h'.flip hB hf hg⟩

theorem conveys_pushScore (R : RelA X Y) (hf : F.InRange (-B) B) :
    R.Conveys F (R.pushScore B F) (R.defect (len C)) := by
  suffices h : ∀ t, dist (R.push (F.ge t)) ((R.pushScore B F).ge t) ≤ R.defect (len C) ∧
      dist (R.flip.push ((R.pushScore B F).ge t)) (F.ge t) ≤ R.defect (len C) from
    ⟨fun t => (h t).1, fun t => (h t).2⟩
  intro t
  rw [ge_pushScore]
  split
  next ht =>
    have h := hf.1 t
    rw [Score.ge_constant, ite_eq_left ht, top_le_iff] at h
    rw [h]
    exact ⟨R.dist_push_top, by simpa only [defect_flip] using R.flip.dist_push_top⟩
  split
  · exact ⟨by rw [dist_self]; exact defect_nonneg .., dist_push_push ..⟩
  next ht =>
    have h := hf.2 t
    rw [Score.ge_constant, ite_eq_right ht, le_bot_iff] at h
    rw [h]
    exact ⟨R.dist_push_bot, by simpa only [defect_flip] using R.flip.dist_push_bot⟩

theorem Conveys.dist_sq_pushScore (h : R.Conveys F F' δ)
    (hB : 0 ≤ B) (hf' : F'.InRange (-B) B) :
    dist (R.pushScore B F) F' ^ 2 ≤ 8 * B ^ 2 * δ := by
  refine Score.d2_sq_le_of_ge_rdist hB h.nonneg (R.inRange_pushScore F hB) hf' ?_
  intro t hl hu
  rw [ge_pushScore_of_mem _ _ hl hu]
  exact h.fwd t

theorem dist_sq_pushScore_of_le (R : RelA X Y) {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ B)
    (hf : F.InRange (-a) a) :
    dist (R.pushScore B F) (R.pushScore a F) ^ 2 ≤ 8 * B ^ 2 * R.defect (len C) := by
  apply (R.conveys_pushScore hf).dist_sq_pushScore (ha.trans hle)
  obtain ⟨h₁, h₂⟩ := R.inRange_pushScore F ha
  exact ⟨(Score.constant_mono (neg_le_neg hle)).trans h₁, h₂.trans (Score.constant_mono hle)⟩

theorem dist_sq_pushScore (R R' : RelA X Y) (hB : 0 ≤ B) (F G : Score2 (Sb X)) :
    dist (R.pushScore B F) (R'.pushScore B G) ^ 2 ≤
      dist F G ^ 2 + 8 * B ^ 2 * R.dist₁ (len C) R' := by
  rw [← one_mul (dist F G ^ 2)]
  refine Score.d2_sq_le_of_gap_add zero_le_one hB (dist₁_nonneg ..)
    F.l2 G.l2 (R.inRange_pushScore F hB) (R'.inRange_pushScore G hB) ?_ ?_
  · intro s t hs ht h
    rw [ge_pushScore_of_mem _ _ (hs.trans_le h) ht,
        ge_pushScore_of_mem _ _ hs (h.trans ht), one_mul]
    exact (gap_triangle ..).trans (add_le_add (gap_push ..)
      ((gap_le_rdist ..).trans (dist_push_left ..)))
  · intro s t hs ht h
    rw [ge_pushScore_of_mem _ _ (hs.trans_le h) ht,
        ge_pushScore_of_mem _ _ hs (h.trans ht), one_mul, dist₁_comm]
    exact (gap_triangle ..).trans (add_le_add (gap_push ..)
      ((gap_le_rdist ..).trans (dist_push_left ..)))

theorem dist_pushScore (R : RelA X Y) (B : ℝ) (F G : Score2 (Sb X)) :
    dist (R.pushScore B F) (R.pushScore B G) ≤ dist F G := by
  rcases le_or_gt 0 B with h|h
  · apply le_of_sq_le_sq _ dist_nonneg
    simpa using R.dist_sq_pushScore R h F G
  · have he : R.pushScore B F = R.pushScore B G := by
      ext t
      rw [ge_pushScore, ge_pushScore]
      split_ifs <;> first | rfl | exfalso; linarith
    rw [he, dist_self]
    exact dist_nonneg

theorem refl_pushScore (B : ℝ) (F : Score2 (Sb X)) :
    (refl X).pushScore B F = F ⊓ .constant B ⊔ .constant (-B) := by
  ext t
  simp only [ge_pushScore, refl_push, Score2.toScore_sup, Score2.toScore_inf,
    Score2.toScore_constant, Score.ge_sup, Score.ge_inf, Score.ge_constant]
  split_ifs <;> simp

theorem pushScore_clip (R : RelA X Y) (F : Score2 (Sb X)) {a : ℝ} (h : B ≤ a) :
    R.pushScore B (F ⊓ .constant a ⊔ .constant (-a) : Score2 (Sb X)) = R.pushScore B F := by
  rw [← refl_pushScore, pushScore_pushScore_of_le _ _ _ h, refl_seq]

theorem clip_pushScore (R : RelA X Y) (F : Score (Sb X)) {a : ℝ} (h : a ≤ B) :
    R.pushScore B F ⊓ .constant a ⊔ .constant (-a) = R.pushScore a F := by
  rw [← refl_pushScore, pushScore_pushScore_of_le _ _ _ h, seq_refl]

end OAI.NumberTheory.Langlands.RelA
