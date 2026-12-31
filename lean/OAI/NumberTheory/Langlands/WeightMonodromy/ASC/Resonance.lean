module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Bounds for a noisy sensor

The basic mode `[reading] + cold noise` is affordable in norm
if the reading captures a tag opposing the cold noise with full
noise entropy. (Our reading will refine such a tag by construction.)
But we want additionally to pair with cooling a register outside
the noise, needing a lower bound affordable at this same scale.
We achieve this by translating further along cold noise and then
warming back. This controls pairing with the noise itself from below.
The outside cooling can be written as joint cooling plus warming
the noise.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

section

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]

private theorem backtrack (p c h : X)
    (opp : coneAdd c h = 0)
    (energy : pairing h h = pairing c c)
    (consume : pairing p c ≤ -pairing c c) :
    let Y := coneAdd (coneAdd (coneAdd p c) c) h
    let d := pairing p p - pairing c c
    dist Y 0 ^ 2 ≤ d ∧ -(d/2) ≤ pairing Y h := by
  dsimp only
  constructor
  · have h₁ := dist_coneAdd_le (coneAdd p c) c 0 c
    have h₂ := dist_coneAdd_le (coneAdd (coneAdd p c) c) h c h
    rw [coneAdd_zero_left, dist_self, add_zero] at h₁
    rw [opp, dist_self, add_zero] at h₂
    refine (pow_le_pow_left₀ dist_nonneg (h₂.trans h₁) 2).trans ?_
    rw [← pairing_self, pairing_coneAdd_self]
    linarith

  · have hn := sq_nonneg (dist (coneAdd (coneAdd (coneAdd p c) c) h) 0)
    rw [← pairing_self, pairing_coneAdd_self, pairing_coneAdd_self, pairing_coneAdd_self,
      pairing_coneAdd_right] at hn
    rw [pairing_coneAdd_right]
    linarith

end

variable {S : Static} {C : Climate S}
  {A B D E : Alphabet} {read : Port B A} {noise : Port D A} {t : ℝ}

/-- Squared size of a tag. -/
noncomputable def sizeAt (t : ℝ) (A : Alphabet) : ℝ :=
  t^2 * Real.log (Nat.card A)

/-- Budget assumption: the noise cooling fully consumes its energy
when paired against the reading. -/
def Consumes (C : Climate S) (read : Port B A) (noise : Port D A) (t : ℝ) : Prop :=
  pairing (C.tag read t) (C.tag noise (-t)) ≤ -sizeAt t D

theorem Consumes.trans (h : Consumes C read noise t) (p : Port A E) :
    Consumes C (read.trans p) (noise.trans p) t := by
  rw [Consumes, C.tag_trans, C.tag_trans, Score2.pairing_eq, Rack.pair_run, ← Score2.pairing_eq]
  exact h

theorem pairing_add_tag (X Y Z : S.Flag A) :
    pairing X Y + pairing X Z ≤ pairing X (Y + Z) := by
  rw [pairing_comm X, pairing_comm X, pairing_comm X, ← Score2.coneAdd_eq]
  exact pairing_coneAdd_ge ..

theorem Consumes.by_residue (hc : C.Valid) (r : Port D B)
    (h : C.tag noise (-t) + C.tag (r.trans read) t = 0) :
    Consumes C read noise t := by
  have h₁ := pairing_add_tag (C.tag read t) (C.tag noise (-t)) (C.tag (r.trans read) t)
  rw [h, pairing_zero, pairing_comm (C.tag read t) (C.tag (r.trans read) t),
    hc.pairing_tag_trans] at h₁
  unfold Consumes sizeAt
  linarith

variable (hc : C.Valid)
include hc

theorem tag_energy (p : Port B A) (t : ℝ) :
    pairing (C.tag p t) (C.tag p t) = sizeAt t B := by
  rw [hc.pairing_tag, sizeAt, pow_two]

theorem Consumes.rebate (h : Consumes C read noise t) :
    dist (resonant C read noise t) 0 ^ 2 ≤ sizeAt t B - sizeAt t D ∧
    -((sizeAt t B - sizeAt t D)/2) ≤ pairing (resonant C read noise t) (C.tag noise t) := by
  have hh : pairing (C.tag noise (-t)) (C.tag noise (-t)) = sizeAt t D := by
    rw [tag_energy hc, sizeAt, sizeAt, neg_sq]
  rw [← tag_energy hc read, ← hh]
  simp only [resonant, ← Score2.coneAdd_eq]
  apply backtrack
  · rw [Score2.coneAdd_eq, ← hc.tag_add, neg_add_cancel, hc.tag_zero]
  · rw [hh, tag_energy hc]
  · rw [hh]
    exact h

omit hc in
theorem pairing_resonant_ge (C : Climate S) (read : Port B A) (noise : Port D A)
    (t : ℝ) (X : S.Flag A) :
    pairing (C.tag read t) X + pairing (C.tag noise (-t)) X + pairing (C.tag noise (-t)) X
      + pairing (C.tag noise t) X ≤ pairing (resonant C read noise t) X := by
  simp only [resonant, ← Score2.coneAdd_eq]
  exact le_trans (add_le_add
    (le_trans (add_le_add (pairing_coneAdd_ge ..) le_rfl) (pairing_coneAdd_ge ..)) le_rfl)
      (pairing_coneAdd_ge ..)

private theorem tag_pairing_eq {t : ℝ} (ht : 0 ≤ t) (p : Port B A) (q : Port D A) :
    pairing (C.tag p t) (C.tag q t) =
      t^2 * pairing (EN.tag C.G p.piece) (EN.tag C.G q.piece) := by
  calc
    _ = pairing (dilate t (C.tag p 1)) (dilate t (C.tag q 1)) := by
      rw [Score2.dilate_eq, hc.scale_tag _ _ ht, Score2.dilate_eq, hc.scale_tag _ _ ht, mul_one]
    _ = _ := by
      rw [pairing_dilate _ _ ht, pairing_dilate_right _ _ ht, ← mul_assoc, ← pow_two,
        hc.tag_eq, hc.tag_eq, hc.pairing_embed]
      rfl

variable [EN.PredictionResults]

theorem tag_pairing_nonneg (ht : 0 ≤ t) (p : Port B A) (q : Port D A) :
    0 ≤ pairing (C.tag p t) (C.tag q t) := by
  have := hc.cone
  rw [tag_pairing_eq hc ht]
  exact mul_nonneg (sq_nonneg _) (EN.pairing_tag_nonneg hc.hasRate _ _)

theorem tag_predict (ht : 0 ≤ t) (p : Port B A) (q : Port D A)
    [AddCommGroup D] (f : B → D) :
    sizeAt t D - 2 * t^2 * (FinLaw.unif A).entropy (fun x => q.get x - f (p.get x))
      ≤ pairing (C.tag p t) (C.tag q t) := by
  have := hc.cone
  rw [tag_pairing_eq hc ht]
  have h := EN.predict_tag hc.hasRate p.piece q.piece f
  simp only [Port.piece_apply, one_mul] at h
  unfold sizeAt
  linear_combination t^2 * h

theorem tag_dist (ht : 0 ≤ t) (p q : Port B A) [AddCommGroup B] :
    dist (C.tag p t) (C.tag q t) ^ 2 ≤
      4 * t^2 * (FinLaw.unif A).entropy (fun x => q.get x - p.get x) := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self, tag_energy hc, tag_energy hc]
  linear_combination 2 * tag_predict hc ht p q (fun x => x)

private theorem tag_pairing_cold (ht : 0 ≤ t) (p : Port B A) (q : Port D A) :
    -sizeAt t B ≤ pairing (C.tag p t) (C.tag q (-t)) := by
  rw [← q.piece_port, hc.tag_via_compl, neg_neg]
  apply le_trans _ (pairing_add_tag ..)
  rw [hc.pairing_tag_thermal]
  unfold sizeAt
  linear_combination tag_pairing_nonneg hc ht p q.piece.compl.port

private theorem resonance_pair_joint (ht : 0 ≤ t) (read : Port B A)
    {cold : Port E A} (a : cold.Apart noise) :
    -(sizeAt t B - sizeAt t D) ≤
      pairing (resonant C read noise t) (C.tag a.pair (-t)) := by
  apply le_trans _ (pairing_resonant_ge ..)
  have hn (s : ℝ) :
      pairing (C.tag noise s) (C.tag a.pair (-t)) =
        s * -t * Real.log (Nat.card D) := by
    simpa only [a.right_pair] using hc.pairing_tag_trans (.right _ _) a.pair s (-t)
  rw [hn, hn]
  have h := tag_pairing_cold hc ht read a.pair
  unfold sizeAt at *
  linear_combination h

theorem Consumes.outer (ht : 0 ≤ t) (h : Consumes C read noise t)
    {cold : Port E A} (a : cold.Apart noise) :
    -(3/2 * (sizeAt t B - sizeAt t D)) ≤
      pairing (resonant C read noise t) (C.tag cold (-t)) := by
  rw [hc.tag_cancel_joint a, neg_neg]
  apply le_trans _ (pairing_add_tag ..)
  linarith [resonance_pair_joint hc ht read a, (h.rebate hc).2]

theorem Consumes.recover (ht : 0 ≤ t) (h : Consumes C read noise t)
    [AddCommGroup E] (target : Port E A) (a : target.Apart noise)
    (f : B → E) :
    dist (resonant C read noise t) (C.tag target t) ^ 2 ≤
      (sizeAt t B - sizeAt t D - sizeAt t E)
        + 4 * t^2 * (FinLaw.unif A).entropy (fun x => target.get x - f (read.get x)) := by
  have hy := pairing_resonant_ge C read noise t (C.tag target t)
  simp only [hc.pairing_tag_apart a.symm, add_zero] at hy
  rw [dist_sq_eq, ← pairing_self (C.tag target t), tag_energy hc]
  linarith [(h.rebate hc).1, tag_predict hc ht read target f]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
