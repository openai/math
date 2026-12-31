module

public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Defect debits

Single-score estimates for chamber energy arguments. Costs are negative
pairings here; endpoints D,C are usually opposite (C the anchor).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def debit (x D C : Score2 L) : ℝ := -x.pair D - x.pair C

variable (x y D H C : Score2 L)

lemma debit_pos (opp : D + C = 0) : 0 ≤ debit x D C := by
  have h := pairing_coneAdd_ge D C x
  rw [Score2.coneAdd_eq, opp, pairing_comm D, pairing_comm C] at h
  simp at h
  unfold debit
  simp only [← Score2.pairing_eq]
  linarith

lemma debit_compare (same : y.pair D = y.pair H) :
    debit x D C ≤ debit x H C + dist x y * dist D H := by
  have q := (abs_le.mp (pairing_quadrilateral x y D H)).1
  simp only [Score2.pairing_eq] at q
  unfold debit; linarith

lemma debit_swap (same : y.pair H = -x.pair C) :
    debit x H C ≤ dist x y * dist H 0 := by
  have l := (abs_le.mp (abs_pairing_sub_le x y H)).1
  simp only [Score2.pairing_eq] at l
  unfold debit; linarith

def fall (x D C : Score2 L) : ℝ := debit x D C - debit (x+C) D C

private lemma sum_tail (D C : Score2 L) :
    pairing (D+C) C = pairing D C + pairing C C := by
  have h := pairing_coneAdd_ge D C C
  have k := pairing_coneAdd_ge D C D
  have s := pairing_coneAdd_ge D C (coneAdd D C)
  rw [pairing_coneAdd_self, pairing_comm D (coneAdd ..),pairing_comm C (coneAdd ..)] at s
  rw [← Score2.coneAdd_eq]
  linarith [pairing_comm D C]

lemma fall_eq :
    fall x D C = (x+C).toScore.pair D - x.pair D + C.pair C := by
  have s := sum_tail x C
  simp only [Score2.pairing_eq] at s
  unfold fall debit; linarith

lemma debit_shift (opp : D+C = 0) {t : ℝ} (ht : 0 ≤ t) :
    debit (x+C.scale t) D C ≤ debit x D C := by
  have p := pairing_coneAdd_ge x (dilate t C) D
  have q := pairing_coneAdd_ge x (dilate t C) C
  have o := sum_tail D C
  rw [opp, pairing_comm D, show pairing (0:Score2 L) C = 0 by simp] at o

  rw [pairing_dilate _ _ ht, Score2.dilate_eq, Score2.coneAdd_eq] at p q
  unfold debit
  simp only [← Score2.pairing_eq]
  linarith [congrArg (t * ·) o]

lemma fall_compare (opp : H+C = 0) :
    fall x D C ≤ debit x H C + dist C 0 * dist D H := by
  have di : dist (x+C) x = dist C 0 := by
    simpa [Score2.coneAdd_eq] using dist_coneAdd_flow x C zero_le_one le_rfl
  have q := (abs_le.mp (pairing_quadrilateral (x+C) x D H)).2
  rw [di] at q
  simp only [Score2.pairing_eq] at q
  have s := debit_pos (x+C) H C opp
  unfold fall debit at *
  linarith
lemma fall_test (opp : D+C = 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    debit x D C - debit (x+C.scale t) D C ≤ fall x D C := by
  unfold fall
  apply sub_le_sub_left
  have u := sub_nonneg.mpr ht'
  have h := debit_shift (x+C.scale t) D C opp u
  have f := coneAdd_flow x C ht u
  rw [add_sub_cancel] at f
  rw [show dilate 1 C = C by simp] at f
  simp only [Score2.coneAdd_eq,Score2.dilate_eq] at f
  rwa [f] at h

private lemma step_tail {t : ℝ} (ht : 0 ≤ t) :
    pairing x H + t * pairing D H ≤ pairing (x+D.scale t) H := by
  rw [← pairing_dilate _ _ ht,← Score2.dilate_eq,← Score2.coneAdd_eq]
  exact pairing_coneAdd_ge ..

private lemma step_energy {t : ℝ} (ht : 0 ≤ t) :
    pairing (x+D.scale t) (x+D.scale t) =
    pairing x x + t^2 * pairing D D + 2*t*pairing x D := by
  rw [← Score2.dilate_eq, ← Score2.coneAdd_eq,pairing_coneAdd_self,
    pairing_dilate _ _ ht, pairing_dilate_right _ _ ht, pairing_dilate_right _ _ ht]
  ring
def cycle (x D C : Score2 L) (t : ℝ) : Score2 L :=
  x+D.scale t+C.scale t

lemma cycle_energy (opp : D+C = 0) {t : ℝ} (ht : 0 ≤ t) :
    2*t * debit (cycle x D C t) D C ≤ dist x 0 ^ 2 := by
  let u := x+D.scale t
  let v := u+C.scale t
  have d : pairing C D + pairing D D = 0 := by
    rw [← sum_tail,add_comm C D,opp]; simp
  have c : pairing C D + pairing C C = 0 := by
    rw [pairing_comm, ← sum_tail,opp]; simp
  have dv : pairing x D ≤ pairing v D := by
    have h₁ : pairing x D + t * pairing D D ≤ pairing u D := step_tail _ _ _ ht
    have h₂ : pairing u D + t * pairing C D ≤ pairing v D := step_tail _ _ _ ht
    linarith [congrArg (t * ·) d]
  have cv : pairing u C + t * pairing C C ≤ pairing v C := step_tail _ _ _ ht
  have eu : pairing u u = _ := step_energy x D ht
  have ev : pairing v v = _ := step_energy u C ht
  have vn : 0 ≤ pairing v v := by rw [pairing_self]; positivity
  rw [← pairing_self, debit, ← Score2.pairing_eq, ← Score2.pairing_eq]
  change 2*t * (-pairing v D - pairing v C) ≤ _
  linarith only [eu, ev, vn, congrArg (t^2 * ·) d, congrArg (t^2 * ·) c,
    mul_le_mul_of_nonneg_left cv ht, mul_le_mul_of_nonneg_left dv ht]

lemma cycle_dist (t : ℝ) :
    dist (cycle x D C t) (cycle y D C t) ≤ dist x y := by
  have add (a b h : Score2 L) : dist (a+h) (b+h) ≤ dist a b := by
    simpa [Score2.coneAdd_eq] using dist_coneAdd_le a h b h
  exact (add _ _ _).trans (add ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
