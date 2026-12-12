module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Uniformity
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Detection
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Family

/-!
# Uniform calibration and spin

We transport vertically fixed states along elliptic paths to apply the
fixed-scale calibration inequality. Uniform tail bounds control the error.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTest

open EllipticReturn Return Growth Filter CAT Strand
open scoped Alphabet

variable {ι : Type} (M : DigitScale ι)

private lemma remove (i : ι) (r : ℝ) :
    √(M.weight i) * (r * √(M.r i)) = r := by
  rw [M.weight_eq, Real.sqrt_inv, mul_left_comm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.r_pos i)).ne', mul_one]

private lemma lt_scale (i : ι) {a b : ℝ} (h : √(M.weight i) * a < b) :
    a < b * √(M.r i) :=
  (mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr (M.weight_pos i))).mp
    (h.trans_eq (remove ..).symm)

variable [∀ i, (M.arena i).Buffered]
variable {s : RotationTree ι GaussianGL → Prop} {R : Rules} {S : Strand M.toScaledFamily}
variable (c : Course R M.U s) {η : ℝ}

/-- Calibration on an elliptic course -/
lemma calibrate (hη : 0 < η) (Δ : ∀ i, M.arena i (S.X i) → ℝ)
    (hl : ∀ᶠ i in M.U, CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) η (S.deck i) (Δ i))
    (x : S.At)
    (hp : ∀ p, s p → StateFamily.sq (repaint p x) x = 0)
    (hb : ∃ B > (0 : ℝ), ∀ᶠ i in M.U, √(M.weight i) * dist (x i) (S.hot i) < B)
    (htail : ∀ y > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in M.U,
      √(M.weight i) * tailNorm (x i) (S.hot i) (t * √(M.r i)) < y) :
    M.root.eval (fun i => Δ i (x i)) ≤ algebraMap ℝ _ (R.C * η) := by
  obtain ⟨B, hB, hbx⟩ := hb
  obtain ⟨y, hy, rate⟩ := R.rate_exists η hη
  obtain ⟨t, ht, hf⟩ := htail y hy
  obtain ⟨ζ, hζ, rate'⟩ := rate t ht
  obtain ⟨T, hT, hf'⟩ := htail ζ hζ
  obtain ⟨ε, he, hr⟩ := rate' T hT B hB
  rw [← trim_const]
  apply trim_mono
  filter_upwards [hl, hbx, hf, hf', c.small_motion hp hbx he,
    c.small.eventually_lt_const he] with i lamp hbi hfi hfi' hm hd
  have prep : Prepared R (M.k i) (c.H i) (c.Y i) (c.δ i) η t T B y ζ ε (S.deck i)
      (c.family x i) := {
    rate := hr
    small := hd
    end_eq := c.last_family x i
    bounded a := (S.dist_slide_hot ..).trans_lt (lt_scale M i hbi)
    fee a := (S.fee_slide_hot ..).trans_lt (lt_scale M i hfi)
    fee' a := (S.fee_slide_hot ..).trans_lt (lt_scale M i hfi')
    move a b p h := lt_scale M i (hm a b p ⟨h⟩) }
  have h := lamp.calibrate _ prep
  rw [Course.base_family] at h
  exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq (remove M i _)

lemma spinner {P : BaseFam M.toScaledFamily}
    (hl : Lit M) (hg : Fits M.U s)
    (hp : ∀ {T : Strand M.toScaledFamily} (x : T.At), P x →
      (∀ p, s p → StateFamily.sq (repaint p x) x = 0) ∧
      (∃ B > (0 : ℝ), ∀ᶠ i in M.U, √(M.weight i) * dist (x i) (T.hot i) < B) ∧
      (∀ y > (0 : ℝ), ∃ t > (0 : ℝ), ∀ᶠ i in M.U,
        √(M.weight i) * tailNorm (x i) (T.hot i) (t * √(M.r i)) < y)) :
    HasSpinner P (cayley EllipticReturn.M) := by
  obtain ⟨R, hR⟩ := hl
  obtain ⟨c⟩ := Course.exists_of_fits R hg
  intro T ε he
  have hη := div_pos he R.C_pos
  obtain ⟨Δ, hd⟩ : ∃ Δ : ∀ i, M.arena i (T.X i) → ℝ, ∀ᶠ i in M.U,
      CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) (ε / R.C) (T.deck i) (Δ i) := by
    refine ⟨fun i => Classical.epsilon
      (CalibratedProbe R (M.k i) (c.H i) (c.Y i) (c.δ i) (ε / R.C) (T.deck i)), ?_⟩
    filter_upwards [c.geom, hR] with i hi hl
    exact Classical.epsilon_spec (hl _ _ _ hi _ hη _ (T.deck i))
  refine ⟨⟨Δ, hd.mono fun _ h => Probe.bigger _ cayley h.toProbe⟩,
    hd.mono fun _ h => h.spin, fun x hx => ?_⟩
  obtain ⟨hr, hb, hf⟩ := hp x hx
  exact (calibrate M c hη Δ hd x hr hb hf).trans_eq
    (congrArg _ (mul_div_cancel₀ ε R.C_pos.ne'))

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTest
