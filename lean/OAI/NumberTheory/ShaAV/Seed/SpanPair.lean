module

public import OAI.NumberTheory.ShaAV.Seed.Sec
import OAI.NumberTheory.ShaAV.PV.Morphisms
import OAI.NumberTheory.ShaAV.PV.Biforms

/-!
# Pairing sections across a translation

We move a divisor by translation and simultaneously use the opposite
translation of a second section, to land back in a fixed section space.
We do this explicitly using the normalized parallelogram isomorphism.
A scalar is included for convenience when arranging smallness.
-/

@[expose] public section
noncomputable section

namespace SAV.Span

open OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {X : AV}

/-- Translation pairing in degree d. -/
def pairMove (d : ℕ) (v : X) (z : ℂ) (f b : X → ℂ) (x : X) : ℂ :=
  z * (X.para x v ^ d * (f (x+v) * b (x-v)))

variable [X.Standard] {d : ℕ} {v : X} {z : ℂ} {f b : X → ℂ}

lemma pair_ne (hz : z ≠ 0) (x : X) :
    pairMove d v z f b x ≠ 0 ↔ f (x+v) ≠ 0 ∧ b (x-v) ≠ 0 := by
  rw [pairMove, mul_ne_zero_iff, and_iff_right hz, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (X.para_ne_zero _ _)), mul_ne_zero_iff]

lemma pair_cov {E : Amb} (hE : X.Defined E) (hv : X.Rat E v) (hz : z ∈ E)
    (hf : Covariant X.act E f) (hb : Covariant X.act E b) :
    Covariant X.act E (pairMove d v z f b) := by
  intro g hg x
  rw [pairMove, pairMove, map_mul, hg _ hz, map_mul, map_pow, map_mul,
    ← (hE hg).para_act, ← hf _ hg, ← hb _ hg,
    (hE hg).act_add, (hE hg).act_sub, hv.act hg]

lemma pair_mem (hf : f ∈ X.sec 1 d) (hb : b ∈ X.sec 1 d) :
    pairMove d v z f b ∈ X.sec 1 (2*d) := by
  rw [X.sec_one] at *
  have h : X.Presents (X.prod X) (fun x => (x + v, x - v)) 2 (fun x => X.para x v) := by
    intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective k
    have := X.restrict_left_mem X (X.para_mem i j) v
    simp only [mul_assoc] at this
    exact this
  exact (X.forms _).smul_mem z (h.pull (X.prod_mem X hf hb))

variable [X.Algebraic] [MetricKit]

lemma fee_pair_le {w : World} {x : X} {A B R : ℝ} (hR : 0 ≤ R)
    (hz : w.v z ≤ R * X.weight w v ^ (2*d))
    (hf : X.fee 1 d w f (x+v) ≤ A)
    (hb : X.fee 1 d w b (x-v) ≤ B) :
    X.fee 1 (2*d) w (pairMove d v z f b) x ≤ R * (A * B) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul hf hb (X.fee_nonneg ..) ((X.fee_nonneg ..).trans hf)) hR)
  rw [AV.fee, pairMove, map_mul, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hz
    (mul_nonneg (w.v.nonneg _) (X.meter_pos ..).le))
  rw [map_mul, map_pow, map_mul, X.meter_one, AV.fee, X.meter_one, AV.fee, X.meter_one]
  apply le_of_eq
  conv_rhs =>
    enter [2]
    rw [mul_mul_mul_comm, ← mul_pow, ← X.weight_para]
  ring

end SAV.Span
