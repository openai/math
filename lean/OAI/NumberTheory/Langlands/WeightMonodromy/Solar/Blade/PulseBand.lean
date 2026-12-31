module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade
public import OAI.NumberTheory.Langlands.Bose.Energy

/-!
# Banded pulse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Analysis.Langlands.Square

namespace Blade

variable (b : Blade)

lemma pulse_pl : IsPL b.pulse := by
  have hu : IsPL b.u := IsPL.linear (innerₗ ℂ (axis b.face))
  have hv : IsPL b.v := IsPL.linear (innerₗ ℂ (axis (b.face + 1)))
  exact .max (hu.min (.const_mul (.min
    (.min (hu.sub (.const b.a)) (.sub (.const b.c) hu))
    (.min (hu.add hv) (hu.sub hv))) b.n)) (.const 0)

lemma band {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    Band b.a (q * b.a) (t • b.pulse) where
  pos := b.a_pos
  pl := b.pulse_pl.const_mul t
  nonneg z := mul_nonneg ht (b.pulse_nonneg z)
  mem z hz := by
    change 0 < t * b.pulse z at hz
    have h := pos_of_mul_pos_right hz ht
    rw [b.radius h]
    obtain ⟨hl, hr⟩ := (b.pulse_pos_iff.mp h).1
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact ⟨hl, hr.trans_le (by
      rw [c, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [b.w_le]) b.a_pos.le)⟩


open _root_.MeasureTheory

lemma excess (B : Body) (t s : ℝ) :
    excessEnergy B B (t • b.pulse) (s • b.pulse) =
      (t-s)^2 * ∫ z, b.pulse z ^ 2 ∂slice := by
  rw [excessEnergy, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Blade

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
