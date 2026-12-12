module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SubharmonicEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoarsePartition

/-! # Detecting attenuated queries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

namespace Meter.Laws

variable {A : Arena} [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll)
include h

variable [Arena.Laws] {Q : Type} [Alphabet Q]
variable (t : Therm)

private lemma peel {P J : Type} [Alphabet P] [Alphabet J]
    (z : J → ℂ) (r : P → ℂ) (hr : ∀ x, ‖r x‖ ≤ 1)
    {w : Q → ℂ} (sw : EvenList w) (hw : ∀ q, ‖w q‖ ≤ 2) :
    m.fee t.u (A.anchor J t.l) (tone z w) ≤
      m.fee t.u (A.anchor P t.l ⊠ A.anchor J t.l)
        (tone (fun x => r x.1 + z x.2) w) + 8 := by
  rw [← h.toneRight t.u (A.anchor P t.u)]
  apply (h.sub_tone _ _ (fun x => r x.1 + z x.2) _ w).trans
  apply add_le_add
  · have e : A.anchor P t.u ⊠ A.anchor J t.l =
        raise ⟨t.u-t.l, sub_nonneg.mpr t.le⟩ (A.anchor P t.l ⊠ A.anchor J t.l) := by
      erw [raise_pack, shift_anchor]
      change _ = A.anchor _ (t.l + (t.u - t.l)) ⊠ _
      rw [add_sub_cancel]
    rw [e]
    exact h.fee_flow ..
  · rw [show (fun x : P × J => r x.1 + z x.2) - (fun x => z x.2) =
        fun x => r x.1 from funext fun _ => add_sub_cancel_right .., h.toneLeft,
      show (8:ℝ) = 4 * (1 * 2) by norm_num]
    apply h.lower (lower_anchor A _) (by positivity) sw
    intro p q
    rw [tone, norm_mul]
    exact mul_le_mul (hr p) (hw q) (norm_nonneg _) (by norm_num)

variable {d : ℕ} {B : DigitBand Unit}

private lemma slot_test (hs : Straddles B d)
    {s : ℝ} (s0 : 0 < s) (s1 : s ≤ 1)
    {w : Q → ℂ} (sw : EvenList w) (hw : ∀ q, ‖w q‖ ≤ 2) :
    m.fee t.u (A.anchor (DigitRing d) t.l) (tone (fun x => s * digit x) w) ≤
      m.fee t.u (B.step A t 0) (tone (fun x => s * part () x) w) + 8 := by
  rw [DigitBand.step, DigitBand.steps]
  change _ ≤ m.fee _ (run (B.cut 0).split.symm
    (A.anchor (Labels (B.low 0)) t.l ⊠ A.anchor (Labels (B.high 0)) t.u)) _ + _
  let C := B.low 0
  let z (x : Labels C) : ℂ := s * x.xy ()
  rw [h.toneRun, show (fun x => s * part () x) ∘ (B.cut 0).split.symm =
      fun x => z x.1 by funext x; rw [Function.comp_apply, hs.zero.part_val,
        Equiv.apply_symm_apply], h.toneLeft]
  let cut : Unit → ℤ := fun _ => -d
  let H := C.high cut
  have high : (H ()).lo = - (d:ℤ) ∧ (H ()).hi = 0 := by
    have := hs.apply ()
    simp [H, C, cut]
    omega
  have len : (H ()).len = d := by rw [Region.len, high.1, high.2]; simp
  let e : Labels H ≃ DigitRing d :=
    (Equiv.piUnique (fun i => Word (H i))).trans (spoolCast len).toEquiv
  let a (x : Labels H) : ℂ := s * x.xy ()
  have ep : (fun x => s * digit x) ∘ e = a := by
    funext x
    have v : (e x).val = (x ()).val := spoolCast_val len (x ())
    rw [Function.comp_apply, digit, v, show a x = s * x.xy () from rfl,
      Labels.xy, Word.xy, high.1, tick_neg, tick_nat]
    push_cast
    ring
  rw [← run_anchor A e t.l, h.toneRun, ep]
  rw [← run_anchor A (C.cut cut).split.symm t.l, h.toneRun, anchor_prod]
  let r (x : Labels (C.low cut)) : ℂ := s * x.xy ()
  rw [show z ∘ (C.cut cut).split.symm = fun x => r x.1 + a x.2 by
    funext x; simp only [Function.comp_apply, z, r, a, (C.cut cut).join_xy, Pi.add_apply,
      Complex.ofReal_add, mul_add]]
  apply h.peel t a r _ sw hw
  intro x
  rw [show r x = s * x.xy () from rfl, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg s0.le, Real.norm_of_nonneg (show 0 ≤ x.xy () from Word.xy_nonneg _)]
  apply (mul_le_of_le_one_right s0.le _).trans s1
  apply (Word.xy_lt (x ())).le.trans
  rw [show (C.low cut ()).hi = - (d:ℤ) from high.1, tick_neg, tick_nat]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast Digit.prime.one_lt.le))

/-- Cost of damped query. -/
lemma hum {β F s : ℝ}
    (hβ : 0 ≤ β) (β1 : β < 1) (F0 : 0 ≤ F)
    (s0 : 0 < s) (s1 : s ≤ 1) (sF : -Real.log s ≤ F * k^β)
    (hk : 1 ≤ k)
    (big : (Digit.val:ℝ)^2 ≤ k^((1-β)/2)) :
    ∃ d : ℕ, ∀ (B : DigitBand Unit), Straddles B d →
      ∀ C : ℝ, (∀ (Q : Type) [Alphabet Q] (w : Q → ℂ), EvenList w → (∀ q, ‖w q‖ ≤ 2) →
        m.fee t.u (B.step A t 0) (tone (fun x => s * part () x) w) ≤ C) →
        t.width * √((1-β)/4) * √(Real.log k) ≤ 2 * (C + 8 + 32 * (3 + F)) := by
  have γ : 0 ≤ (1 - β)/2 := by linarith
  have b : (1:ℝ) < Digit.val := by exact_mod_cast Digit.prime.one_lt
  have k0 : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨d,hd,hd'⟩ := exists_nat_pow_near (Real.one_le_rpow hk γ) b
  let N := Digit.val ^ d
  have np : (N:ℝ) = (Digit.val:ℝ)^d := by simp [N]
  rw [← np] at hd
  rw [pow_succ, ← np] at hd'
  have nb : (Digit.val:ℝ) < N := by
    rw [sq] at big
    exact lt_of_mul_lt_mul_right (big.trans_lt hd') (by positivity)
  have n1 : 1 < N := by exact_mod_cast b.trans nb
  have nlog : (1-β)/4 * Real.log k ≤ Real.log N := by
    have e : k^((1-β)/2) ≤ (N:ℝ)^2 := hd'.le.trans (by rw [sq]; gcongr)
    have h := Real.log_le_log (by positivity) e
    rw [Real.log_pow, Real.log_rpow k0] at h
    push_cast at h
    linarith
  have nβ : (N:ℝ)^2 * k^β ≤ k := calc
    _ ≤ (k^((1-β)/2))^2 * k^β := by gcongr
    _ = _ := by
      rw [sq, ← Real.rpow_add k0, ← Real.rpow_add k0,
        show (1-β)/2 + (1-β)/2 + β = 1 by ring, Real.rpow_one]
  have nk : (N:ℝ)^2 ≤ k :=
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hk hβ)).trans nβ
  refine ⟨d, fun B hs C hC => ?_⟩
  rw [mul_assoc, ← Real.sqrt_mul (by linarith : 0 ≤ (1-β)/4)]
  apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt nlog) t.width_nonneg).trans
  apply (h.echo t.le n1 s0 s1 nk (C := C + 8) (fun w sw hw =>
    (h.slot_test t hs s0 s1 sw hw).trans (add_le_add (hC _ w sw hw) le_rfl))).trans
  rw [mul_assoc 32]
  gcongr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ k0).mpr
  nlinarith [mul_le_mul_of_nonneg_left nβ F0,
    mul_le_mul_of_nonneg_left sF (sq_nonneg (N:ℝ))]

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
