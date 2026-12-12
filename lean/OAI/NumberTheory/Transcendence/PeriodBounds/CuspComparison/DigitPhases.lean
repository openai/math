module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FractionalShift

/-! # Testing a cold digit

A symmetric ghost list obtained from *two* independent copies
by subtraction; works for any alphabet-compatible cyclic modulus.
Use the transfer law of the meter to a classical shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

/-- Unit fraction in a cyclic register. -/
def digit {N : ℕ} (a : ZMod N) : ℂ := a.val / (N : ℂ)

/-- Difference frequencies on two copies, with factor s. -/
def wave (N : ℕ) (s : ℂ) (q : ZMod N × ZMod N) : ℂ :=
  s * (digit q.1 - digit q.2)

lemma even_wave (N : ℕ) (s : ℂ) : EvenList (wave N s) :=
  ⟨Equiv.prodComm .., fun _ => (by simp [wave]; ring)⟩

lemma norm_digit {N : ℕ} [NeZero N] (a : ZMod N) : ‖digit a‖ ≤ 1 := by
  have := NeZero.pos N
  simpa only [digit, norm_div, Complex.norm_natCast] using (div_le_one (show (0:ℝ) < N by positivity)).mpr
    (show (a.val:ℝ) ≤ N by exact_mod_cast a.val_lt.le)

lemma norm_wave {N : ℕ} [NeZero N] (s : ℂ) (q : ZMod N × ZMod N) :
    ‖wave N s q‖ ≤ 2 * ‖s‖ := by
  have h := norm_sub_le (digit q.1) (digit q.2)
  rw [wave, norm_mul, mul_comm 2]
  gcongr
  linarith [norm_digit q.1, norm_digit q.2]

def spike (k : ℝ) (N : ℕ) : ℂ := 2 * Real.pi * Complex.I * (N / (k : ℂ))

abbrev whistle (k : ℝ) (N : ℕ) := wave N (spike k N)

lemma norm_whistle {N : ℕ} [NeZero N] {k : ℝ} (hk : 0 < k)
    (q : ZMod N × ZMod N) :
    ‖whistle k N q‖ ≤ 16 * (N / k) := by
  refine (norm_wave ..).trans ?_
  simp [spike, abs_of_pos hk, abs_of_pos Real.pi_pos]
  nlinarith [mul_nonneg (show 0 ≤ 4 - Real.pi by linarith [Real.pi_le_four])
    (show 0 ≤ N / k by positivity)]

variable [Digit] {A : Arena} {X Y : Type}

/-- In displacement by the classical shear, the entropy defect
is paid at the Lipschitz rate of the target reading. -/
lemma defect_price [Arena.Reading] [AddCommGroup Y] (j : X → Y) (a : A X) (b : A Y) :
    defect j a b ≤ √(width Y) * displacement j a b := by
  have := A.alphabet a
  have := A.alphabet b
  have h := (lipschitz_entropy Prod.snd).dist_le_mul (run (shear j) (a ⊠ b)) (a ⊠ b)
  have e : entropy (a ⊠ b) Prod.snd = - A.length b :=
    (entropy_pack_right a b id).trans (entropy_id _)
  simp only [Real.dist_eq, entropy_run, e, shannon_snd, sub_neg_eq_add] at h
  exact (le_abs_self _).trans h

namespace Meter.Laws
variable [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll)
include h

variable {N : ℕ} [NeZero N] [Alphabet (ZMod N)]

lemma fee_cycl (hk : 0 < k) (u : ℝ) (a : A X) (j : X → ZMod N) :
    m.fee u a (cycl k j) =
      m.fee u a (tone (digit ∘ j) (whistle k N)) := by
  let e : Equiv.Perm (ZMod N × ZMod N) :=
    ⟨fun q => (q.1 - q.2, q.2), fun q => (q.1 + q.2, q.2), by intro; simp, by intro; simp⟩
  rw [← h.larger (ZMod N) u a (cycl k j),
      ← h.perm u a e (fun x q => cycl k j x q.1)]
  apply h.periodic
  rintro x ⟨b,c⟩
  simp only [e, Equiv.coe_fn_mk, tone, cycl, whistle, wave, spike, digit, Function.comp_apply]
  have dvd : (N:ℤ) ∣ ((b-c).val : ℤ) - (b.val - c.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨n, hn⟩ := dvd
  have e : ((b-c).val : ℂ) = (N:ℂ)*n + (b.val - c.val) := by
    exact_mod_cast sub_eq_iff_eq_add.mp hn
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n * (j x).val, ?_⟩
  rw [e]
  push_cast
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

lemma test_defect [Arena.Reading] (hk : 0 < k) {l u : ℝ} (hl : l ≤ u)
    {a : A X} (ha : Lower l a) (j : X → ZMod N) :
    defect j a (A.anchor (ZMod N) u) ≤
      √(Real.log N) * (2 * m.fee u a (tone (digit ∘ j) (whistle k N))) := by
  rw [← h.fee_cycl hk]
  have e : width (ZMod N) = Real.log N := by simp [width, Nat.card_eq_fintype_card]
  rw [← e]
  exact (defect_price ..).trans
    (mul_le_mul_of_nonneg_left (h.transfer hl ha j) (Real.sqrt_nonneg _))

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
