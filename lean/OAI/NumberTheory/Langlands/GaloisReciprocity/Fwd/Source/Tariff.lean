module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Calibration
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Dictionary

/-!
# Height tariff for jumps and dictionary reconstruction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open Real Packet

-- Costing jumps with both positions in range.
def Near (M : ℕ) (p : Nat.Primes) (j : ℤ) := |(j : ℝ)| * logPrime p ≤ 2 * (M : ℝ) ^ 79

lemma Near.of_shift {M p i j x} (h : ok M (shift x p i)) (g : ok M (shift x p j)) :
    Near M p (j - i) := by
  rw [Near, Int.cast_sub]
  calc
    _ ≤ |((j : ℝ) - i)* logPrime p| := by rw [abs_mul]; gcongr; exact le_abs_self _
    _ = |shift x p j - shift x p i| := by unfold shift; congr 1; ring
    _ ≤ _ := by unfold ok at *; linarith [abs_sub (shift x p j) (shift x p i)]

lemma Near.of_center {M p j x} (h : ok M x) (g : ok M (shift x p j)) : Near M p j := by
  simpa using Near.of_shift (i := 0) (by simpa [shift]) g

lemma Near.duration {M p j} (h : Near M p j) :
    |(j : ℝ)| ≤ (2 / logPrime p) * (M : ℝ) ^ 79 := by
  have pos : 0 < logPrime p := log_pos (by exact_mod_cast p.prop.one_lt)
  rwa [div_mul_eq_mul_div, le_div_iff₀ pos]

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

lemma paid_dict (p : Nat.Primes) (hp : p ∈ m.s.good) :
    ∀ᶠ M in atTop, ∀ (b : Ori) (i j : ℤ), (∀ t : m.T p, Near M p (j + t.val - i)) →
      ∃ a : m.T p → A, m.Echo M p b (fun t ↦ j + t.val - i) a 1 ∧
        ∀ t, m.σ (a t) = b.act (m.coord p j i t) := by
  let K := 2 / logPrime p
  let y := m.b p
  let d := p.val ^ m.w
  let h := (p.val : ℝ) ^ m.w
  have pos : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_lt.le
  have cd : ℓ.Coprime d := (m.cop hp).pow_right _
  have sy : Small d h y := (m.b_small p).mono (one_dvd _) le_rfl
  have iy : Small d h y⁻¹ := (m.b_inv p).mono dvd_rfl (one_le_pow₀ pos)
  filter_upwards [absorb_signed y d cd K h (by unfold h; positivity) sy iy,
    absorb_pow (F := A) (d ^ m.n) (cd.pow_right _) K (2 ^ m.n) (by positivity)]
    with M ch fee b i j near
  obtain ⟨a, s, e, α⟩ := m.express_coeff p b i j
  have rent := m.expr_rents p b i j a e
  refine ⟨a, ⟨rent, fun t ↦ ?_, e⟩, α⟩
  refine ⟨by simp, Small.of_emb ?_⟩
  rw [rent, mul_one, sq, sq]
  have bound : ((i - j).natAbs : ℝ) ≤ K * (M : ℝ) ^ 79 := by
    simpa [K, abs_sub_comm] using (near ⟨0, m.r_pos p⟩).duration
  refine (fee _ bound _ (by simpa [pow_mul, d] using s t)).mul (ch _ ?_)
  cases b <;> simpa [sign, K, abs_sub_comm] using (near t).duration

-- Raw trace is affordable: for j nonnegative this works even uniformly in p,
-- because there's no denominator cost.
def Settled (M : ℕ) (p : Nat.Primes) (j : ℤ) :=
  Near M p j → ∃ x, m.Stamp M 1 1 x ∧
    m.E.emb x = ((m.L p).map fun z ↦ (m.b p * z) ^ j).sum

lemma settles :
    ∀ᶠ M in atTop, ∀ (p : Nat.Primes) (j : ℤ),
      (Near M p j → p.val ^ (2 * m.w * (-j).toNat) ∣ pool ℓ M) → m.Settled M p j := by
  filter_upwards [budget_absorb (m.n + 2 * m.w), eventually_ge_atTop 1]
    with M bh hm p j d near
  obtain ⟨x, e, s⟩ := m.trace_height p j
  refine ⟨x, stamp_of (s.mono (d near) (le_trans ?_ bh)), e⟩
  rw [add_mul, exp_add]
  apply mul_le_mul
  · have : 1 ≤ (M : ℝ) ^ 79 := one_le_pow₀ (by exact_mod_cast hm)
    nlinarith [add_one_le_exp (m.n * (M : ℝ) ^ 79), Nat.cast_nonneg (α := ℝ) m.n]
  · have lp : exp (logPrime p) = p.val := exp_log (by exact_mod_cast p.prop.pos)
    rw [← lp, ← exp_nat_mul, exp_le_exp]
    have le := mul_le_mul_of_nonneg_left near (Nat.cast_nonneg (α := ℝ) m.w)
    simp; linarith
  · positivity
  · positivity

lemma settled_nonneg :
    ∀ᶠ M in atTop, ∀ (p : Nat.Primes) (j : ℤ), 0 ≤ j → m.Settled M p j := by
  filter_upwards [m.settles] with M h p j hj
  exact h p j (by simp [show (-j).toNat = 0 by omega])

lemma settled_prime (p : Nat.Primes) (hp : p ∈ m.s.good) :
    ∀ᶠ M in atTop, ∀ j, m.Settled M p j := by
  filter_upwards [m.settles, pool_absorb (p.val ^ (2 * m.w))
    ((m.cop hp).pow_right _) (2 / logPrime p)] with M h d j
  refine h _ _ (fun near ↦ ?_)
  have le : (-j).toNat ≤ j.natAbs := by omega
  rw [pow_mul _ (2 * m.w)]
  refine d _ (le_trans (Nat.cast_le.mpr le) ?_)
  simpa using near.duration

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
