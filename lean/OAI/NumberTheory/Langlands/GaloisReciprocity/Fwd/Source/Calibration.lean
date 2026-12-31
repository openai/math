module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Scale
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Alias

/-!
# Uniform calibration

Choosing the approximation epoch slowly enough to allow sparse aliases along
with small amplitude error. No synchronization with primes needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open Real

lemma slow {P : ℕ → ℝ → Prop} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ M in atTop, P M ε) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ M in atTop, P M (ε M) := by
  classical
  let f (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ev (n) := h (f n) (by unfold f; positivity) (by
    unfold f; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  let g M := Nat.findGreatest (fun n ↦ P M (f n)) M
  have lim : Tendsto g atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [eventually_ge_atTop n, ev n] with M le p
    exact Nat.le_findGreatest le p
  refine ⟨f ∘ g, tendsto_one_div_add_atTop_nhds_zero_nat.comp lim, ?_⟩
  filter_upwards [ev 0] with M p
  exact Nat.findGreatest_spec (P := fun n ↦ P M (f n)) (Nat.zero_le M) p

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

/-- Unscaled linear reconstruction, in normalized powers. The charged coefficient
is the one moved to the integral model (before adjusting amplitudes). -/
structure Echo (M : ℕ) (p : Nat.Primes) (b : Ori)
    {I : Type} [Fintype I] (t : I → ℤ) (a : I → A) (d : ℕ) : Prop where
  rent (i : I) : m.Rent p (sign b * t i) (a i)
  cost (i : I) : m.Stamp M 2 d (m.lease p (sign b * t i) (a i))
  equation : ∀ z ∈ m.L p, ∑ i, a i * (z ^ sign b) ^ t i = 1

def Returns (M L : ℕ) (ε : ℝ) :=
  ∀ p ∈ m.s.good, ∀ b : Ori, ∃ (t : Fin (L + 1) → ℕ) (a : Fin (L + 1) → A),
    m.Echo M p b (b.shift ∘ t) a (p.val ^ M) ∧
    ∀ i, 2 ≤ t i ∧ t i ≤ M ∧ ‖m.σ (a i) - if i.val = 0 then 1 else 0‖ ≤ ε

lemma cop {p : Nat.Primes} (hp : p ∈ m.s.good) : ℓ.Coprime p.val :=
  (Nat.coprime_primes (Fact.out : ℓ.Prime) p.prop).mpr (m.away hp).symm

-- Sparse alias with charged adjusted coefficients. Same relation for
-- low as high, using backward steps.
lemma returns_exists : ∃ L, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ M in atTop, m.Returns M L ε := by
  obtain ⟨L, h⟩ := m.echo
  refine ⟨L, fun ε he he' ↦ ?_⟩
  obtain ⟨q, R, T, C, _, qc, k⟩ := h ε he he'
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (R + m.w * T),
    pool_absorb q qc 1, budget_large C, eventually_ge_atTop 1]
    with M short long pay bd hm
  have qpool : q ∣ pool ℓ M := by
    have one : 1 ≤ (M : ℝ) ^ 79 := one_le_pow₀ (by exact_mod_cast hm)
    simpa using pay 1 (by simpa)
  intro p hp b
  obtain ⟨t, a, s, e⟩ := k p
  have shift (i) : sign b * (b.shift ∘ t) i = t i := by
    cases b <;> simp [sign, Ori.shift]
  refine ⟨t, a, ⟨fun i ↦ by rw [shift]; exact (s i).2.2.2.1,
    fun i ↦ ?_, fun z hz ↦ ?_⟩, fun i ↦
    ⟨(s i).1, (s i).2.1.trans short, (s i).2.2.2.2⟩⟩
  · rw [shift]
    have boost_cost : Small (p.val ^ (m.w * t i)) 1 (m.b p ^ (-(t i : ℤ))) := by
      simpa [pow_mul] using (m.b_inv p).pow (t i)
    refine Stamp.cost ⟨(m.cop hp).pow_right M, Small.of_emb ?_⟩ (show 1 ≤ 2 by decide)
    rw [pow_one, pow_one, (s i).2.2.2.1]
    refine ((s i).2.2.1.mul boost_cost).mono ?_ (by simpa)
    rw [mul_assoc, ← pow_add]
    exact mul_dvd_mul qpool (pow_dvd_pow _ ((Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (s i).2.1) R).trans long))
  · simp only [← zpow_mul, shift, zpow_natCast]
    exact e z hz

-- Choice with error tending to zero: pay for these relations
-- and also for the rounding tolerance.
structure Calibration where
  L : ℕ
  ε : ℕ → ℝ
  scale : ℕ → m.Scale
  tends : Tendsto ε atTop (𝓝 0)
  good : ∀ᶠ M in atTop, (scale M).Good M (ε M) ∧ m.Returns M L (ε M)

lemma calibration : Nonempty m.Calibration := by
  obtain ⟨L, h⟩ := m.returns_exists
  obtain ⟨ε, t, g⟩ := slow (P := fun M e ↦ ∃ s : m.Scale, s.Good M e ∧ m.Returns M L e) (by
    intro e he he'
    filter_upwards [m.scale he, h e he he'] with M hs hr
    exact ⟨hs.choose, hs.choose_spec, hr⟩)
  choose! s hs using fun M (h : ∃ s : m.Scale, s.Good M (ε M) ∧ m.Returns M L (ε M)) ↦ h
  exact ⟨L, ε, s, t, g.mono hs⟩

namespace Calibration

variable {m} (c : m.Calibration)

def η (M : ℕ) := exp (c.ε M + m.w * (M : ℝ)⁻¹) - 1

lemma ε_le (M) : c.ε M ≤ c.η M := by
  have : 0 ≤ m.w * (M : ℝ)⁻¹ := by positivity
  unfold η
  linarith [add_one_le_exp (c.ε M + m.w * (M : ℝ)⁻¹)]

lemma tends_η : Tendsto c.η atTop (𝓝 0) := by
  unfold η
  simpa using ((c.tends.add
    (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (m.w : ℝ))).rexp.sub_const 1)

lemma uniform (e : ℝ) (he : 0 < e) :
    ∃ δ > 0, ∀ᶠ M in atTop, ∀ b x y, |y - x| ≤ δ → |(c.scale M).fac b x y - 1| ≤ e := by
  let d := log (e + 1) / 2
  have hd : 0 < d := by dsimp [d]; exact half_pos (log_pos (by linarith))
  refine ⟨d / (m.w + 1), by positivity, ?_⟩
  filter_upwards [c.good, c.tends.eventually (ge_mem_nhds hd)] with M g de b x y le
  refine (g.1.error b x y).trans ?_
  rw [sub_le_iff_le_add, ← le_log_iff_exp_le (by positivity)]
  have : |y - x| * (m.w + 1) ≤ d := (le_div_iff₀ (by positivity)).mp le
  dsimp [d] at *
  linarith [abs_nonneg (y - x)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model.Calibration
