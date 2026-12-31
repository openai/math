module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.PieWeather
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Raising frame guards through pricing depth

Weather controls denominators at a shallow depth. Amplify precision
by `p^k`, choosing `k` between the exponents 0.010 and 0.020. Period
thickness is estimated *from the original denominators*, then scaled.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Analysis.Langlands

open Rates Filter Real Digit
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

@[expose] def Snow (l : S.Scope p) (F₀ : S.Metar) (B s R : ℝ) : Prop :=
  ∃ m : ℕ, ∀ u > 0, pot s 0.020 * u ≤ logP p →
    ∀ {a t} (X : l.Plate a t), X.Weather F₀ s u →
    ∀ x : S.clock.Color, ‖x‖ ≤ B → ∀ v b,
      let d := S.dial x v
      (X.period d b (-m)).Thick (pot s 0.040) ∧
      (X.period d b m).Thick (pot s 0.040) ∧
      ∀ j ≤ R, Fr.Bounds (X.rung b (-m)) (X.rung b m) (X.path d b j).M (depth s u)

private lemma limits (A : ℝ) {C c x : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hx : 2 ≤ x) (n b r : ℕ) : ∀ᶠ s in atTop,
      let k := ⌊s ^ (0.015:ℝ)⌋₊
      x^k / cap s ≤ pot s 0.020 ∧

      pot s 0.010 ≤ c * (x^k / cap s) * exp (-(A * log s)) ∧
      1 ≤ pot s 0.030 ∧
      C * pot s 0.030 * x^(n + k*b + r) ≤ pot s 0.040 := by
  apply Growth.atTopReal
  intro U _ hs
  simp only [eventually_and, cap, pot]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals growth [hs,hx,hC,hc]


lemma eventually_snow (hh : l.HeightLaws) (F₀ : S.Metar) (B A : ℝ) :
    ∀ᶠ s in atTop, l.Snow F₀ B s (A * log s) := by
  have hp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  obtain ⟨c,hc,r,hr⟩ := hh.bounds B
  obtain ⟨C,hC,th⟩ := hh.period_thick B F₀.denom F₀.compact
  filter_upwards [limits A hC hc hp F₀.denom (Fintype.card S.Leg) r] with s lim
  let k := ⌊s ^ (0.015:ℝ)⌋₊
  let z := (p.val:ℝ)^k / cap s
  let m := F₀.denom + k * Fintype.card S.Leg + r
  obtain ⟨(h1 : z ≤ _), h2, h3, h4⟩ := lim
  refine ⟨m, ?_⟩
  intro u hu he a t X hw x hx v b
  have raw : 0 < u / cap s := by positivity
  have thick (j : ℤ) (hj : j.natAbs = m) :=
    (th ⟨_, raw, hw.clear⟩ h3 hw.height hx v b j).mono
      (show _ ≤ pot s 0.040 by rw [hj]; exact h4)
  refine ⟨thick _ (by simp), thick _ (by simp), ?_⟩
  have hs : X.Shallow (z * u) := fun i =>
    Fr.ideal_anti (mul_le_mul_of_nonneg_right h1 hu.le) (hw.shallow i)
  have eq : u / cap s * (p.val:ℝ)^k = z * u := by unfold z; ring
  have hz := hh.clear hw.realized hw.clear raw k (eq.symm ▸ hs)
  rw [eq] at hz
  have hzp : 0 < z := by
    have hp0 : 0 < (p.val:ℝ) := by linarith
    unfold z; positivity
  have small := (mul_le_mul_of_nonneg_right h1 hu.le).trans he
  intro j hj
  refine (hr hw.realized (mul_pos hzp hu) small hs hz hx v b j (m := m) le_rfl).mono ?_
  refine (mul_le_mul_of_nonneg_right h2 hu.le).trans ?_
  rw [mul_right_comm, mul_assoc c _ u]
  gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
