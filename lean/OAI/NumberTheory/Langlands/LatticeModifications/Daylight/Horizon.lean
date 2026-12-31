module
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Circle

/-!
# Daylight horizon

To pay point-lease apertures `a` through `j`, a sufficient-width rate
beyond the horizon. Reserve a factor of two to allow headroom.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Daylight

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {a : S.QuakeShape} (D : Daylight S)

noncomputable def horizon (x : l.RootDay a) (K : Set S.clock.Color) (σ : ℝ) : ℝ :=
  2 / (D.rate l x K * σ)

variable (x : l.RootDay a) (K : Set S.clock.Color) {σ : ℝ}

lemma horizon_pos (hσ : 0 < σ) : 0 < D.horizon x K σ :=
  div_pos (by norm_num) (mul_pos (D.pos ..) hσ)

variable {D x K}

lemma pays (hσ : 0 < σ) {g} (hg : D.horizon x K σ ≤ g) {j v : ℝ}
    (hj : 0 ≤ j) (hv : g * j ≤ v) :
    2 * j ≤ D.rate l x K * σ * v := by
  have h := mul_pos (D.pos l x K) hσ
  calc
    _ ≤ (D.rate l x K * σ * g) * j := by
      apply mul_le_mul_of_nonneg_right _ hj
      exact (div_le_iff₀' h).mp hg
    _ ≤ _ := by
      rw [mul_assoc (D.rate l x K * σ)]
      exact mul_le_mul_of_nonneg_left hv h.le

end OAI.NumberTheory.Langlands.LatticeModifications.Daylight
