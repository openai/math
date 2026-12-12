module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test

/-!
# Sectors

As in *p-adic Schanuel* §8 (column counts, separate from scoring).
Many related earlier uses of types, score sectors, etc.;
here a direct formulation with our matrix series.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Puiseux Tensor

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
variable (T : Test M Y Q C J K) [Fintype C] [Nonempty C]

abbrev Labels (_T : Test M Y Q C J K) :=
  (Q × M.port) × (bands M Y C).port

def unscored : T.Labels → Puiseux J K :=
  Function.uncurry (stitch M Y T.block)

/-- Read one of the synchronized flags. -/
def label (x : T.Labels) : C :=
  x.2.1 ⟨T.nonempty.choose, T.nonempty.choose_spec⟩

theorem flags_eq_label {x : T.Labels} (hne : T.unscored x ≠ 0) :
    x.2.1 = fun _ => T.label x := by
  have : ∃ c, x.2.1 = fun _ => c := by
    by_contra! h
    exact hne (stitch_off _ _ _ _ _ h)
  obtain ⟨c,h⟩ := this
  unfold label
  rw [h]

variable {l : ℕ}

open scoped Classical

/-- Column counts. -/
def counts (x : Fin l → T.Labels) : C → ℤ :=
  ∑ a, Pi.single (T.label (x a)) 1

/-- Labels indeed give the flags on every surviving entry in the power. -/
theorem flags_eq_power (x : Fin l → T.Labels) (hne : tpow T.unscored l x ≠ 0)
    (a : Fin l) :
    (x a).2.1 = fun _ => T.label (x a) :=
  T.flags_eq_label fun h => hne (Finset.prod_eq_zero (Finset.mem_univ a) h)

/-- The coefficient in the count sector (before scoring). -/
def sector (l : ℕ) (i : J → ℤ) (ν : C → ℤ) (x : Fin l → T.Labels) : K :=
  if T.counts x = ν then (tpow T.unscored l x).coeff i else 0

theorem counts_sum (x : Fin l → T.Labels) : ∑ c, T.counts x c = l := by
  simp only [counts, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

theorem counts_nonneg (x : Fin l → T.Labels) : 0 ≤ T.counts x := by
  intro c
  rw [counts, Finset.sum_apply]
  exact Finset.sum_nonneg fun a _ => by rw [Pi.single_apply]; split <;> simp

theorem sector_valid {i : J → ℤ} {ν : C → ℤ} (hne : T.sector l i ν ≠ 0) :
    0 ≤ ν ∧ ∑ c, ν c = l := by
  obtain ⟨x,h⟩ := Function.ne_iff.mp hne
  by_cases eq : T.counts x = ν
  · subst ν
    exact ⟨T.counts_nonneg x,T.counts_sum x⟩
  · simp [sector,eq] at h

/-- Sector score. -/
def toll (ν : C → ℤ) : ℝ := ∑ c, ν c * T.score c

theorem toll_counts (x : Fin l → T.Labels) :
    T.toll (T.counts x) = ∑ a, T.score (T.label (x a)) := by
  simp only [toll, counts, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
