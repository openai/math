module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open Filter OZero

/-- Any finite request list (given ceilings) can be met even by one common duration. -/
theorem common {ι : Type} [Finite ι] (w : ι → Sigils) (H : ι → ℝ) :
    ∀ᶠ d in (atTop : Filter ℝ), ∀ i h, h ≤ H i → Long (w i) (fun _ => d) h := by
  rw [eventually_all]
  intro i
  have through : ∀ᶠ d in (atTop : Filter ℝ), ∀ b : (w i).forget,
      ((w i).micro b).peak * H i ≤ d :=
    eventually_all.mpr fun b => eventually_ge_atTop _
  filter_upwards [through] with d hd h le b hb
  exact (mul_le_mul_of_nonneg_left le (Micro.peak_pos _).le).trans (hd ⟨b,hb⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
