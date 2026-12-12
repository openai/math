module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test

/-!
# TestBound

As `Ready`, dropping the bound on the number of variables.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Puiseux

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
variable [Fintype C] [Fintype J] [NumberField K]
variable (T : Test M Y Q C J K)

structure TestBound (d : Level) (N : ℝ) {e : J → ℕ+}
    (S : J → ℝ) (s : GrowthBudget K e) : Prop where
  one : 1 ≤ N
  cols : Fintype.card C ≤ N
  flags : Y.card ≤ N
  rad : M.rad ≤ (d.lam * d.k) * N
  flag_rad : ∀ y ∈ Y, |y| ≤ (d.lam * d.k) * N
  dim : d.lam ^ 2 * Real.log (Fintype.card M.port) ≤ (d.R / d.k) ^ 2 * N
  scores : ∀ c, |T.score c| ≤ d.R * N
  depth : ∀ j, 0 < S j
  pit : d.lam * s.pit S ≤ d.R * N
  full : ∀ i c, s.Full (T.block i c)

variable {T}

theorem Ready.freeboard {d : Level} {N : ℝ} {e : J → ℕ+} {S : J → ℝ}
    {s : GrowthBudget K e} (hr : T.Ready d N S s) : T.TestBound d N S s :=
  { hr with }

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
