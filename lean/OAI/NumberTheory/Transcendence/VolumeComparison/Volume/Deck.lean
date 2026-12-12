module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate
public import OAI.NumberTheory.Transcendence.VolumeComparison.ThermalPrices.Cost

/-!
# Inertia symmetry gives deck invariance
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds PeriodBounds.ExactCosts

namespace Test
variable {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
variable (T : Test M Y Q C J K)
variable [Fintype J]

/-- Simultaneous local permutation on individual blocks. -/
def Maps {f : ValuationType} (p p' : Port J K f) (g : Equiv.Perm M.port) : Prop :=
  ∀ i c, p.evalM (T.block i c) = (p'.evalM (T.block i c)).submatrix g g

/-- A deck turn is via a local permutation on each of the register legs
and simultaneous permutation of the hub. -/
def Inert (e : J → ℕ+) (S : J → ℝ) (σ : K →+* ℂ) : Prop :=
  ∀ θ ψ : J → Circle, (∀ j, θ j ^ (e j : ℕ) = ψ j ^ (e j : ℕ)) →
    ∃ g : Equiv.Perm M.port, M.net.Local M.net g ∧
      T.Maps (.tinted σ e S θ) (.tinted σ e S ψ) g

variable [Fintype C] [Nonempty C]
variable {T} {f : ValuationType} {p p' : Port J K f} {g : Equiv.Perm M.port}

theorem Maps.run (h : T.Maps p p' g) (w : C → ℂ) :
    T.run p w = (T.run p' w).submatrix ((Equiv.refl _).prodCongr g)
      ((Equiv.refl _).prodCongr g) := by
  ext x y
  rw [Matrix.submatrix_apply]
  unfold Test.run stitch
  unfold Maps at h
  simp only [Matrix.of_apply, h]
  rfl

variable [Fintype Q] {t : ℝ}

theorem Maps.fee (h : T.Maps p p' g) (hg : M.net.Local M.net g)
    (w : C → ℂ) (P : f.Price t) : T.fee p w P = T.fee p' w P := by
  ext u
  unfold Test.fee water
  rw [h.run]
  congr 2
  split
  · refine cost_equiv f P (e := Equiv.prodCongr
      ((Equiv.refl Q).prodCongr g)
      ((Equiv.refl (Y → C)).prodCongr g)) ?_ (vec (T.run p' w))
    intro s x y h
    exact ⟨fun r => congrArg ((Equiv.refl Q).prodCongr g) (h.1 r),
      fun z r => ⟨(h.2 z r).1, hg z (h.2 z r).2⟩⟩
  · rfl

theorem Inert.deck {e : J → ℕ+} {S : J → ℝ} {σ : K →+* ℂ}
    (h : T.Inert e S σ) (w : C → ℂ) (P : Thermal t) : T.Deck e S w σ P := by
  intro θ ψ eq
  obtain ⟨g,hg,k⟩ := h θ ψ eq
  exact k.fee hg w P

end Test
end OAI.NumberTheory.Transcendence.VolumeComparison
