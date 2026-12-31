module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.Meter.Cell
public import OAI.NumberTheory.Langlands.Transverse.PairAPI
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Simultaneous projection to Borel summands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open MeasureTheory WireSys

variable [Abel C] [Measured C]
  {A : Type} [MeasurableSpace A] {μ : Measure A} {X : C}

structure Simultaneous (μ : Measure A) (X : C) where
  Y : C
  W : C
  battery : len C W = 1
  hy : len C Y = len C X
  m : Meter (Sb Y) A
  cellLen {s} : MeasurableSet s → (len C).sb (m.cell s) = μ.real s * len C X
  e : IsoA (X ⊗ₒ W) (Y ⊗ₒ W)
  works {s} : MeasurableSet s →
    Projects (len C) (e.hom ≫ₐ (m.cell sᶜ).proj ▷ₐ W) (len C (m.cell sᶜ).quot) 0

namespace Simultaneous

variable (d : Simultaneous μ X) {s : Set A}

abbrev summand (s) := (d.m.cell sᶜ).quot

abbrev proj (s) := d.e.hom ≫ₐ (d.m.cell sᶜ).proj ▷ₐ d.W

variable [IsProbabilityMeasure μ]

theorem summand_len (hs : MeasurableSet s) :
    len C (d.summand s) = μ.real s * len C X := by
  have h := (len C).sb_add_quot (d.m.cell sᶜ)
  rw [d.hy, d.cellLen hs.compl, measureReal_compl hs, probReal_univ, sub_mul, one_mul] at h
  exact add_left_cancel (h.trans (sub_add_cancel ..).symm)

/-- Maximal projection formula for cuts in any independent extension system. -/
theorem transverse {S : WireSys C} [S.Independent] (hm : S.mass = len C)
    (p : S.pred X) (hs : MeasurableSet s) :
    rk (S.map (d.proj s) (S.ten.cyl d.W p)) = min (rk p) (μ.real s * len C X) := by
  rw [← d.summand_len hs]
  exact (d.works hs).transverse d.battery hm (flat_of_independent p)

end Simultaneous

end OAI.NumberTheory.Langlands.Transverse
