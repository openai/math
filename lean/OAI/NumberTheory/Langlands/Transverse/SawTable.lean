module

public import OAI.NumberTheory.Langlands.Transverse.Saw
public import OAI.NumberTheory.Langlands.Transverse.Tails

/-!
# Common batteries for rulers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

theorem Tails.fits_all (h : Tails r) (A : ℕ → C) (ha : ∀ n, r (A n) = 1) :
    ∃ B : C, r B = 1 ∧ ∀ n, FitsIn (A n) B := by
  obtain ⟨B,hB,iso⟩ := h A ha
  have down (n : ℕ) : FitsIn (B n) (B 0) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      obtain ⟨e⟩ := iso n
      exact FitsIn.trans ⟨_, ⟨(tBraid ..).trans e.symm⟩⟩ ih
  exact ⟨_, hB _, fun n => (FitsIn.trans ⟨_, ⟨(iso n).some.symm⟩⟩ (down n))⟩

theorem Flagged.table (h : Flagged r) (tails : Tails r)
    (hu : r (tUnit C) = 1) (hm : ∀ X Y, r (X ⊗ₒ Y) = r X * r Y)
    {s : Set C} (hs : s.Countable) :
    ∃ B, r B = 1 ∧ ∀ X ∈ s, ∀ Y, FitsIn B Y → (Transverse.ruler r X Y).Good r := by
  have := batteryFilter.countable hu hm tails.fits_all
  have := batteryFilter.neBot hu hm
  exact ((batteryFilter.mass r).and
    ((eventually_countable_ball hs).mpr fun X _ => h.ruler X)).exists

end OAI.NumberTheory.Langlands.Transverse
