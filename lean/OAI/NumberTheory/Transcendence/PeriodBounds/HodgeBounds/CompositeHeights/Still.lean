module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Pin
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction

/-!
# Dummy variable

API silent in first variable, via vein/laurent. Thus evaluation and
absolute convergence read on the second variable alone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open VolumeComparison Puiseux HahnSeries LaurentSeries

section

variable {K : Type} [CommRing K] {W : Type*} [NormedField W]
  {σ : K →+* W} {x y : Bool → W} {f : Puiseux Bool K}

lemma silent_laurent (g : K⸨X⸩) : Silent true (laurent false g) := by
  intro i hi
  by_cases h : i ∈ Set.range (Pi.single false)
  · obtain ⟨_, rfl⟩ := h
    simp
  exact (hi (coeff_laurent_off _ _ h)).elim

lemma Silent.laurent_vein (h : Silent true f) : laurent false (vein f) = f := by
  ext i
  by_cases k : i ∈ Set.range (Pi.single false)
  · obtain ⟨n, rfl⟩ := k
    rw [coeff_laurent, coeff_vein]
    congr 1
    ext b
    cases b <;> simp
  rw [coeff_laurent_off _ _ k]
  symm
  by_contra p
  exact k ⟨i false, by ext b; cases b <;> simp [h i p]⟩

lemma Silent.eval_eq (h : Silent true f) (he : x false = y false) :
    eval σ x f = eval σ y f := by
  rw [← h.laurent_vein, eval_laurent, eval_laurent, he]

lemma Silent.absolute_iff (h : Silent true f) (he : x false = y false) :
    Absolute σ x f ↔ Absolute σ y f := by
  rw [← h.laurent_vein, absolute_laurent, absolute_laurent, he]

/-- Subalgebra of series in the second variable. -/
def still (K : Type) [CommRing K] : Subalgebra K (Puiseux Bool K) where
  __ := (laurent false).range
  algebraMap_mem' k := by
    refine ⟨C k, ?_⟩
    rw [laurent_C]
    rfl

lemma mem_still : f ∈ still K ↔ Silent true f :=
  ⟨by rintro ⟨_, rfl⟩; exact silent_laurent _, fun h => ⟨_, h.laurent_vein⟩⟩

lemma C_mem_still (k : K) : C k ∈ still K :=
  ⟨_, laurent_C _ _⟩

end

lemma silent_up {K L : Type} [Field K] [Field L] (φ : K →+* L) (j) (f : Puiseux Bool K) :
    Silent j (up φ f) ↔ Silent j f := by
  rw [Silent, support_up, Silent]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
