module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Solid

/-! # Usable trait tags for a clip -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait

open Polynomial

variable {R : Roster} {S : Shape R} (T : Trait S)

def Fine (n : ℕ+) : Prop := ∀ i, X ^ ((n : ℕ) + 1) ∣ T.q i

def Clips (n : ℕ+) := T.Solid ∨ T.Fine n

lemma fine_pow (m : ℕ+) {n : ℕ+} (h : n < m) : (T.pow m).Fine n := by
  intro i
  refine dvd_trans (pow_dvd_pow X (show (n:ℕ)+1 ≤ m from h)) ?_
  obtain ⟨v,hv⟩ : X ∣ T.q i :=
    X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact T.vanishes _)
  change X ^ (m : ℕ) ∣ (T.q i).comp _
  rw [hv,mul_comp,X_comp]
  exact dvd_mul_right ..

lemma Fine.dvd {T : Trait S} {n : ℕ+} (h : T.Fine n) {A} [CommRing A]
    [Algebra R.k A] (t : A) (i) : t ^ ((n : ℕ) + 1) ∣ T.eval t i := by
  simpa [eval] using map_dvd (aeval t) (h i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait
