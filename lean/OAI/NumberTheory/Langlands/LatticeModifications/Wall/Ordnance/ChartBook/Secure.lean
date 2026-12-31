module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quote

/-!
# Uniform bounds for pricing in a varying external coefficient

This packages estimates for fixed degree j, linear over all
coefficients. Mirrors WTProgram.InjectBound.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open AG Lab
variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
variable {b : A.ChartBook σ} {j : ℕ}
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

/-- Uniform estimate on trusted stamps, of scaling degree j. -/
def Secure (b : A.ChartBook σ) (j : ℕ) (g : b.Stamp → E →ₗ[ℂ] ℂ) : Prop :=
  ∀ T : Tariff, ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃μ y m r⦄, b.Trusted μ → μ.Affords T y m →
    0 < r → (∀ u, r ≤ y u) →
    ∀ z, ‖g μ z‖ ≤ C * m / r ^ j * ‖z‖

namespace Secure

variable {g f : b.Stamp → E →ₗ[ℂ] ℂ}

lemma zero : b.Secure j (0 : b.Stamp → E →ₗ[ℂ] ℂ) :=
  fun _ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ => by simp⟩

lemma add (h : b.Secure j g) (k : b.Secure j f) : b.Secure j (g + f) := by
  intro T
  obtain ⟨C,c,u⟩ := h T
  obtain ⟨D,d,v⟩ := k T
  refine ⟨C + D, add_nonneg c d, ?_⟩
  intro μ y m r a e p q z
  rw [add_mul, add_div, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (u a e p q z) (v a e p q z))

lemma sum {ι : Type*} (s : Finset ι) (g : ι → b.Stamp → E →ₗ[ℂ] ℂ)
    (h : ∀ i, b.Secure j (g i)) :
    b.Secure j (fun μ => ∑ i ∈ s, g i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma comp {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (h : b.Secure j g) (l : F →L[ℂ] E) :
    b.Secure j (fun μ => g μ ∘ₗ l.toLinearMap) := by
  intro T
  obtain ⟨C,c,u⟩ := h T
  refine ⟨C * ‖l‖, mul_nonneg c (norm_nonneg l), ?_⟩
  intro μ y m r a e p q z
  refine (u a e p q (l z)).trans ?_
  calc
    _ ≤ C * m / r ^ j * (‖l‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (l.le_opNorm z)
        (div_nonneg (mul_nonneg c e.nonneg) (pow_nonneg p.le _))
    _ = _ := by ring

lemma radius {y} (h : (orthant σ).Pos y) :
    ∃ r : ℝ, 0 < r ∧ ∀ u, r ≤ y u := by
  cases isEmpty_or_nonempty σ
  · exact ⟨1,one_pos,isEmptyElim⟩
  obtain ⟨u,a⟩ := Finite.exists_min y
  exact ⟨_,h u,a⟩

lemma continuous (h : b.Secure j g) {μ} (a : b.Trusted μ) :
    Continuous (g μ) := by
  obtain ⟨T,y,m,e,v⟩ := a.affords
  obtain ⟨_,p,q⟩ := radius e
  obtain ⟨_,_,u⟩ := h T
  exact ((g μ).mkContinuous _ (u a v p q)).continuous

end Secure
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
