module

public import OAI.NumberTheory.Langlands.PrimeDensity
public import OAI.NumberTheory.Langlands.WeilHeight

/-!
# Size tests along primes

Height condition and quantitative separation for P7 weighted traces.
`primeDensityPlaces` tests absolute degree-one places and allows
`o(X/log X)` exceptions up to norm `X`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {K : Type}

section Height

variable [Field K] [CharZero K]

/-- Values in one field of numbers, with a logarithmic height bound. -/
def HeightCondition (f : FinPlace F → K) (l : Filter (FinPlace F)) : Prop :=
  ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧
    ∃ A : ℝ, ∀ᶠ v in l, f v ∈ E ∧ weilHeight (f v) ≤ A * Real.log v.q

/-- One common denominator works. -/
def BoundedDen (f : FinPlace F → K) (l : Filter (FinPlace F)) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ᶠ v in l, IsIntegral ℤ ((n : K) * f v)

variable {f g : FinPlace F → K} {l m : Filter (FinPlace F)}

theorem HeightCondition.mono (h : HeightCondition f l) (le : m ≤ l) :
    HeightCondition f m := by
  obtain ⟨E, he, A, hA⟩ := h
  exact ⟨E, he, A, hA.filter_mono le⟩

theorem HeightCondition.congr (h : HeightCondition f l) (eq : f =ᶠ[l] g) :
    HeightCondition g l := by
  obtain ⟨E, he, A, hA⟩ := h
  exact ⟨E, he, A, (hA.and eq).mono fun _ hv => hv.2 ▸ hv.1⟩

end Height

section Separation

variable [NormedField K] [CharZero K]

/-- At this complexity all approximants from the given field are far. -/
def Far (y : K) (E : IntermediateField ℚ K) (X A B : ℝ) : Prop :=
  ∀ x ∈ E, Module.finrank ℚ E * (1 + weilHeight x) ≤ A * Real.log X →
    X ^ (-B * A) < ‖y - x‖

/-- DF separation count (rational primes). -/
def farCount (f : FinPlace F → K) (S : Set (FinPlace F))
    (C B A X : ℝ) (E : IntermediateField ℚ K) : ℕ :=
  {q : Nat.Primes | (q.val : ℝ) ∈ Set.Icc X (C * X) ∧
    ∃ v ∈ S, v.p = q ∧ Far (f v) E X A B}.ncard

/-- Separation estimate DF. `S` is the sample of places. The threshold
can depend on `A`, but `C, B, δ` cannot. -/
def Separation (f : FinPlace F → K) (S : Set (FinPlace F)) : Prop :=
  ∃ C > 1, ∃ B > 0, ∃ δ > 0, ∀ A : ℝ, 1 ≤ A →
    ∀ᶠ X in atTop, ∀ E : IntermediateField ℚ K, FiniteDimensional ℚ E →
      δ * X / Real.log X ≤ farCount f S C B A X E

end Separation

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
