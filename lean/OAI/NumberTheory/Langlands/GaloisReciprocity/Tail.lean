module

public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.WeilHeight

/-!
# Height sharpening

P8 thm:height-linear and height:thm:tail, strengthened.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Filter

/-- `c` is a continuous central class function of finite translation rank and
finitely ramified. Its values at arithmetic Frobenius are (except perhaps
finitely many) in the integers of a single number field and satisfy a
polylogarithmic height bound. Then in fact the height has a **linear** bound
at all but finitely many primes.

`K` may be a finite extension of Qp or any subfield of QpBar. -/
def Tail : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] [TopologicalSpace K] (σ : K →+* QpBar p),
    Continuous σ →
    ∀ (c : AbsGal ℚ → K), FrobeniusFunction c →
    ∀ (E : Type) [Field E] [NumberField E] (q : E →+* QpBar p) (C b : ℝ),
    (∀ᶠ v : FinPlace ℚ in cofinite,
      (∃ z : E, IsIntegral ℤ z ∧ σ (c v.aFrob) = q z) ∧
      weilHeight (σ (c v.aFrob)) ≤ C * Real.log v.q ^ b) →
    ∃ D : ℝ, ∀ᶠ v : FinPlace ℚ in cofinite,
      weilHeight (σ (c v.aFrob)) ≤ D * Real.log v.q

/-- In particular we can assume finite-dimensionality using the convention
of P8 def:height-thin. -/
theorem finiteTranslates_of_inverted
    {K G : Type} [Field K] [Group G] (c : G → K)
    (hc : ∀ x y, c (x * y) = c (y * x))
    (h : FiniteDimensional K (Submodule.span K (Set.range fun y x => c (y * x⁻¹)))) :
    FiniteTranslates c := by
  let L : (G → K) →ₗ[K] (G → K) := ⟨⟨fun f x => f x⁻¹, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hL : Submodule.map L (Submodule.span K (Set.range fun y x => c (y * x⁻¹))) =
      translateSpan c := by
    rw [Submodule.map_span, ← Set.range_comp, translateSpan]
    congr 2
    funext y x
    change c (y * x⁻¹⁻¹) = c (x * y)
    rw [inv_inv, hc]
  rw [FiniteTranslates, ← hL]
  infer_instance

end OAI.NumberTheory.Langlands.GaloisReciprocity
