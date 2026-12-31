module

public import OAI.NumberTheory.Langlands.PNT.Labels
public import OAI.NumberTheory.Langlands.PNT.Rational
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.PNT.Tower
import OAI.NumberTheory.Langlands.PNT.Consequences

/-!
Weighted Chebotarev sums over places above rational primes, testing labels.
The sharp estimates are uniform even through varying towers. See `Labels` for input constructors.

* Individual label, density `1/[K:ℚ]`: `OverLabels.sharp` for explicit constant.
* General test: `OverLabels.sharp_test`, cost multiplied by ℓ¹-norm of test.
* Fixed field versions: `Chebotarev.standard.over` and `.over_test` (unconditional).
-/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Finset Module

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ K]

open Classical in
lemma elementWeight_rat (g : Gal(K/ℚ)) (v : FinPlace ℚ) :
    elementWeight g v =
      ∑ w ∈ FinPlace.placesOver K v.p,
        w.toPlace.weight • (if w.arFrob ℚ = g then (1 : ℝ) else 0) := by
  unfold elementWeight
  rw [FinPlace.over_rat, sum_div]
  refine sum_congr rfl fun w hw => ?_
  rw [w.weight_eq_inv_card, show w.p = v.p by simpa using hw]
  by_cases he : w.arFrob ℚ = g <;> simp [he]

variable {f : K →+* L} {s : Finset Nat.Primes} {A : Set (FinPlace L)}
  {l : FinPlace L → Gal(K/ℚ)} {r : Rate}

lemma OverLabels.model (hl : OverLabels f s A l) (g : Gal(K/ℚ)) :
    ElementModel s g
      (fun v => ∑ u ∈ FinPlace.placesOver L v.p, pointWeight A l g u) where
  nonneg _ := sum_nonneg fun _ _ => pointWeight_nonneg ..
  le_one v := by
    rw [← FinPlace.sum_weight_placesOver L v.p]
    exact sum_le_sum fun _ _ => pointWeight_le ..
  eq v _ hu hv := by
    classical
    rw [elementWeight_rat]
    refine Eq.trans ?_ (sum_placesOver_lift f v.p
      (fun w => if w.arFrob ℚ = g then (1 : ℝ) else 0))
    refine sum_congr rfl fun u h => ?_
    have he : u.p = v.p := by simpa using h
    have hv' : FinPlace.ratEquiv.symm u.p = v := by
      rw [he]
      exact FinPlace.ratEquiv.symm_apply_apply v
    obtain ⟨hm, heq⟩ := hl u (he.symm ▸ hv) (by rwa [hv'])
    simp [pointWeight, hm, heq]

theorem ChebotarevLaw.over (h : ChebotarevLaw r)
    (hl : OverLabels f s A l) (g : Gal(K/ℚ)) :
    HasPrimeLaw r (overPrimes L) (pointWeight A l g) (finrank ℚ K : ℝ)⁻¹ := by
  rw [(grouping_primes _).law]
  exact .of_rat (h.model (hl.model g))

theorem OverLabels.sharp [SharpChebotarev] (hl : OverLabels f s A l) (g : Gal(K/ℚ)) :
    Sharp (overPrimes L) (pointWeight A l g) (finrank ℚ K : ℝ)⁻¹ (chebCost K s) := by
  rw [(grouping_primes _).sharp]
  apply Sharp.of_rat
  simpa using (hl.model g).sharp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ChebotarevLaw.over_test (h : ChebotarevLaw r)
    (hl : OverLabels f s A l) (φ : Gal(K/ℚ) → E) :
    HasPrimeLaw r (overPrimes L) (testWeight A l φ) ((finrank ℚ K : ℝ)⁻¹ • ∑ g, φ g) :=
  .combine (h.over hl) φ (testWeight_eq A l φ)

theorem OverLabels.sharp_test [SharpChebotarev] (hl : OverLabels f s A l) (φ : Gal(K/ℚ) → E) :
    Sharp (overPrimes L) (testWeight A l φ) ((finrank ℚ K : ℝ)⁻¹ • ∑ g, φ g)
      (chebCost K s * ∑ g, ‖φ g‖) :=
  .combine hl.sharp φ (testWeight_eq A l φ)

end OAI.NumberTheory.Langlands.PNT
