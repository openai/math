module

public import OAI.NumberTheory.Langlands.StairStripe
import OAI.Combinatorics.Langlands.StairAux.Weave
import OAI.Combinatorics.Langlands.StairAux.WordPlan

/-!
# The stripe staircase comparison
-/

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

universe u
open Combinatorics.Langlands.StairAux

public theorem Stripe.stair {K Ω κ ι : Type}
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [Finite Ω] [Nonempty Ω] [Finite κ] [Fintype ι] [Nonempty ι] {n k : ℕ}
    (s : Stripe Ω (κ → ι → Word K n)) {P Q : Reading Ω}
    {f : ι → ι → K} (hf : ApproxBasis f k)
    (pq : P ≤ Q) (qa : Q ≤ s.base) (dir : StairSide) :
    ∃ d : Stair ι P Q s.base s.full (n * Nat.card ι + 4),
      ∀ (i : ι) (r : ι → K), dist r (f i) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹ →
        d.Lands.{u} (s.along dir (Word.redVec n r)).point (d.mask dir i)
          (2 * Nat.card κ * Nat.card ι * Real.log (Nat.card (Word K k))) := by
  obtain ⟨plan⟩ := plan_word κ n hf dir
  obtain ⟨d, hd⟩ := weave.{u} plan s pq qa
  rw [Nat.card_eq_fintype_card (α := ι), ← Nat.cast_mul]
  refine ⟨d, fun i r hr ↦ ?_⟩
  have h := @hd i _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  rw [Nat.card_eq_fintype_card (α := ι), ← mul_assoc, ← mul_assoc] at h
  cases dir <;> exact @h

public theorem stripeStair : StripeStair.{u} := by
  intro K Ω κ ι _ _ _ _ _ _ _ _ n k _ f hf s P Q pq qa dir
  exact s.stair hf pq qa dir

end OAI.NumberTheory.Langlands
