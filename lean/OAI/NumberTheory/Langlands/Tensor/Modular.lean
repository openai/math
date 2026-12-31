module

public import OAI.NumberTheory.Langlands.Tensor.Power
public import OAI.NumberTheory.Langlands.Tensor.Rules
public import OAI.NumberTheory.Langlands.Tensor.Modular.Defs
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Modular comparison (two-sided dyadic errors)

For P1 §28 spectral comparison. We take the *unblocked* formulation of [SP]
Definition "Modular comparison over a number field". We use this also on
nonintegral representatives.

All costs in the definition are in bits (real coefficients allowed).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β : Type}

/-- One local coefficient at each site, depending only on the input and
output indices at that site. -/
structure Gates (A : Format X α) (B : Format X β) (K : Type) where
  val : X → β → α → K
  respects : ∀ ⦃x b b' a a'⦄, B.eqAt x b b' → A.eqAt x a a' →
    val x b a = val x b' a'

namespace Gates

variable {A : Format X α} {B : Format X β}

instance : CoeFun (Gates A B K) (fun _ => X → β → α → K) := ⟨val⟩

def coeff [CommMonoid K] (g : Gates A B K) (b : β) (a : α) : K := ∏ᶠ x, g x b a

/-- Acts between full arrays as tensor-product local maps. The input format
may also be sparse; then only designated entries of the input are used. With
a sparse output format, results are just the selected coordinates; to give
an ordinary restriction use a full output format. -/
def apply [CommSemiring K] (g : Gates A B K) (t : α → K) (b : β) : K :=
  ∑ᶠ a, g.coeff b a * t a

end Gates

namespace Modular

variable [Field K]

/-- Approximate simulation.

* Demand `(A,t)` on the left; supply `(B,u)` on the right.
* Error cost `d` (typically negative).
* Gate entries of cost at most `b` bits.
* Term count at most `2^r`.
-/
def Approx (A : Format X α) (t : α → K) (B : Format X β) (u : β → K)
    (d b r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : ι → Gates B A K),
    (Nat.card ι : ℝ) ≤ (2 : ℝ) ^ r ∧
    (∀ i x a j, Bits (g i x a j) b) ∧
    (∀ a, Error (t a - ∑ᶠ i, (g i).apply u a) d)

/-- The approximation on high powers, on specified arrays. -/
def Relation (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n : ℕ in Filter.atTop, Approx
      (A.pow n) (tpow t n) (B.pow n) (tpow u n) (-c*n) (b*n) (ε*n)

end Modular

/-- Modular preorder. Require the relation on all representatives,
to avoid quotient-lifting. It suffices to use a single full demand
representative, and any supply representative. -/
def Modular [Field K] : Comparisons K :=
  fun {_} _ _ x y => ∀ ⦃α β⦄ [Finite α] [Finite β] ⦃A : Format _ α⦄ ⦃B : Format _ β⦄
    ⦃t u⦄, x = Test.mk A t → y = Test.mk B u → Modular.Relation A t B u

namespace Modular

theorem relation [Finite X] [Nonempty X] [Finite α] [Finite β] [Field K]
    {A : Format X α} {t} {B : Format X β} {u}
    (h : Modular (Test.mk A t) (Test.mk B u : Test X K)) :
    Relation A t B u :=
  h rfl rfl

end Modular
end OAI.NumberTheory.Langlands.Tensor
