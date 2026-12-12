module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {ι K : Type} [Field K] [CharZero K]

/-- The discrepancy, in affine exponential coordinates. -/
def disc (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D i := D (z i) - D (y i) / y i
  map_add' D E := by
    funext i
    rw [Pi.add_apply, Derivation.add_apply, Derivation.add_apply, add_div, add_sub_add_comm]
  map_smul' c D := by
    funext i
    rw [Pi.smul_apply, RingHom.id_apply, smul_sub,
      Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

lemma disc_apply (y z : ι → K) (D : Derivation ℚ K K) (i : ι) :
    disc y z D i = D (z i) - D (y i) / y i := rfl

/-!
The first pair of coordinates will correspond to `(1, 2πi)`.
Among `Option ι`, `none` is the index of that pair.
-/

/-- Configuration that will be shown impossible in the arithmetic step. -/
structure Counterexample [Fintype ι] (y z : Option ι → K) (j : K →+* ℂ) : Prop where
  tau : j (z none) = 2 * Real.pi * Complex.I
  exp : ∀ i, Complex.exp (j (z i)) = j (y i)
  li : LinearIndependent ℚ z
  mov : ∃ i, Transcendental ℚ (j (y i))
  generated : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤
  trdeg : Algebra.trdeg ℚ K = (Fintype.card ι : Cardinal)
  finite_der : Module.Finite K (Derivation ℚ K K)
  finrank_der : Module.finrank K (Derivation ℚ K K) = Fintype.card ι
  disc_injective : Function.Injective (disc y z)
  /-- In any overfield, if the discrepancy on a derivation `D` lands in
  a `D`-constant plane and `D` moves some `y i`, then the sum of the plane
  and the absolute discrepancy image is the whole space. -/
  ax {F : Type} [Field F] [CharZero F] (f : K →+* F)
      (D : Derivation ℚ F F) {J : Type} (v : J → Option ι → F)
      (hc : ∀ k i, D (v k i) = 0)
      (hd : disc (f ∘ y) (f ∘ z) D ∈ Submodule.span F (Set.range v))
      (hm : ∃ i, D (f (y i)) ≠ 0) :
    LinearMap.range (disc (f ∘ y) (f ∘ z)) ⊔ Submodule.span F (Set.range v) = ⊤

/-- Exclusion of tuples satisfying the conditions above. -/
def NoCounterexample : Prop :=
  ∀ (ι : Type) [Fintype ι] (K : IntermediateField ℚ ℂ)
    (y z : Option ι → K), Counterexample y z K.val.toRingHom → False

variable [Fintype ι] {y z : Option ι → K} {j : K →+* ℂ}

lemma Counterexample.y_ne (h : Counterexample y z j) (i) : y i ≠ 0 := by
  apply (map_ne_zero j).mp
  rw [← h.exp]
  exact Complex.exp_ne_zero _

lemma Counterexample.y_none (h : Counterexample y z j) : y none = 1 :=
  j.injective (by rw [map_one, ← h.exp, h.tau, Complex.exp_two_pi_mul_I])

lemma Counterexample.z_ne (h : Counterexample y z j) (i) : z i ≠ 0 :=
  h.li.ne_zero i

end OAI.NumberTheory.Transcendence.Schanuel
