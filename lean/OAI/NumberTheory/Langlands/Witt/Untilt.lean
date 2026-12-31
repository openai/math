module

public import OAI.NumberTheory.Langlands.Witt.Primitive
import OAI.NumberTheory.Langlands.Witt.PrimitiveQuotient

/-!
# Untilting by a primitive Witt vector

For a perfect complete normed field K of characteristic p,
a primitive Witt vector ξ gives a quotient of the integral Witt ring by ξ.
It's a valuation ring, with a norm recovering the K-norm via Teichmüller.
We call its fraction field `Untilt hξ`. This includes re-tilting at the ideal (p).
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p] [CompleteSpace K]
variable {ξ : WittVector p (unitBall K)} (hξ : Primitive ξ)

public opaque untiltModel (hξ : Primitive ξ) : UntiltModel ξ :=
  Classical.choice hξ.exists_model

@[expose] public section

/-- Untilting at the primitive Witt vector ξ. -/
def Untilt (hξ : Primitive ξ) := (untiltModel hξ).Carrier

namespace Untilt

instance : NormedField (Untilt hξ) := (untiltModel hξ).field
instance : IsUltrametricDist (Untilt hξ) := (untiltModel hξ).ultra
instance : CompleteSpace (Untilt hξ) := (untiltModel hξ).complete

/-- Evaluation at the primitive ideal. -/
def eval : WittVector p (unitBall K) →+* unitBall (Untilt hξ) :=
  (untiltModel hξ).eval

lemma eval_surjective : Function.Surjective (eval hξ) := (untiltModel hξ).surj

lemma eval_eq_zero (x) : eval hξ x = 0 ↔ ξ ∣ x := (untiltModel hξ).ker x

@[simp] lemma eval_self : eval hξ ξ = 0 := (eval_eq_zero hξ ξ).mpr dvd_rfl

@[simp] lemma norm_eval_teichmuller (x) :
    ‖eval hξ (WittVector.teichmuller p x)‖ = ‖x‖ :=
  (untiltModel hξ).teich x

lemma norm_p : ‖(p : Untilt hξ)‖ = ‖ξ.coeff 0‖ := (untiltModel hξ).norm_p

lemma norm_p_lt_one : ‖(p : Untilt hξ)‖ < 1 := by rw [norm_p]; exact hξ.1

lemma p_eq_zero : (p : Untilt hξ) = 0 ↔ ξ.coeff 0 = 0 := by
  rw [← norm_eq_zero, norm_p, norm_eq_zero]


instance {L : Type} [NontriviallyNormedField L] [IsUltrametricDist L]
    [CharP L p] [PerfectRing L p] [CompleteSpace L]
    {η : WittVector p (unitBall L)} (hη : Primitive η) :
    NontriviallyNormedField (Untilt hη) where
  non_trivial := by
    obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm L
    let y : unitBall L := ⟨x⁻¹, by
      rw [mem_unitBall, norm_inv]; exact (inv_lt_one_of_one_lt₀ hx).le⟩
    refine ⟨(eval hη (WittVector.teichmuller p y)).val⁻¹, ?_⟩
    rw [norm_inv]
    change 1 < ‖eval hη (WittVector.teichmuller p y)‖⁻¹
    rw [norm_eval_teichmuller]
    change 1 < ‖x⁻¹‖⁻¹
    rwa [norm_inv, inv_inv]

end Untilt
end

namespace Untilt

/-- Identification with the quotient ring by ξ. -/
public def quotientEquiv :
    WittVector p (unitBall K) ⧸ Ideal.span {ξ} ≃+* unitBall (Untilt hξ) :=
  let f := Ideal.Quotient.lift (Ideal.span {ξ}) (eval hξ)
    (fun _ h => (eval_eq_zero hξ _).mpr (Ideal.mem_span_singleton.mp h))
  RingEquiv.ofBijective f (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact (eval_eq_zero hξ x).mp
    · intro y
      obtain ⟨x,rfl⟩ := eval_surjective hξ y
      exact ⟨Ideal.Quotient.mk _ x, rfl⟩)

@[simp] public lemma quotientEquiv_mk (x) :
    quotientEquiv hξ (Ideal.Quotient.mk _ x) = eval hξ x := by rfl

end Untilt
end OAI.NumberTheory.Langlands.Witt
