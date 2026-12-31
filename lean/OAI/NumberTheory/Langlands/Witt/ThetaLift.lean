module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta

/-!
# From approximate sharp to theta in p-adically complete rings
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt

variable (p : ℕ) [Fact p.Prime]
variable {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
variable {O : Type*} [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- Given a multiplicative map `sharp` from a perfect ring `R` of characteristic p
to a p-adically complete ring `O` (with p not a unit) which is additive mod p,
lift it to a ring map `W(R) → O`. -/
public lemma exists_theta_of_sharp [Fact ¬IsUnit (p : O)] (sharp : R →*₀ O)
    (h : ∀ x y, (p : O) ∣ sharp (x+y) - (sharp x + sharp y)) :
    ∃ f : WittVector p R →+* O, ∀ x, f (WittVector.teichmuller p x) = sharp x := by
  let q := Ideal.Quotient.mk (Ideal.span {(p : O)})
  let g : R →+* ModP O p :=
    { toFun := fun x => q (sharp x)
      map_zero' := by rw [map_zero, map_zero]
      map_one' := by rw [map_one, map_one]
      map_mul' := fun x y => by rw [map_mul, map_mul]
      map_add' := fun x y => by
        rw [← map_add]
        exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h x y)) }
  let F : R →+* PreTilt O p := Perfection.lift p R _ g
  refine ⟨(WittVector.fontaineTheta O p).comp (WittVector.map F), fun x => ?_⟩
  rw [RingHom.comp_apply, WittVector.map_teichmuller, WittVector.fontaineTheta_teichmuller]
  refine Perfection.teichmuller_spec fun n =>
    ⟨sharp ((frobeniusEquiv R p).symm^[n] x), rfl, ?_⟩
  rw [← map_pow]
  simp

end OAI.NumberTheory.Langlands.Witt
