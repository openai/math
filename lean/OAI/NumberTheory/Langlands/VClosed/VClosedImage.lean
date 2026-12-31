module

public import OAI.NumberTheory.Langlands.VClosed.VClosed
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Domain images stay v-closed -/

namespace OAI.NumberTheory.Langlands.VClosed

open Function

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]

public lemma image (h : VClosed R) (f : R →+* S) (hf : Surjective f) : VClosed S := by
  have := h.domain
  have := h.valuation
  have := h.algClosed
  have : PreValuationRing S := Surjective.preValuationRing f.toMulHom hf
  refine { valuation := {}, algClosed := ?_ }
  let P := RingHom.ker f
  have : P.IsPrime := RingHom.ker_isPrime f
  have hP : VClosed (Localization.AtPrime P) := by
    have : ValuationRing (Localization.AtPrime P) := by
      rw [ValuationRing.iff_isInteger_or_isInteger _ (FractionRing R)]
      intro x
      apply Or.imp _ _ (ValuationRing.isInteger_or_isInteger R x) <;>
        rintro ⟨a,e⟩ <;>
        exact ⟨_,(IsScalarTower.algebraMap_apply R (Localization.AtPrime P)
          (FractionRing R) a).symm.trans e⟩
    exact of_frac (FractionRing R)
  let g := (algebraMap S (FractionRing S)).comp f
  have u (x : P.primeCompl) : IsUnit (g x) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective S
      (FractionRing S))).mpr x.property)
  apply hP.field_quotient (IsLocalization.lift u)
  intro z
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective S z
  obtain ⟨a,rfl⟩ := hf a
  obtain ⟨b,rfl⟩ := hf b
  let d : P.primeCompl := ⟨b,nonZeroDivisors.ne_zero hb⟩
  refine ⟨IsLocalization.mk' _ a d, ?_⟩
  rw [IsLocalization.lift_mk'_spec]
  exact (mul_div_cancel₀ (g a) (u d).ne_zero).symm

end OAI.NumberTheory.Langlands.VClosed
