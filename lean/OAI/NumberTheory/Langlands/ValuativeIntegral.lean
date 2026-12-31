module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# A valuative criterion for integral elements

No domain or finiteness hypotheses.
-/

@[expose] public section

open Polynomial

universe u v

variable {R : Type u} [CommRing R]

private lemma OAI.NumberTheory.Langlands.valuativeField {K : Type v} [Field K] (f : R →+* K) (x : K)
    (h : ∀ V : ValuationSubring K, (∀ r, f r ∈ V) → x ∈ V) :
    f.IsIntegralElem x := by
  let := f.toAlgebra
  by_contra hx
  let A := integralClosure R K
  have hx' : x ∉ A.toSubring := hx
  obtain ⟨V, hV, hnot⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hnot (h V fun r => hV (show f r ∈ A.toSubring from A.algebraMap_mem r))

/-- Integral elements characterized by valuative tests, even for non-domains.
If `x` isn't integral, a prime avoiding all evaluations of monic polynomials
exists, so this is already witnessed in a field. -/
lemma OAI.NumberTheory.Langlands.RingHom.isIntegralElem_iff_valuative {S : Type v} [CommRing S]
    (f : R →+* S) (x : S) :
    f.IsIntegralElem x ↔
      ∀ (K : Type v) [Field K] (g : S →+* K) (V : ValuationSubring K),
        (∀ r, g (f r) ∈ V) → g x ∈ V := by
  refine ⟨fun hx K _ g V h => ?_, fun h => ?_⟩
  · apply Subring.isIntegrallyClosedIn_iff.mp (by infer_instance)
    exact RingHom.IsIntegralElem.of_comp
      (f := (g.comp f).codRestrict V h) (hx.map g)
  · let M : Submonoid R[X] := {
      carrier := {p | p.Monic}
      one_mem' := monic_one
      mul_mem' := fun ha hb => Monic.mul ha hb }
    by_contra hn
    have hd : Disjoint ((⊥ : Ideal S) : Set S)
        (M.map (eval₂RingHom f x) : Set S) := Set.disjoint_left.mpr (by
      rintro _ h0 ⟨p, hp, rfl⟩
      exact hn ⟨p, hp, h0⟩)
    obtain ⟨P, hP, _, hdisj⟩ := Ideal.exists_le_prime_disjoint _ _ hd
    let g := algebraMap S P.ResidueField
    obtain ⟨p, hp, he⟩ := valuativeField (g.comp f) (g x) (h _ g)
    have hz : eval₂ f x p ∈ P :=
      Ideal.algebraMap_residueField_eq_zero.mp ((hom_eval₂ p f g x).trans he)
    exact Set.disjoint_left.mp hdisj hz ⟨p, hp, rfl⟩
