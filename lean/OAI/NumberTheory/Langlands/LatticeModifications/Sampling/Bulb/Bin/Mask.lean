module

import Mathlib.RingTheory.QuasiFinite.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Bin.Box

/-!
# Cutting out selected generic points by a monic factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

namespace Bin
open Polynomial

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k} {p : Polynomial A}

private lemma forced (mon : p.Monic) {q : Polynomial A} (dvd : q ∣ p)
    (prime : Prime q) (x : PrimeSpectrum (box p)) (gen : x.asIdeal.under A = ⊥)
    (van : form p q ∈ x.asIdeal) :
    RingHom.ker (trim dvd).hom = x.asIdeal := by
  have : IsDomain (box q) := AdjoinRoot.isDomain_of_prime prime
  have : Module.Finite A (box p) := .of_basis (basis mon)
  have := RingHom.ker_isPrime (trim dvd).hom
  have le : RingHom.ker (trim dvd).hom ≤ x.asIdeal := by
    intro b hb
    obtain ⟨r, rfl⟩ := onto p b
    rw [RingHom.mem_ker, trim_form, form_zero] at hb
    obtain ⟨s, rfl⟩ := hb
    rw [map_mul]
    exact x.asIdeal.mul_mem_right _ van
  refine Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ le ?_
  exact le_antisymm (Ideal.comap_mono le) (gen.trans_le bot_le)

private def Fits (s : Set (PrimeSpectrum (box p))) (q : Polynomial A) : Prop :=
  ∀ x : PrimeSpectrum (box p), x.asIdeal.under A = ⊥ → form p q ∈ x.asIdeal → x ∈ s

variable {s : Set (PrimeSpectrum (box p))}

private lemma fits_unit {q : Polynomial A} (h : IsUnit q) : Fits s q :=
  fun x _ van => False.elim (x.isPrime.ne_top
    (x.asIdeal.eq_top_of_isUnit_mem van (h.map _)))

private lemma Fits.mul {a b : Polynomial A} (ha : Fits s a) (hb : Fits s b) :
    Fits s (a * b) := by
  intro x gen van
  rw [map_mul] at van
  exact (x.isPrime.mem_or_mem van).elim (ha x gen) (hb x gen)

variable [IsDomain A] [UniqueFactorizationMonoid A]

private lemma partition (mon : p.Monic) (s : Set (PrimeSpectrum (box p)))
    (r : Polynomial A) (dvd : r ∣ p) :
    ∃ a b, Fits s a ∧ Fits sᶜ b ∧ a * b = r := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (mon.ne_zero (zero_dvd_iff.mp dvd))
  | h₂ r unit => exact ⟨r, 1, fits_unit unit, fits_unit isUnit_one, mul_one _⟩
  | h₃ r q _ prime ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := ih ((dvd_mul_left ..).trans dvd)
    have dq : q ∣ p := (dvd_mul_right ..).trans dvd
    by_cases h : Fits s q
    · exact ⟨q * a, b, h.mul ha, hb, mul_assoc ..⟩
    · refine ⟨a, q * b, ha, Fits.mul ?_ hb, mul_left_comm ..⟩
      intro x gen van hx
      refine h (fun y gy vy => ?_)
      rwa [PrimeSpectrum.ext ((forced mon dq prime y gy vy).symm.trans
        (forced mon dq prime x gen van))]

lemma mask (mon : p.Monic) (s : Set (PrimeSpectrum (box p))) :
    ∃ f g : Polynomial A, f.Monic ∧ g.Monic ∧ f * g = p ∧
      ∀ x : PrimeSpectrum (box p), x.asIdeal.under A = ⊥ →
        (form p f ∈ x.asIdeal ↔ x ∈ s) ∧
        (form p g ∈ x.asIdeal ↔ x ∉ s) := by
  obtain ⟨a, b, ha, hb, eq⟩ := partition mon s p dvd_rfl
  have c : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, eq]
    exact mon
  have d : C a.leadingCoeff * C b.leadingCoeff = 1 := by rw [← map_mul, c, map_one]
  let f := a * C b.leadingCoeff
  let g := C a.leadingCoeff * b
  have prod : f * g = p := by
    unfold f g
    rw [mul_assoc, ← mul_assoc (C _), mul_comm (C _) (C _), d, one_mul, eq]
  refine ⟨f, g, ?_, ?_, prod, ?_⟩
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, c]
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, c]
  intro x gen
  have left : Fits s f := ha.mul (fits_unit (.of_mul_eq_one_right _ d))
  have right : Fits sᶜ g := (fits_unit (.of_mul_eq_one_right _ ((mul_comm ..).trans d))).mul hb
  have van : form p f * form p g ∈ x.asIdeal := by
    rw [← map_mul, prod, form_self]
    exact x.asIdeal.zero_mem
  have cases := x.isPrime.mem_or_mem van
  exact ⟨⟨left x gen, fun h => cases.resolve_right (fun w => right x gen w h)⟩,
    ⟨right x gen, fun h => cases.resolve_left (fun w => h (left x gen w))⟩⟩

end Bin
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
