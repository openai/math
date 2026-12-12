module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Line
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Ideal.Vanishing

/-!
# Measuring geometry of an open in the line

From an open of the affine line over a field (characteristic zero)
avoiding the origin, we build `LineGeometry` by compactifying to
the projective line and taking the reduced complement. Both chart
polynomials are normalized to have linear term one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open AlgebraicGeometry CategoryTheory Polynomial

variable {k : Type} [Field k]

namespace MeasuringChart

open Scheme.IdealSheafData

private lemma exists_chart [CharZero k]
    {S : Scheme.{0}} (s : S ⟶ Sp k) (j : Sp k[X] ⟶ S) [IsOpenImmersion j]
    (hj : j ≫ s = Sp.map C) (U : S.Opens)
    (hn : ∃ x, j x ∈ U) (hz : ∀ x : Sp k, j (Sp.map (evalRingHom 0) x) ∉ U) :
    ∃ c : MeasuringChart s (vanishingIdeal U.compl), c.inc = j := by
  obtain ⟨x, hx⟩ := hn
  let I : Ideal k[X] := PrimeSpectrum.vanishingIdeal (show Set (Sp k[X]) from U.compl.preimage j.continuous)
  let f := Submodule.IsPrincipal.generator I
  have hf : Ideal.span {f} = I := Ideal.span_singleton_generator _
  have hdiv : (vanishingIdeal U.compl).comap j = Sp.ideal (Ideal.span {f}) := by
    rw [hf, comap_vanishingIdeal_of_open, Sp.vanishingIdeal_eq_ideal]
  have mem (y : Sp k[X]) : j y ∉ U ↔ f ∈ y.asIdeal := by
    have := Sp.mem_support_ideal (Ideal.span {f}) y
    rw [Ideal.span_singleton_le_iff_mem, ← hdiv, support_comap] at this
    exact this
  have hne : f ≠ 0 := fun h => (mem x).mpr (h.symm ▸ Ideal.zero_mem _) hx
  have sep : f.Separable := by
    refine PerfectField.separable_iff_squarefree.mpr (IsRadical.squarefree hne ?_)
    rw [isRadical_iff_span_singleton, hf]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  let o : Sp k := ⟨⊥, Ideal.isPrime_bot⟩
  have he : f.eval 0 = 0 := (mem _).mp (hz o)
  have hd : f.coeff 1 ≠ 0 := by
    have h : IsCoprime ((derivative f).eval 0) (f.eval 0) :=
      (IsCoprime.map sep (evalRingHom 0)).symm
    rw [he, ← coeff_zero_eq_eval_zero, coeff_derivative] at h
    simpa using (h.isUnit_of_dvd (dvd_zero _)).ne_zero
  have hu : IsUnit (C (f.coeff 1)⁻¹) := (isUnit_iff_ne_zero.mpr hd).inv.map C
  refine ⟨{
    inc := j
    d := f * C (f.coeff 1)⁻¹
    over := hj
    openImm := inferInstance
    divisor := ?_
    coeff_zero := by rw [coeff_mul_C, coeff_zero_eq_eval_zero, he, zero_mul]
    coeff_one := by rw [coeff_mul_C, mul_inv_cancel₀ hd]
    sep := sep.mul_unit hu
    leading := isUnit_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr (mul_ne_zero hne hu.ne_zero))
  }, rfl⟩
  have e : Associated f (f * C (f.coeff 1)⁻¹) := ⟨hu.unit, by rw [hu.unit_spec]⟩
  exact hdiv.trans (congrArg Sp.ideal (Ideal.span_singleton_eq_span_singleton.mpr e))

private lemma sncAt {R : Type} [CommRing R] {S : Scheme.{0}} {s : S ⟶ Sp R}
    {D : S.IdealSheafData} (c : MeasuringChart s D)
    (x : Sp R[X]) : s.SNCAt (c.inc x) (fun _ : Unit => D) := by
  refine Scheme.Hom.SNCAt.of_open ?_
  rw [c.over, c.divisor]
  exact Scheme.Hom.snc_iff.mp (Sp.snc_polynomial c.d c.sep) x

end MeasuringChart

namespace LineGeometry

open Scheme.IdealSheafData

lemma aff_preimage_compl (L : LineGeometry k) :
    L.aff.inc ⁻¹ᵁ L.D.support.compl = L.ordAff.opensRange := by
  ext x
  have hs : x ∈ L.aff.inc ⁻¹ᵁ L.D.support.compl ↔
      x ∉ (L.D.comap L.aff.inc).support := by rw [support_comap]; rfl
  refine hs.trans ?_
  rw [L.aff.divisor]
  simp only [SetLike.mem_coe, Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem]
  change _ ↔ x ∈ Set.range (PrimeSpectrum.comap (algebraMap k[X] L.line.R))
  rw [PrimeSpectrum.localization_away_comap_range _ L.line.d]
  rfl

open ProjectiveLine

private lemma transition_poly {A : Type} [CommRing A] (f : k →+* A) (t : Aˣ) :
    Sp.map (eval₂RingHom f t) ≫ ofPoly k 0 =
      Sp.map (eval₂RingHom f ↑(t⁻¹)) ≫ ofPoly k 1 := by
  rw [map_comp_ofPoly, map_comp_ofPoly, mk_eq_iff zero_ne_one]
  constructor
  · congr 1
    ext
    simp
  · rw [← map_mul]
    simp

private lemma origin_inv (x : Sp k) :
    ofPoly k 1 (Sp.map (evalRingHom 0) x) ∉ chart (Sp k) 0 := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage]
  rw [map_comp_ofPoly, preimage_mk one_ne_zero]
  simp

private lemma meets_inv (U : (Sp k[X]).Opens) (hn : (U : Set (Sp k[X])).Nonempty) :
    ∃ x, ofPoly k 1 x ∈ ofPoly k 0 ''ᵁ U := by
  let V := ofPoly k 0 ⁻¹ᵁ (ofPoly k 1).opensRange
  have hv : (V : Set (Sp k[X])).Nonempty := by
    let t : kˣ := 1
    let f := RingHom.id k
    let o : Sp k := ⟨⊥, Ideal.isPrime_bot⟩
    refine ⟨Sp.map (eval₂RingHom f t) o, Sp.map (eval₂RingHom f ↑(t⁻¹)) o, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, transition_poly f t]
  obtain ⟨y, hy, x, hx⟩ := nonempty_preirreducible_inter U.2 V.2 hn hv
  exact ⟨x, y, hy, hx.symm⟩

private lemma snc_of_charts {D : (ProjectiveLine (Sp k)).IdealSheafData}
    (a b : MeasuringChart (π (Sp k)) D) (ha : a.inc = ofPoly k 0) (hb : b.inc = ofPoly k 1) :
    (π (Sp k)).SNC (fun _ : Unit => D) := by
  refine Scheme.Hom.snc_iff.mpr fun x => ?_
  have h : x ∈ a.inc.opensRange ⊔ b.inc.opensRange := by
    simp [ha, hb, chart_zero_sup_one]
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact a.sncAt x
  · exact b.sncAt x

lemma exists_for_of_rdim [CharZero k] (hd : ∀ x, (π (Sp k)).rdim x = 1)
    (U : (Sp k[X]).Opens) (hne : U ≠ ⊥)
    (hz : ∀ x : Sp k, Sp.map (evalRingHom 0) x ∉ U) :
    ∃ L : LineGeometry k,
      L.D.support.compl = L.ord.opensRange ∧ U = L.ordAff.opensRange := by
  have hn : (U : Set (Sp k[X])).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (SetLike.coe_ne_coe.mpr hne)
  let V := ofPoly k 0 ''ᵁ U
  have hV : ofPoly k 0 ⁻¹ᵁ V = U := Scheme.Hom.preimage_image_eq ..
  obtain ⟨x₀, hx₀⟩ := hn
  obtain ⟨a, ha⟩ := MeasuringChart.exists_chart _ _ (ofPoly_π k 0) V
    ⟨x₀, x₀, hx₀, rfl⟩ (by intro x; rw [← Scheme.Hom.mem_preimage, hV]; exact hz x)
  obtain ⟨b, hb⟩ := MeasuringChart.exists_chart _ _ (ofPoly_π k 1) V
    (meets_inv U ⟨x₀, hx₀⟩) (by
      rintro x ⟨y, _, hy⟩
      apply origin_inv x
      rw [← hy]
      exact (lands_ofPoly ..).mem y)
  let L : LineGeometry k := {
    S := ProjectiveLine (Sp k)
    s := π (Sp k)
    D := vanishingIdeal V.compl
    aff := a
    inv := b
    projective := inferInstance
    base := ⟨snc_of_charts a b ha hb, hd⟩
    transition := fun f t => by rw [ha, hb, transition_poly f t]
  }
  have hs : L.D.support.compl = L.aff.inc ''ᵁ U := by
    change V.compl.compl = a.inc ''ᵁ U
    simp [ha, V]
    ext; exact not_not
  have hu : U = L.ordAff.opensRange := by
    rw [← L.aff_preimage_compl, hs, Scheme.Hom.preimage_image_eq]
  refine ⟨L, hs.trans ?_, hu⟩
  exact (congrArg (L.aff.inc ''ᵁ ·) hu).trans (L.ordAff.opensRange_comp _).symm

end LineGeometry
end OAI.NumberTheory.Transcendence.MumfordTate.M
