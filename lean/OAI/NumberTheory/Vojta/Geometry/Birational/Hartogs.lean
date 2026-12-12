module

public import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.SpreadingOut
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Hartogs and descent along a proper birational morphism

* `Birat.mem_isoLocus_of_valuationRing`: a proper birational map with
  reduced source and integral target is an isomorphism near points with
  valuation ring stalk, in particular all DVR stalks.
* `Eff.of_dvr`: on an open containing all DVR stalks is enough (normal locally
  Noetherian integral base).
* `Eff.descend_birat`, `QEff.descend_birat`: effective upstairs + lines match on
  the isomorphism locus ⇒ effective downstairs.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {f : Y ⟶ X}

lemma Birat.mem_isoLocus_of_valuationRing
    [IsIntegral X] [AlgebraicGeometry.IsReduced Y] [hp : IsProper f]
    (hf : Birat f) (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ isoLocus f := by
  have hv : ValuativeCriterion f := by
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  obtain ⟨g, hg, -⟩ := existsUnique_lift_of_range_subset_isoLocus (f := f)
    (X.fromSpecStalk (genericPoint X)) (by
      rw [Scheme.range_fromSpecStalk]
      intro y hy
      exact Specializes.mem_open hy (isoLocus f).isOpen hf.genericPoint_mem_isoLocus)
  have sq : CommSq g (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) f
      (X.fromSpecStalk x) := ⟨hg.trans (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _).symm⟩
  obtain ⟨⟨i, -, hi⟩⟩ := (hv.existence ⟨X.presheaf.stalk x, X.functionField, g, _, sq⟩).exists_lift
  obtain ⟨U, hx, j, -, hj⟩ := spread_out_of_isGermInjective' (𝟙 X) f (x := x)
    i (hi.trans (Category.comp_id _).symm)
  rw [Category.comp_id] at hj
  have := Opens.isDominant_ι (U.isOpen.dense ⟨x, hx⟩)
  have := (hf.cancel_right (f := j) (by rw [hj]; exact .of_isOpenImmersion _)).isDominant
  exact range_subset_isoLocus_of_dominant_section hj ⟨⟨x, hx⟩, rfl⟩

section

variable [IsIntegral X] [IsLocallyNoetherian X] (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))
    {L : X.Line} {M : Y.Line}

include hn

/-- Hartogs for sections of line bundles. -/
lemma extends_of_dvr [IsOpenImmersion f]
    (hf : ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) → x ∈ Set.range f)
    {t : Y.Raw} (ht : (f.lineMap L).Reg t) : ∃ s, L.Reg s ∧ f.rawMap s = t := by
  obtain ⟨s, hs, rfl⟩ := OAI.NumberTheory.Transcendence.LineBundle.exists_of_reg_pull f ht
  replace hs := OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn.mpr hs
  obtain ⟨v, hv, e⟩ := L.vb.exists_of_dvr
    (fun x ↦ (inferInstance : IsNoetherianRing (X.presheaf.stalk x))) hn (s (genericPoint X))
    (fun x hx ↦ ⟨_, (OAI.NumberTheory.Transcendence.genericGen x).actMod_regAt (hs (hf x hx))⟩)
  refine ⟨v, fun x ↦ (OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn.mp hv) (Set.mem_univ x), ?_⟩
  funext y
  have h := (L.vb (f y)).generic_injective
    (((OAI.NumberTheory.Transcendence.genericGen _).actMod_regAt (hv (Set.mem_univ (f y)))).trans
      (e.trans ((OAI.NumberTheory.Transcendence.genericGen _).actMod_regAt (hs (Set.mem_range_self y))).symm))
  exact congrArg (f.stalkMap y) h

lemma Eff.of_dvr [IsOpenImmersion f]
    (hf : ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) → x ∈ Set.range f)
    (h : Eff (f.lineMap L)) : Eff L := by
  obtain ⟨t, ht, y, hy⟩ := h
  obtain ⟨s, hs, rfl⟩ := extends_of_dvr hn hf ht
  exact ⟨s, hs, f y, (f.isUnit_rawMap _ _).mp hy⟩

variable [AlgebraicGeometry.IsReduced Y] [IsProper f]

lemma Eff.descend_birat (hf : Birat f)
    (e : ((f ⁻¹ᵁ isoLocus f).ι.lineMap M).Isomorphic
      ((f ⁻¹ᵁ isoLocus f).ι.lineMap (f.lineMap L)))
    (h : Eff M) : Eff L := by
  apply Eff.of_dvr hn (f := f ∣_ isoLocus f ≫ (isoLocus f).ι)
  · intro x hx
    obtain ⟨y, hy⟩ := (f ∣_ isoLocus f).surjective ⟨x, hf.mem_isoLocus_of_valuationRing x⟩
    exact ⟨y, congrArg (isoLocus f).ι hy⟩
  · have := Opens.isDominant_ι hf.dense_preimage_isoLocus
    rw [morphismRestrict_ι, Scheme.Hom.comp_lineMap]
    exact (h.pull _).of_isomorphic e

lemma QEff.descend_birat (hf : Birat f)
    (e : ((f ⁻¹ᵁ isoLocus f).ι.lineMap M).Isomorphic
      ((f ⁻¹ᵁ isoLocus f).ι.lineMap (f.lineMap L)))
    (h : QEff M) : QEff L := by
  obtain ⟨n, hn', h⟩ := h
  exact ⟨n, hn', h.descend_birat hn hf (by simpa only [map_pow] using e.pow n)⟩

end

@[expose] def EffExceptional (f : Y ⟶ X) (M : Y.Line) : Prop :=
  ∃ s : Y.Raw, M.Reg s ∧ ∀ y, f y ∈ isoLocus f → IsUnit (s y)

namespace EffExceptional

variable {M N : Y.Line} {L H : X.Line}

lemma pow (h : EffExceptional f M) (n : ℕ) : EffExceptional f (M ^ n) := by
  obtain ⟨s, hs, hu⟩ := h
  exact ⟨_, hs.pow n, fun y hy ↦ (hu y hy).pow n⟩

lemma pow_div (h : EffExceptional f (M / f.lineMap L)) (n : ℕ) (H : X.Line) :
    EffExceptional f ((M ^ n / f.lineMap H) / f.lineMap (L ^ n / H)) := by
  rw [map_div, map_pow, div_div_div_cancel_right, ← div_pow]
  exact h.pow n

lemma isomorphic (h : EffExceptional f (M / N)) :
    ((f ⁻¹ᵁ isoLocus f).ι.lineMap M).Isomorphic ((f ⁻¹ᵁ isoLocus f).ι.lineMap N) := by
  obtain ⟨s, hs, hu⟩ := h
  have u : IsUnit ((f ⁻¹ᵁ isoLocus f).ι.rawMap s) :=
    Pi.isUnit_iff.mpr fun x ↦ (Scheme.Hom.isUnit_rawMap ..).mpr (hu _ x.2)
  apply OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.symm
  refine ⟨u.unit, ?_⟩
  rw [← (hs.pull _).eq_principal, map_div, div_mul_cancel]

lemma eff [AlgebraicGeometry.IsReduced Y] [Nonempty Y] [IsSeparated f]
    (h : EffExceptional f M) (hf : Birat f) : Eff M := by
  obtain ⟨s, hs, hu⟩ := h
  obtain ⟨y, hy⟩ := hf.dense_preimage_isoLocus.nonempty
  exact ⟨s, hs, y, hu y hy⟩

variable [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsProper f]
  (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))

include hn

lemma eff_iff (h : EffExceptional f (M / f.lineMap L)) (hf : Birat f) :
    Eff M ↔ Eff L := by
  have := hf.isDominant
  refine ⟨Eff.descend_birat hn hf h.isomorphic, fun hl ↦ ?_⟩
  simpa using (h.eff hf).mul (hl.pull f)

lemma qEff_iff (h : EffExceptional f (M / f.lineMap L)) (hf : Birat f) :
    QEff M ↔ QEff L := by
  have := hf.isDominant
  refine ⟨QEff.descend_birat hn hf h.isomorphic, fun hl ↦ ?_⟩
  simpa using (h.eff hf).qEff.mul (hl.pull f)

lemma big_iff [CompactSpace X]
    (h : EffExceptional f (M / f.lineMap L)) (hf : Birat f) (hh : Big H) :
    Big M ↔ Big L := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  rw [big_iff_exists_eff_div (hh.pull_birat hf), big_iff_exists_eff_div hh]
  exact exists_congr fun n ↦ and_congr_right' ((h.pow_div n H).eff_iff hn hf)

end EffExceptional

lemma normal_of_smooth {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] (x : X) :
    IsIntegrallyClosed (X.Os x) := by
  have := π.isRegularLocalRing x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os x)
  have := π.isDomain_os x
  infer_instance

end OAI.NumberTheory.Vojta.Geometry
