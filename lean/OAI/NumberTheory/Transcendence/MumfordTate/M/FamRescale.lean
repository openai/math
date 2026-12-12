module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineSpec
import OAI.NumberTheory.Transcendence.MumfordTate.M.FamLineConstruction

/-!
# Rescaling the two charts

Keeping the ambient line and its punctures fixed, multiply chart
coordinates by reciprocal units. Thus a normal-crossings family on
the line stays such a family, and ordinary parts before and after
rescaling are isomorphic over the ambient line.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {k : Type} [Field k]

namespace MeasuringChart

variable {S : Scheme.{0}} {s : S ⟶ Sp k} {D : S.IdealSheafData}
variable (c : MeasuringChart s D) (a : kˣ)

/-- Rescaling; `X ↦ a X`. -/
def rescaleHom : k[X] →+* k[X] :=
  eval₂RingHom C (C a.val * X)

lemma rescaleHom_X : rescaleHom a X = C a.val * X := by simp [rescaleHom]

lemma rescaleHom_dvd : X ∣ rescaleHom a X :=
  (rescaleHom_X a).symm ▸ dvd_mul_left ..

lemma rescaleHom_C (x : k) : rescaleHom a (C x) = C x := by simp [rescaleHom]

lemma rescaleHom_comp_inv :
    (rescaleHom a).comp (rescaleHom a⁻¹) = RingHom.id _ := by
  ext
  · simp [rescaleHom_C]
  · rw [RingHom.comp_apply, rescaleHom_X, map_mul, rescaleHom_C, rescaleHom_X,
      ← mul_assoc, ← map_mul]
    simp

instance : IsIso (Sp.map (rescaleHom a)) := by
  have e : (rescaleHom a⁻¹).comp (rescaleHom a) = RingHom.id _ := by
    simpa using rescaleHom_comp_inv a⁻¹
  exact ⟨Sp.map (rescaleHom a⁻¹),
    by rw [← Sp.map_comp, rescaleHom_comp_inv, Sp.map_id],
    by rw [← Sp.map_comp, e, Sp.map_id]⟩

private lemma rescale_sep : (rescaleHom a c.d).Separable := by
  obtain ⟨r, hr⟩ := (a.isUnit.map C).exists_left_inv
  change (c.d.comp (C a.val * X)).Separable
  rw [Separable, derivative_comp, derivative_C_mul, derivative_X, mul_one]
  exact IsCoprime.mul_right ⟨0, r, by simp [hr]⟩ (IsCoprime.map c.sep (rescaleHom a))

private lemma coeff_rescale (n : ℕ) :
    (C (a.val)⁻¹ * rescaleHom a c.d).coeff n =
    (a.val)⁻¹ * (c.d.coeff n * a.val ^ n) := by
  change (C _ * c.d.comp (C a.val * X)).coeff _ = _
  rw [coeff_C_mul, comp_C_mul_X_coeff]
def rescale : MeasuringChart s D where
  inc := Sp.map (rescaleHom a) ≫ c.inc
  d := C (a.val)⁻¹ * rescaleHom a c.d
  over := by
    rw [Category.assoc, c.over, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (rescaleHom_C a))
  openImm := inferInstance
  divisor := by
    rw [Scheme.IdealSheafData.comap_comp, c.divisor, Sp.comap_ideal, Ideal.map_span,
      Set.image_singleton, mul_comm]
    exact congrArg Sp.ideal (Ideal.span_singleton_eq_span_singleton.mpr
      ⟨(a.isUnit.inv.map C).unit, by simp⟩)
  coeff_zero := by rw [coeff_rescale]; simp [c.coeff_zero]
  coeff_one := by rw [coeff_rescale]; simp [c.coeff_one]
  sep := by rw [mul_comm]; exact (rescale_sep c a).mul_unit (a.isUnit.inv.map C)
  leading := isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (by
    intro h
    have he := coeff_rescale c a 1
    rw [h] at he
    simp [c.coeff_one] at he))

lemma inc_rescale :
    (c.rescale a).inc = Sp.map (rescaleHom a) ≫ c.inc := rfl

lemma range_rescale : (c.rescale a).inc.opensRange = c.inc.opensRange :=
  Scheme.Hom.opensRange_comp_of_isIso (Sp.map (rescaleHom a)) _

lemma eval_rescale {A : Type} [CommRing A] (f : k →+* A) (t : A) :
    Sp.map (eval₂RingHom f t) ≫ (c.rescale a).inc =
      Sp.map (eval₂RingHom f (f a.val * t)) ≫ c.inc := by
  rw [inc_rescale, ← Category.assoc, ← Sp.map_comp]
  congr 2
  ext
  · simp [rescaleHom_C]
  · rw [RingHom.comp_apply, rescaleHom_X, map_mul]
    simp

end MeasuringChart

namespace LineGeometry
variable (L : LineGeometry k) (a : kˣ)

abbrev rescale : LineGeometry k where
  __ := L
  aff := L.aff.rescale a
  inv := L.inv.rescale a⁻¹
  transition := by
    intro A _ f t
    rw [MeasuringChart.eval_rescale, MeasuringChart.eval_rescale]
    have h := L.transition f (Units.map f.toMonoidHom a * t)
    rw [mul_inv, ← map_inv] at h
    exact h

lemma range_ord :
    L.ord.opensRange = L.aff.inc.opensRange ⊓ L.D.support.compl := by
  calc
    _ = L.aff.inc ''ᵁ L.ordAff.opensRange := L.ordAff.opensRange_comp _
    _ = _ := by
      rw [← aff_preimage_compl, Scheme.Hom.image_preimage_eq_opensRange_inf]

lemma range_ord_rescale :
    Set.range (L.rescale a).ord = Set.range L.ord := by
  change ((L.rescale a).ord.opensRange : Set L.S) = (L.ord.opensRange : Set L.S)
  rw [range_ord, range_ord]
  change ((↑((L.aff.rescale a).inc.opensRange ⊓ L.D.support.compl)) : Set L.S) = _
  rw [MeasuringChart.range_rescale]

/-- The two ordinary charts, canonically identified over the line. -/
def ordIso :
    Sp (L.rescale a).line.R ≅ Sp L.line.R :=
  IsOpenImmersion.isoOfRangeEq _ _ (L.range_ord_rescale a)

lemma ordIso_hom : (L.ordIso a).hom ≫ L.ord = (L.rescale a).ord :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

end LineGeometry

namespace NcfLine
variable {J ι : Type} [SmallCategory J] [Fintype ι] (B : NcfLine J ι k) (a : kˣ)

abbrev rescale : NcfLine J ι k where
  toLineGeometry := B.toLineGeometry.rescale a
  F := B.F
  m := B.m
  V := B.V
  ncf := B.ncf

def cartAffine :
    SFT.CartNat (Sp.map (MeasuringChart.rescaleHom a)) (B.rescale a).affine B.affine :=
  (B.rescale a).affineCart.factor B.affineCart _ rfl

def cartOrdinary :
    SFT.CartNat (B.ordIso a).hom (B.rescale a).ordinary B.ordinary :=
  (B.rescale a).ordinaryCart.factor B.ordinaryCart _ (B.ordIso_hom a)

end NcfLine
end OAI.NumberTheory.Transcendence.MumfordTate.M
