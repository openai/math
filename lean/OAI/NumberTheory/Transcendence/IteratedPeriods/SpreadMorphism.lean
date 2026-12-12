module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.RationalPrincipalOpen

/-!
# Morphisms from marked spreads

A ring homomorphism from the coordinates of a rational principal open to
those of a marked spread induces a continuous map on complex points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open MvPolynomial

namespace MarkedSpread

variable (W : MarkedSpread)

theorem aeval_poly_pointOf (z : W.locus) (a : W.A) :
    aeval z.val (W.poly a) = W.pointOf z a := by
  rw [← W.coord_pointOf z, W.aeval_poly]

def genericPoint : W.locus := ⟨W.generic, W.generic_mem⟩

theorem pointOf_generic : W.pointOf W.genericPoint = W.A.val :=
  W.coord_injective (by rw [W.coord_pointOf, W.coord_val]; rfl)

theorem pointOf_genericPoint (a : W.A) : W.pointOf W.genericPoint a = (a : ℂ) :=
  congrFun (congrArg DFunLike.coe W.pointOf_generic) a

theorem continuous_pointOf (a : W.A) : Continuous (fun z : W.locus => W.pointOf z a) := by
  simp_rw [← W.aeval_poly_pointOf]
  have h : Continuous (fun x : W.ι → ℂ => aeval x (W.poly a)) := by
    simpa only [eval_map, aeval_def] using continuous_eval ((W.poly a).map (algebraMap qbar ℂ))
  exact h.comp continuous_subtype_val

end MarkedSpread

/-- A map from a marked spread to a rational principal open, specified on coordinate rings. -/
structure SpreadMorphism {ι : Type} (B : RationalPrincipalOpen ι) where
  W : MarkedSpread
  φ : B.R →+* W.A

namespace SpreadMorphism

variable {ι : Type} {B : RationalPrincipalOpen ι} (R : SpreadMorphism B)

/-- The map on the complex points of the spread. -/
def toBase : C(R.W.locus, B.domain) where
  toFun z := B.ofHom ((R.W.pointOf z).toRingHom.comp R.φ)
  continuous_toFun := continuous_induced_rng.mpr
    (continuous_pi fun i => R.W.continuous_pointOf (R.φ (B.coordinate i)))

theorem evaluate_toBase (z : R.W.locus) :
    B.evaluate (R.toBase z) = (R.W.pointOf z).toRingHom.comp R.φ :=
  B.evaluate_ofHom _

def genericPoint : B.domain := R.toBase R.W.genericPoint

theorem evaluate_genericPoint :
    B.evaluate R.genericPoint = R.W.A.val.toRingHom.comp R.φ := by
  rw [genericPoint, evaluate_toBase, MarkedSpread.pointOf_generic]

/-- Represent the pullback of a coordinate function by a polynomial in the spread coordinates. -/
def pullbackPolynomial (a : B.R) := R.W.poly (R.φ a)

theorem evaluate_pullbackPolynomial (z : R.W.locus) (a : B.R) :
    aeval z.val (R.pullbackPolynomial a) = B.evaluate (R.toBase z) a := by
  rw [evaluate_toBase, RingHom.comp_apply]
  exact R.W.aeval_poly_pointOf z (R.φ a)

end SpreadMorphism

/-- The spread morphism associated with a homomorphism of coordinate rings. -/
abbrev MarkedSpread.spreadMorphism (W : MarkedSpread) {ι : Type} {B : RationalPrincipalOpen ι}
    (f : B.R →+* W.A) : SpreadMorphism B := ⟨W, f⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
