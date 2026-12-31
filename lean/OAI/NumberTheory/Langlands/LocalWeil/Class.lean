module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Local Weil class map

Data definition; archimedean formulas in `ClassArch`, CFT interface
in `LocalReciprocity.Reciprocity`. See paper 2, Reciprocity convention.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

/-- A characterization of the class map. At finite primes we use the norm criterion. -/
structure ClassCriterion (p : LocalWeil K →ₜ* Kˣ) : Prop where
  ord [IsUltrametricDist K] (w : LocalWeil K) : ordHom K (p w) = degree K w
  norm [IsUltrametricDist K] {L : Type} [NontriviallyNormedField L] [LocalFld L]
    (f : ClosureHom K L) (hf : Continuous f.base) (w : LocalWeil K)
    (hw : toGalois K w ∈ f.galMap.toMonoidHom.range) :
    p w ∈ f.base.normUnits.range
  complex [IsArch K] (h : absDegree K = 2) (z : ℂˣ) :
    archEmb K (p (ofComplex K z)) = (z : ℂ)⁻¹
  real [IsArch K] (h : absDegree K = 1) (z : ℂˣ) :
    archEmb K (p (ofComplex K z)) = (Complex.normSq z : ℂ)⁻¹
  conj [IsArch K] (h : absDegree K = 1) : p (j K) = -1

/-- Arithmetic class, sending arithmetic Frobenius lifts to uniformizers. -/
def classArith : LocalWeil K →ₜ* Kˣ :=
  Classical.epsilon (ClassCriterion K)

theorem classCriterion_classArith_of_exists (h : ∃ p, ClassCriterion K p) :
    ClassCriterion K (classArith K) :=
  Classical.epsilon_spec h

/-- Geometric class (Tate convention): `r` inverse on abelianization. -/
def classGeom : LocalWeil K →ₜ* Kˣ := (classArith K)⁻¹

theorem classGeom_apply (w : LocalWeil K) :
    classGeom K w = (classArith K w)⁻¹ := by rfl

theorem classArith_apply (w : LocalWeil K) :
    classArith K w = (classGeom K w)⁻¹ := by
  rw [classGeom_apply, inv_inv]

end OAI.NumberTheory.Langlands.LocalWeil
