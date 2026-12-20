module

public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Abelian varieties

An abelian variety over `k` means a proper geometrically integral group scheme over `k`
(the usual definition as in the Stacks Project).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV

open AlgebraicGeometry CategoryTheory
open scoped MonObj

/-- Abelian variety over a field. -/
structure AbVar (k : Type) [Field k] where
  sch : Over (Spec (.of k))
  [proper : IsProper sch.hom]
  [integral : GeometricallyIntegral sch.hom]
  [group : GrpObj sch]

attribute [instance] AbVar.proper AbVar.integral AbVar.group

/-- `Spec R` viewed as a scheme over `k`. -/
abbrev spec (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k : Type} [Field k]
variable {R S T : Type} [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- `Spec` in schemes over `k`, on arrows. -/
def specMap (f : R →ₐ[k] S) : spec k S ⟶ spec k R :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

lemma specMap_id : specMap (AlgHom.id k R) = 𝟙 _ := by
  ext1; exact Spec.map_id _

lemma specMap_comp (g : S →ₐ[k] T) (f : R →ₐ[k] S) :
    specMap (g.comp f) = specMap g ≫ specMap f := by
  ext1
  exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

namespace AbVar

variable (A : AbVar k)

instance : IsCommMonObj A.sch :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.sch

/-- Points of `A` over a `k`-algebra; additive notation. -/
def Point (R : Type) [CommRing R] [Algebra k R] : Type :=
  Additive (spec k R ⟶ A.sch)

instance : AddCommGroup (A.Point R) := by unfold Point; infer_instance

/-- Map of point groups induced by a `k`-algebra homomorphism. -/
def map (f : R →ₐ[k] S) : A.Point R →+ A.Point S where
  toFun P := Additive.ofMul (specMap f ≫ Additive.toMul P)
  map_zero' := MonObj.comp_one (M := A.sch) (specMap f)
  map_add' P Q := MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q)

lemma map_comp (g : S →ₐ[k] T) (f : R →ₐ[k] S) (P : A.Point R) :
    A.map (g.comp f) P = A.map g (A.map f P) := by
  change specMap (g.comp f) ≫ Additive.toMul P = _
  rw [specMap_comp, Category.assoc]; rfl

lemma map_id (P : A.Point R) : A.map (AlgHom.id k R) P = P := by
  change specMap (AlgHom.id k R) ≫ Additive.toMul P = Additive.toMul P
  rw [specMap_id, Category.id_comp]

end AbVar

end SAV
