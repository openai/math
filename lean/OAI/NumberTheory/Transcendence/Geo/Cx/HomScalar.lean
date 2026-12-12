module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Actions
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Module.Hom

/-!
# Scalar actions and sums on cochain maps

Scalars on the target complex (or diagram of complexes) act on Homs.
Compatible with canonical scalars for ℤ; as in `Geo.Cx.Actions` avoid
*assuming* an abstract ℤ-action. Other nonstandard scalars may also
overlap; e.g. if activating `scalarEnd`, the `Preadditive` action of
endomorphisms agrees definitionally but one may need
`attribute [local implicit_reducible] Hom.comp`.

We provide formulas both for `X ⟶ₖ Y` and `X ⟶ Y`; likewise module
instances on both `NatX P Q` and `P ⟶ Q` from scalars on `Q`.
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u v w
namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {R : Type*} [Ring R] {ι : Type*}

namespace Hom

lemma linear_rat [X.Scalar ℚ] [Y.Scalar ℚ] (f : X ⟶ₖ Y) : f.Linear ℚ :=
  fun i => map_rat_smul (f.f i)

section

variable [Y.Scalar R]

instance (priority := low) module : Module R (X ⟶ₖ Y) where
  smul r f := ⟨fun i => r • f.f i, by simp⟩
  smul_add _ _ _ := ext fun _ _ => smul_add ..
  smul_zero _ := ext fun _ _ => smul_zero _
  one_smul _ := ext fun _ _ => one_smul R _
  mul_smul _ _ _ := ext fun _ _ => mul_smul ..
  add_smul _ _ _ := ext fun _ _ => add_smul ..
  zero_smul _ := ext fun _ _ => zero_smul R _

@[simp] lemma smul_f (r : R) (f : X ⟶ₖ Y) (i) :
    (r • f).f i = r • f.f i := rfl

lemma smul_eq (r : R) (f : X ⟶ₖ Y) : r • f = (Y.smulMap r).comp f := rfl

@[simp] lemma smul_H (r : R) (f : X ⟶ₖ Y) (i) :
    (r • f).H i = r • f.H i :=
  comp_H (Y.smulMap r) f i

lemma smul_comp (r : R) (g : X ⟶ₖ Y) (f : Z ⟶ₖ X) :
    (r • g).comp f = r • g.comp f := rfl

lemma Linear.comp_smul [X.Scalar R] {g : X ⟶ₖ Y} (hg : g.Linear R) (r : R) (f : Z ⟶ₖ X) :
    g.comp (r • f) = r • g.comp f :=
  ext fun _ _ => hg.map_smul _ _

end

lemma comp_rat_smul [Y.Scalar ℚ] [Z.Scalar ℚ] (g : Y ⟶ₖ Z) (r : ℚ) (f : X ⟶ₖ Y) :
    g.comp (r • f) = r • g.comp f :=
  g.linear_rat.comp_smul r f

@[simp] lemma sum_f (s : Finset ι) (f : ι → (X ⟶ₖ Y)) (i) :
    (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i :=
  map_sum (⟨⟨fun g => g.f i, rfl⟩, fun _ _ => rfl⟩ :
    (X ⟶ₖ Y) →+ (X.E i →+ Y.E i)) f s

@[simp] lemma sum_H (s : Finset ι) (f : ι → (X ⟶ₖ Y)) (i) :
    (∑ a ∈ s, f a).H i = ∑ a ∈ s, (f a).H i :=
  by simpa only [HAdd_apply] using map_sum (HAdd X Y i) f s

lemma comp_sum (g : Y ⟶ₖ Z) (s : Finset ι) (f : ι → (X ⟶ₖ Y)) :
    g.comp (∑ a ∈ s, f a) = ∑ a ∈ s, g.comp (f a) := by
  ext
  simp [AddMonoidHom.finsetSum_apply]

lemma sum_comp (s : Finset ι) (g : ι → (Y ⟶ₖ Z)) (f : X ⟶ₖ Y) :
    (∑ a ∈ s, g a).comp f = ∑ a ∈ s, (g a).comp f := by
  ext
  simp [AddMonoidHom.finsetSum_apply]

end Hom

section
variable {Y Z : Cx.{u}}

instance (priority := low) moduleHom [Y.Scalar R] : Module R (X ⟶ Y) := Hom.module

@[simp] lemma sum_f (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).f i = ∑ a ∈ s, (f a).f i := Hom.sum_f s f i

@[simp] lemma sum_H (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).H i = ∑ a ∈ s, (f a).H i := Hom.sum_H s f i

@[simp] lemma smul_f [Y.Scalar R] (r : R) (f : X ⟶ Y) (i) :
    (r • f).f i = r • f.f i := rfl

@[simp] lemma smul_H [Y.Scalar R] (r : R) (f : X ⟶ Y) (i) :
    (r • f).H i = r • f.H i := Hom.smul_H r f i

lemma comp_smul [Z.Scalar R] (f : X ⟶ Y) (r : R) (g : Y ⟶ Z) :
    f ≫ (r • g) = r • (f ≫ g) := rfl

lemma smul_comp [Y.Scalar R] [Z.Scalar R] (r : R) (f : X ⟶ Y) (g : Y ⟶ Z) (hg : g.Linear R) :
    (r • f) ≫ g = r • (f ≫ g) :=
  hg.comp_smul r f

lemma rat_smul_comp [Y.Scalar ℚ] [Z.Scalar ℚ] (r : ℚ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (r • f) ≫ g = r • (f ≫ g) :=
  smul_comp r f g g.linear_rat

end

/-! ### Natural transformations -/

variable {C : Type*} [Category* C] {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}}

namespace NatX

lemma linear_rat [ScalarF ℚ P] [ScalarF ℚ Q] (α : NatX P Q) : α.Linear ℚ :=
  fun _ => Hom.linear_rat _

variable [ScalarF R Q]

instance (priority := low) module : Module R (NatX P Q) where
  smul r α := {
    app i := r • α.app i
    naturality f := by rw [(linear_map Q f).comp_smul, α.naturality, Hom.smul_comp] }
  smul_add _ _ _ := ext fun _ => smul_add ..
  smul_zero _ := ext fun _ => smul_zero _
  one_smul _ := ext fun _ => one_smul R _
  mul_smul _ _ _ := ext fun _ => mul_smul ..
  add_smul _ _ _ := ext fun _ => add_smul ..
  zero_smul _ := ext fun _ => zero_smul R _

@[simp] lemma smul_app (r : R) (α : NatX P Q) (i : C) :
    (r • α).app i = r • α.app i := rfl

end NatX

variable {Q T : C ⥤ Cx.{u}}

instance (priority := low) moduleNat [ScalarF R Q] : Module R (P ⟶ Q) where
  smul r α := {
    app i := r • α.app i
    naturality _ _ f := by rw [comp_smul, α.naturality, smul_comp _ _ _ (linear_map Q f)] }
  smul_add _ _ _ := NatTrans.ext (funext fun _ => smul_add ..)
  smul_zero _ := NatTrans.ext (funext fun _ => smul_zero _)
  one_smul _ := NatTrans.ext (funext fun _ => one_smul R _)
  mul_smul _ _ _ := NatTrans.ext (funext fun _ => mul_smul ..)
  add_smul _ _ _ := NatTrans.ext (funext fun _ => add_smul ..)
  zero_smul _ := NatTrans.ext (funext fun _ => zero_smul R _)

@[simp] lemma smul_app [ScalarF R Q] (r : R) (α : P ⟶ Q) (i : C) :
    (r • α).app i = r • α.app i := rfl

lemma comp_smul_nat [ScalarF R T] (α : P ⟶ Q) (r : R) (β : Q ⟶ T) :
    α ≫ (r • β) = r • (α ≫ β) := rfl

lemma smul_comp_nat [ScalarF R Q] [ScalarF R T] (r : R) (α : P ⟶ Q) (β : Q ⟶ T)
    (hβ : ∀ i, (β.app i).Linear R) :
    (r • α) ≫ β = r • (α ≫ β) :=
  NatTrans.ext (funext fun i => smul_comp r (α.app i) (β.app i) (hβ i))

lemma rat_smul_comp_nat [ScalarF ℚ Q] [ScalarF ℚ T] (r : ℚ) (α : P ⟶ Q) (β : Q ⟶ T) :
    (r • α) ≫ β = r • (α ≫ β) :=
  smul_comp_nat r α β (fun _ => Hom.linear_rat _)

end OAI.NumberTheory.Transcendence.Cx
