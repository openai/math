module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat

/-! Linear wrappers for change of coefficients on singular cohomology. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {i : ℤ}

section

variable {R S T : Type*} [Ring R] [Ring S] [Ring T] [Module R A] [Module S B] [Module T D]
  {σ : R →+* S} {τ : S →+* T}

variable (X) in
/-- Coefficient postcomposition on singular cohomology. Also for semilinear
coefficients. -/
def postH (f : A →ₛₗ[σ] B) (i : ℤ) : cohom A X i →ₛₗ[σ] cohom B X i :=
  (post X f.toAddMonoidHom).HSemilinear (post_semilinear _ _ (fun r a => f.map_smulₛₗ r a)) i

lemma postH_apply (f : A →ₛₗ[σ] B) (x : cohom A X i) :
    postH X f i x = (post X f.toAddMonoidHom).H i x := rfl

@[simp] lemma postH_constClass (f : A →ₛₗ[σ] B) (a : A) :
    postH X f 0 (constClass X a) = constClass X (f a) :=
  post_constClass f.toAddMonoidHom a

lemma postH_pull (f : A →ₛₗ[σ] B) (g : C(X,Y)) (x : cohom A Y i) :
    postH X f i ((pull A g).H i x) = (pull B g).H i (postH Y f i x) := by
  simp only [postH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, post_pull]

@[simp] lemma postH_id (i : ℤ) :
    postH X (LinearMap.id : A →ₗ[R] A) i = .id := by
  refine LinearMap.ext fun x => ?_
  change (post X (AddMonoidHom.id A)).H i x = _
  rw [post_id, Cx.Hom.id_H]
  rfl

@[simp] lemma postH_comp {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
    (g : B →ₛₗ[τ] D) (f : A →ₛₗ[σ] B) (i : ℤ) :
    postH X (g.comp f) i = (postH X g i).comp (postH X f i) := by
  refine LinearMap.ext fun x => ?_
  change (post X (g.toAddMonoidHom.comp f.toAddMonoidHom)).H i x = _
  rw [post_comp, Cx.Hom.comp_H]
  rfl

@[simp] lemma postH_add (f g : A →ₛₗ[σ] B) (i : ℤ) :
    postH X (f + g) i = postH X f i + postH X g i := by
  refine LinearMap.ext fun x => ?_
  change (post X (f.toAddMonoidHom + g.toAddMonoidHom)).H i x = _
  rw [post_add, Cx.Hom.add_H]
  rfl

@[simp] lemma postH_zero (i : ℤ) : postH X (0 : A →ₛₗ[σ] B) i = 0 := by
  refine LinearMap.ext fun x => ?_
  change (post X (0 : A →+ B)).H i x = _
  rw [post_zero, Cx.Hom.zero_H]
  rfl

end

lemma postH_injective {K : Type*} [DivisionRing K] [Module K A] [Module K B]
    {f : A →ₗ[K] B} (hf : Function.Injective f) : Function.Injective (postH X f i) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h := postH_comp (X := X) g f i
  rw [hg, postH_id] at h
  exact Function.LeftInverse.injective (g := postH X g i) (fun x => LinearMap.congr_fun h.symm x)

/-- Compatibility with bundled pullback. -/
lemma postH_pullH {R S : Type*} [Ring R] [Ring S] {σ : R →+* S}
    {U V : Type} [Ring U] [Ring V] [Module R U] [Module S V]
    (f : U →ₛₗ[σ] V) (g : C(X,Y)) (x : cohom U Y i) :
    postH X f i (pullH U g i x) = pullH V g i (postH Y f i x) :=
  postH_pull f g x

variable {j k : ℤ}

lemma postH_cupH {R S : Type} [CommRing R] [CommRing S]
    (σ : R →+* S) (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    postH X σ.toSemilinearMap k (cupH h x y) =
      cupH h (postH X σ.toSemilinearMap i x) (postH X σ.toSemilinearMap j y) :=
  post_cupH σ h x y

/-- Extension of coefficients. -/
def extendH (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (X : Type) [TopologicalSpace X] (i : ℤ) : cohom R X i →ₗ[R] cohom S X i :=
  postH X (Algebra.linearMap R S) i

section

variable {R : Type} (S : Type) [CommRing R] [CommRing S] [Algebra R S]

lemma extendH_apply (x : cohom R X i) :
    extendH R S X i x = (post X (algebraMap R S).toAddMonoidHom).H i x := rfl

@[simp] lemma extendH_constClass (a : R) :
    extendH R S X 0 (constClass X a) = constClass X (algebraMap R S a) :=
  post_constClass (algebraMap R S).toAddMonoidHom a

@[simp] lemma extendH_self (x : cohom R X i) : extendH R R X i x = x := by
  change (post X (AddMonoidHom.id R)).H i x = _
  rw [post_id, Cx.Hom.id_H]; rfl

lemma extendH_pullH (g : C(X,Y)) (x : cohom R Y i) :
    extendH R S X i (pullH R g i x) = pullH S g i (extendH R S Y i x) :=
  postH_pullH (Algebra.linearMap R S) g x

lemma extendH_cupH (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    extendH R S X k (cupH h x y) = cupH h (extendH R S X i x) (extendH R S X j y) :=
  post_cupH (algebraMap R S) h x y

lemma extendH_extendH (T : Type) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (x : cohom R X i) :
    extendH S T X i (extendH R S X i x) = extendH R T X i x := by
  simp only [extendH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp]
  rw [IsScalarTower.algebraMap_eq R S T]
  rfl

end

lemma extendH_injective (K S : Type) [Field K] [CommRing S] [Nontrivial S] [Algebra K S]
    (X : Type) [TopologicalSpace X] (i : ℤ) :
    Function.Injective (extendH K S X i) :=
  postH_injective (f := Algebra.linearMap K S) (FaithfulSMul.algebraMap_injective K S)

open scoped ComplexConjugate

variable (X) in
/-- Conjugation on singular cohomology. -/
def conjH (i : ℤ) : cohom ℂ X i →ₛₗ[starRingEnd ℂ] cohom ℂ X i :=
  postH X (starRingEnd ℂ).toSemilinearMap i

lemma conjH_apply (x : cohom ℂ X i) :
    conjH X i x = (post X (starRingEnd ℂ).toAddMonoidHom).H i x := rfl

@[simp] lemma conjH_constClass (a : ℂ) :
    conjH X 0 (constClass X a) = constClass X (conj a) :=
  post_constClass (starRingEnd ℂ).toAddMonoidHom a

lemma conjH_pullH (g : C(X,Y)) (x : cohom ℂ Y i) :
    conjH X i (pullH ℂ g i x) = pullH ℂ g i (conjH Y i x) :=
  postH_pullH _ _ _

lemma conjH_cupH (h : i+j=k) (x : cohom ℂ X i) (y : cohom ℂ X j) :
    conjH X k (cupH h x y) = cupH h (conjH X i x) (conjH X j y) :=
  post_cupH (starRingEnd ℂ) h x y

@[simp] lemma conjH_conjH (x : cohom ℂ X i) : conjH X i (conjH X i x) = x := by
  have e : (starRingEnd ℂ).toAddMonoidHom.comp (starRingEnd ℂ).toAddMonoidHom
      = AddMonoidHom.id ℂ := AddMonoidHom.ext (by simp)
  rw [conjH_apply, conjH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← post_comp, e, post_id, Cx.Hom.id_H]
  rfl

@[simp] lemma conjH_extendH_rat (x : cohom ℚ X i) :
    conjH X i (extendH ℚ ℂ X i x) = extendH ℚ ℂ X i x := by
  have e : (starRingEnd ℂ).toAddMonoidHom.comp (algebraMap ℚ ℂ).toAddMonoidHom
      = (algebraMap ℚ ℂ).toAddMonoidHom :=
    congrArg RingHom.toAddMonoidHom (Subsingleton.elim
      ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ))
  rw [conjH_apply, extendH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp, e]

end OAI.NumberTheory.Transcendence.Betti
