module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Fiberwise flatness for finite morphisms
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.Fiberwise

open TensorProduct IsLocalRing

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N]


variable {P : Type} [AddCommGroup P] [Module B P]
variable [Module A M] [Module A N] [Module A P]
  [IsScalarTower A B M] [IsScalarTower A B N] [IsScalarTower A B P]

lemma tensorInj (L : Type) [CommRing L] [Algebra B L] [Algebra A L] [IsScalarTower A B L]
    (f : M →ₗ[B] N) (g : N →ₗ[B] P) (hs : Function.Surjective g)
    (he : Function.Exact f g) (hi : Function.Injective f)
    [Module.Flat A P]
    [Module.Flat (B ⊗[A] L) ((B ⊗[A] L) ⊗[B] P)] :
    Function.Injective (f.lTensor L) := by
  let D := B ⊗[A] L
  let : Algebra L D := Algebra.TensorProduct.rightAlgebra
  let e := (Algebra.IsPushout.cancelBaseChange A L B D M).symm
  let e' := (Algebra.IsPushout.cancelBaseChange A L B D N).symm

  have square (x) : f.baseChange D (e x) = e' ((f.restrictScalars A).lTensor L x) := by
    induction x with
    | add x y hx hy => simp [hx,hy]
    | tmul => simp [e,e']
  have hiD : Function.Injective (f.baseChange D) := by
    intro x y h
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [square,square] at h
    exact congrArg e ((g.restrictScalars A).lTensor_injective_of_exact_of_flat hs
      (f.restrictScalars A) hi he L (e'.injective h))
  let j : D →ₐ[B] L := Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (AlgHom.id _ _) (fun _ _ => Commute.all ..)
  let := j.toAlgebra
  let : IsScalarTower B D L := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes _).symm)
  have hh := (g.baseChange D).lTensor_injective_of_exact_of_flat
    (LinearMap.baseChange_surjective D hs) _ hiD
    (lTensor_exact D he hs) L

  let d := (AlgebraTensorModule.cancelBaseChange B D D L M).symm
  let d' := (AlgebraTensorModule.cancelBaseChange B D D L N).symm
  have square' (x) : (f.baseChange D).lTensor L (d x) = d' (f.lTensor L x) := by
    induction x with
    | add x y hx hy => simp [hx,hy]
    | tmul => simp [d,d']
  exact fun x y h => d.injective (hh (by rw [square',square',h]))


lemma free [IsLocalRing B] [Module.FinitePresentation B P] [Module.Flat A P]
    [Module.Flat (B ⊗[A] ResidueField B) ((B ⊗[A] ResidueField B) ⊗[B] P)] :
    Module.Free B P := by
  obtain ⟨n,g,h⟩ := Module.Finite.exists_fin' B P
  have := Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker g h)
  exact Module.free_of_lTensor_residueField_injective _ _ h g.exact_subtype_ker_map
    (tensorInj (A := A) (ResidueField B) _ _ h g.exact_subtype_ker_map g.ker.injective_subtype)


variable {X Y S : Scheme.{0}}

/-- Test after arbitrary base change landing over a field-valued point. -/
def Fieldwise (Q : MorphismProperty Scheme.{0}) (f : X ⟶ Y) (g : Y ⟶ S) :=
  ∀ {X' Y'} {j : Y' ⟶ Y} {i : X' ⟶ X} {p : X' ⟶ Y'}, IsPullback i p f j →
    ∀ {k : Type} [Field k] (a : Y' ⟶ Sp k) (b : Sp k ⟶ S), j ≫ g = a ≫ b → Q p

lemma Fieldwise.base {Q : MorphismProperty Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ S}
    (h : Fieldwise Q f g) {X' Y'} {j : Y' ⟶ Y} {i : X' ⟶ X} {p : X' ⟶ Y'}
    (sq : IsPullback i p f j) :
    Fieldwise Q p (j ≫ g) := by
  intro _ _ _ _ _ sq' k _ a b e
  exact h (sq'.paste_horiz sq) a b (by simpa)


lemma flat_spec {C : Type} [CommRing C] [IsLocalRing B] [Algebra B C]
    (fi : IsFinite (Sp.map (algebraMap B C)))
    (fp : LocallyOfFinitePresentation (Sp.map (algebraMap B C)))
    (flat : Flat (Sp.map (algebraMap B C) ≫ Sp.map (algebraMap A B)))
    (h : Fieldwise (@Flat) (Sp.map (algebraMap B C)) (Sp.map (algebraMap A B))) :
    Flat (Sp.map (algebraMap B C)) := by
  let := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Module.Finite B C := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp fi)
  let : Algebra.FinitePresentation B C := RingHom.finitePresentation_algebraMap.mp
    ((LocallyOfFinitePresentation.SpecMap_iff _).mp fp)
  have := Module.FinitePresentation.of_finite_of_finitePresentation B C
  rw [← Sp.map_comp] at flat
  have : Module.Flat A C := Flat.SpecMap_iff.mp flat
  let K := ResidueField B
  let D := B ⊗[A] K
  let : Algebra K D := Algebra.TensorProduct.rightAlgebra
  have e : Sp.map (algebraMap B D) ≫ Sp.map (algebraMap A B) =
      Sp.map (algebraMap K D) ≫ Sp.map (algebraMap A K) := by
    rw [← Sp.map_comp, ← Sp.map_comp, ← IsScalarTower.algebraMap_eq A B D,
      ← IsScalarTower.algebraMap_eq A K D]
  have ft := h (IsPullback.of_hasPullback (Sp.map (algebraMap B D)) _).flip
    _ _ e

  have : Module.Flat D (D ⊗[B] C) := by
    apply RingHom.flat_algebraMap_iff.mp
    apply (Flat.SpecMap_iff (f := CommRingCat.ofHom _)).mp
    rw [← pullbackSpecIso_inv_fst']
    unfold Sp.map at ft
    infer_instance
  have : Module.Free B C := free (A := A)
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

omit [Algebra A B] in
lemma flat_local [IsLocalRing B] (f : X ⟶ Sp B) (g : Sp B ⟶ Sp A)
    [IsFinite f] [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : Fieldwise (@Flat) f g) : Flat f := by
  have := isAffine_of_isAffineHom f
  let j := X.isoSpec.inv
  have h' : Fieldwise (@Flat) (j ≫ f) g := by
    rw [← Category.id_comp g]
    exact h.base (p := j ≫ f) (i := j) (j := 𝟙 _)
      (IsPullback.of_horiz_isIso ⟨by simp⟩)
  let := (Sp.pre g).toAlgebra
  let C := Γ(X, ⊤)
  let : Algebra B C := (Sp.pre (j ≫ f)).toAlgebra
  have e : Sp.map (algebraMap A B) = g := Sp.map_pre _
  have e' : Sp.map (algebraMap B C) = j ≫ f := Sp.map_pre _

  suffices hf : Flat (Sp.map (algebraMap B C)) by
    have : Flat (j ≫ f) := e' ▸ hf
    have : Flat (inv j) := inferInstance
    simpa only [IsIso.inv_hom_id_assoc] using (Flat.comp (inv j) (j ≫ f))
  apply flat_spec (A := A)
  · rw [e']; infer_instance
  · rw [e']; infer_instance
  · rw [e',e,Category.assoc]; infer_instance
  · rwa [e',e]

lemma cancel (f : X ⟶ Y) (g : Y ⟶ S) [Mono g] (h : Flat (f ≫ g)) : Flat f := by
  have sq : IsPullback (𝟙 _) f (f ≫ g) g :=
    IsPullback.mk' (by simp) (by intros; simp_all) (fun _ a b e =>
      ⟨a, by simp, by rw [← cancel_mono g, Category.assoc,e]⟩)
  exact MorphismProperty.of_isPullback (P := @Flat) sq h

theorem flat (f : X ⟶ Y) (g : Y ⟶ Sp A)
    [IsFinite f] [LocallyOfFinitePresentation f] [Flat (f ≫ g)]
    (h : Fieldwise (@Flat) f g) : Flat f := by
  apply Flat.of_stalkMap
  intro x
  let t := Y.fromSpecStalk (f x)
  have aux {B : Type} [CommRing B] [IsLocalRing B] (u : Sp B ⟶ Y) [Flat u] :
      Flat (pullback.snd f u) := by
    have : Flat (pullback.snd f u ≫ u ≫ g) := by
      rw [← pullback.condition_assoc]; infer_instance
    exact flat_local _ _ (h.base (IsPullback.of_hasPullback f u))
  have : Flat (pullback.snd f t) := @aux (Y.presheaf.stalk (f x)) inferInstance inferInstance t (show Flat t by infer_instance)
  let j := pullback.lift (X.fromSpecStalk x) (Spec.map (f.stalkMap x))
    (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  have : Flat j := cancel _ (pullback.fst f t) (by dsimp [j]; rw [pullback.lift_fst]; infer_instance)

  have e : j ≫ pullback.snd f t = Spec.map (f.stalkMap x) := pullback.lift_snd ..
  apply Flat.SpecMap_iff.mp
  rw [← e]
  infer_instance

theorem finite (f : X ⟶ Y) (g : Y ⟶ S) [IsProper f]
    (h : Fieldwise (@IsFinite) f g) : IsFinite f := by
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite, locallyQuasiFinite_iff_isFinite_fiber]
  exact ⟨inferInstance,fun y => h (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))
    (k := Y.residueField y) (𝟙 _) _ (Category.id_comp _).symm⟩


lemma fieldwise_of_model {Q : MorphismProperty Scheme.{0}} [Q.IsStableUnderBaseChange]
    (f : X ⟶ Y) (g : Y ⟶ S)
    (h : ∀ {k : Type} [Field k] (i : Sp k ⟶ S),
      ∃ (X' Y' : Scheme) (j : Y' ⟶ Y) (l : Y' ⟶ Sp k) (a : X' ⟶ X) (b : X' ⟶ Y'),
        IsPullback j l g i ∧ IsPullback a b f j ∧ Q b) :
    Fieldwise Q f g := by
  intro X' Y' j i p sq k _ u v e
  obtain ⟨_,_,j₀,_,_,_,t,t',hb⟩ := h v
  have he : t.lift j u e ≫ j₀ = j := t.lift_fst ..
  rw [← he] at sq
  exact MorphismProperty.of_isPullback (P := Q) (sq.of_right' t') hb


end OAI.NumberTheory.Transcendence.Modularity.Fiberwise
