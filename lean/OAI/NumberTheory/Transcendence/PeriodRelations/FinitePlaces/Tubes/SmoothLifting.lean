module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.GraphEquations
import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Lift

open Function (Surjective)
open scoped Matrix TensorProduct
open MvPolynomial
universe u

variable {R k A : Type u} [CommRing R] [CommRing k] [CommRing A]
  [Algebra R k] [Algebra k A] [Algebra R A] [IsScalarTower R k A]
variable {ι : Type} {f : ι → MvPolynomial ι R} {x : ι → A}

variable (k) in
structure Retr (f : ι → MvPolynomial ι R) (x : ι → A) : Prop where
  gen : Surjective (aeval (R := R) x)
  zero : val f x = 0
  retract {T : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower R k T]
    (q : T →ₐ[k] A) (sq : (RingHom.ker q)^2 = ⊥)
    (y : ι → T) (yx : q ∘ y = x) :
    ∃ g : A →ₐ[R] T, g ∘ x = y - val f y

section
omit [Algebra R A] [IsScalarTower R k A]

/-- Endomorphism of a free thickening to first order,
reducing to identity modulo relations. -/
lemma section_values {P : Type u} [CommRing P] [Algebra k P] [Algebra.FormallySmooth k A]
    (p : P →ₐ[k] A) (hp : Surjective p) :
    ∃ s : A → P, (∀ a, p (s a) = a) ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (q : T →ₐ[k] A),
        (RingHom.ker q)^2 = ⊥ → ∀ g : P →ₐ[k] T, q.comp g = p →
        ∃ r : A →ₐ[k] T, ∀ a, r a = g (s a) := by
  let I := (RingHom.ker p.toRingHom)^2
  let lift := p.kerSquareLift
  have hl : Surjective lift := by
    intro a
    obtain ⟨z, rfl⟩ := hp a
    exact ⟨Ideal.Quotient.mk I z, rfl⟩
  have sq : IsNilpotent (RingHom.ker lift.toRingHom) :=
    ⟨2, by rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]; rfl⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (.id _ _) lift hl sq
  choose s hs using fun a => Ideal.Quotient.mk_surjective (l a)
  refine ⟨s, fun a => (congrArg lift (hs a)).trans
    (Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _), ?_⟩
  intro T _ _ q hq g hg
  have u : Ideal.map g (RingHom.ker p.toRingHom) ≤ RingHom.ker q := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun _ hx => (AlgHom.congr_fun hg _).trans hx
  have v : I.map g ≤ ⊥ := by
    unfold I
    rw [Ideal.map_pow, ← hq]
    exact Ideal.pow_right_mono u _
  let r := Ideal.Quotient.liftₐ I g (fun _ hx => v (Ideal.mem_map_of_mem _ hx))
  exact ⟨r.comp l, fun a => congrArg r (hs a).symm⟩

end

lemma retract_exists [Algebra.FormallySmooth k A]
    (hk : Surjective (algebraMap R k))
    (x : ι → A) (hx : Surjective (aeval (R := k) x)) :
    ∃ f : ι → MvPolynomial ι R, Retr k f x := by
  obtain ⟨s, hs, hr⟩ := section_values _ hx
  choose f hf using fun i => MvPolynomial.map_surjective _ hk (X i - s (x i))
  refine ⟨f, ⟨?_, ?_, ?_⟩⟩
  · intro a
    obtain ⟨p, rfl⟩ := hx a
    obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ hk p
    exact ⟨p, (aeval_map_algebraMap ..).symm⟩
  · funext i
    show aeval x (f i) = 0
    rw [← aeval_map_algebraMap k, hf, map_sub, aeval_X, hs, sub_self]
  · intro T _ _ _ _ q hq y yx
    obtain ⟨r, e⟩ := hr q hq (aeval y) ((comp_aeval y q).trans (congrArg aeval yx))
    refine ⟨r.restrictScalars R, funext fun i => ?_⟩
    change r (x i) = y i - aeval y (f i)
    rw [e, ← aeval_map_algebraMap k y (f i), hf, map_sub, aeval_X, sub_sub_cancel]

namespace Retr

variable [Fintype ι] [DecidableEq ι]
variable {T : Type u} [CommRing T] [Algebra R T] [Algebra k T] [IsScalarTower R k T]

omit [Algebra R T] [IsScalarTower R k T] [Algebra R A] [IsScalarTower R k A] in
lemma annihilate {q : T →ₐ[k] A} (sq : (RingHom.ker q)^2 = ⊥)
    (a b : T) (ha : q a = 0) (hb : q b = 0) : a * b = 0 :=
  (le_of_eq ((pow_two _).symm.trans sq))
    (Ideal.mul_mem_mul (RingHom.mem_ker.mpr ha) (RingHom.mem_ker.mpr hb))

lemma fixed (r : Retr k f x)
    (q : T →ₐ[k] A) (sq : (RingHom.ker q)^2 = ⊥)
    (y : ι → T) (hy : q ∘ y = x)
    (E : Matrix ι ι T) (he : q.mapMatrix E = J f x) :
    E *ᵥ val f y = val f y := by
  obtain ⟨g, hg⟩ := r.retract q sq y hy
  let p := q.restrictScalars R
  have py : p ∘ y = x := hy
  have qv : p ∘ val f y = 0 := by rw [val_map, py, r.zero]
  have z : val f (g ∘ x) = 0 := by
    rw [← val_map, r.zero]
    exact funext fun _ => map_zero g
  have neg (i) : q ((-val f y) i) = 0 :=
    (map_neg q _).trans (neg_eq_zero.mpr (congrFun qv i))
  rw [hg, sub_eq_add_neg,
    val_add f _ _ (fun i j => annihilate sq _ _ (neg i) (neg j)), Matrix.mulVec_neg,
    ← sub_eq_add_neg, sub_eq_zero] at z
  have m : (E - J f y) *ᵥ val f y = 0 :=
    mv p p (annihilate sq) (by rw [map_sub, J_map, py, sub_eq_zero];exact he) qv
  rw [Matrix.sub_mulVec, ← z, sub_eq_zero] at m
  exact m

lemma tangent (r : Retr k f x)
    (j : A →ₐ[R] T)
    (q : T →ₐ[k] A) (sq : (RingHom.ker q)^2 = ⊥)
    (qj : ∀ a, q (j a) = a) (t : ι → T) (qt : ∀ i, q (t i) = 0) :
    j.mapMatrix (J f x * J f x) *ᵥ t = j.mapMatrix (J f x) *ᵥ t := by
  have z : val f (j ∘ x) = 0 := by
    rw [← val_map, r.zero]
    exact funext fun _ => map_zero j
  have h := r.fixed q sq (j ∘ x + t)
    (funext fun i => by rw [Function.comp_apply, Pi.add_apply, Function.comp_apply,
      map_add, qj, qt, add_zero]) (j.mapMatrix (J f x)) (Matrix.ext fun _ _ => qj _)
  rw [val_add f _ _ (fun i k => annihilate sq _ _ (qt i) (qt k)), z, zero_add,
    ← J_map, Matrix.mulVec_mulVec] at h
  rw [map_mul]
  exact h

open TrivSqZeroExt DualNumber in
lemma idem (r : Retr k f x) : J f x * J f x = J f x := by
  let i := IsScalarTower.toAlgHom R A (DualNumber A)
  let q := fstHom k A A
  have test (a : A) : snd (i a * eps) = a := by
    change snd (inl a * eps) = a
    simp
  apply Matrix.ext
  intro m n
  have qt (j : ι) : q ((Pi.single n eps : ι → _) j) = 0 := by
    by_cases h : j = n
    · rw [h, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne h, map_zero]
  have e := r.tangent i q (kerIdeal_sq A A) (fun _ => rfl) _ qt
  rw [Matrix.mulVec_single, Matrix.mulVec_single] at e
  exact (test _).symm.trans ((congrArg snd (congrFun e m)).trans (test _))

lemma graph (r : Retr k f x) : Graph f x (J f x) :=
  Graph.of_j _ r.idem r.zero

lemma factor (r : Retr k f x)
    (q : T →ₐ[k] A) (sq : (RingHom.ker q)^2 = ⊥)
    {y : ι → T} {E : Matrix ι ι T} (g : Graph f y E)
    (hy : q ∘ y = x) (he : q.mapMatrix E = J f x) :
    ∃ i : A →ₐ[R] T, i ∘ x = y ∧ i.mapMatrix (J f x) = E := by
  obtain ⟨i, h⟩ := r.retract q sq y hy
  rw [← r.fixed q sq y hy E he, g.zero, sub_zero] at h
  refine ⟨i, h, ?_⟩
  have z := r.graph.map i
  rw [J_map, h] at z ⊢
  exact (g.eq (q.restrictScalars R) (annihilate sq)
    ((congrArg (J f) hy).trans he.symm) z.idem).symm

variable {B : Type u} [CommRing B] [Algebra R B]

lemma fiber (r : Retr k f x)
    {y : ι → B} {E : Matrix ι ι B} (rep : Rep f y E)
    (p : B →ₐ[R] A) (py : p ∘ y = x) (pe : p.mapMatrix E = J f x) :
    FiberTest k p := by
  intro T _ _ _ _ q sq g qg b pb
  have hy : q ∘ g ∘ y = x := funext fun i => (qg _).trans (congrFun py i)
  have he : q.mapMatrix (g.mapMatrix E) = J f x :=
    (Matrix.ext fun i j => qg (E i j)).trans pe
  obtain ⟨i, hx, hj⟩ := r.factor q sq (rep.graph.map g) hy he
  have e : i.comp p = g :=
    rep.ext (show i ∘ p ∘ y = _ by rw [py, hx])
      (show i.mapMatrix (p.mapMatrix E) = _ by rw [pe, hj])
  rw [← e, AlgHom.comp_apply, pb, map_zero]

lemma lifts [Algebra.FinitePresentation k A] (r : Retr k f x)
    (hk : Surjective (algebraMap R k)) : Lifts R k A := by
  obtain ⟨S, _, _, y, E, rep⟩ := Rep.exists_rep f
  obtain ⟨p, py, pe⟩ := rep.lift r.graph
  have := rep.fp
  refine lifts_of_tests k hk p ?_ (rep.central p ?_ ?_) (r.fiber rep p py pe)
  · intro a
    obtain ⟨t, rfl⟩ := r.gen a
    rw [← py]
    exact ⟨_, AlgHom.congr_fun (comp_aeval y p) t⟩
  · rw [py, pe]
  · rw [py, r.zero]

end Retr

lemma smooth_lifts' (hk : Surjective (algebraMap R k)) [Algebra.Smooth k A] :
    Lifts R k A := by
  obtain ⟨_, g, hg, _⟩ := Algebra.FinitePresentation.out (R := k) (A := A)
  have hx : Surjective (aeval (R := k) (g ∘ X)) := by
    have e : aeval (g ∘ X) = g := by ext; rw [aeval_X]; rfl
    rwa [e]
  obtain ⟨_, r⟩ := retract_exists hk _ hx
  exact r.lifts hk

omit [Algebra R A] [IsScalarTower R k A] in
/-- A smooth algebra lifts to a smooth algebra through an arbitrary
surjection on the base. -/
public theorem smooth_lifts (hk : Surjective (algebraMap R k))
    [Algebra.Smooth k A] : Lifts R k A :=
  letI := Algebra.compHom A (algebraMap R k)
  have : IsScalarTower R k A := IsScalarTower.of_algebraMap_eq' rfl
  smooth_lifts' hk

open AlgebraicGeometry CategoryTheory Limits

lemma iso_ring {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Sp.map (e : A →+* B)) := by
  refine ⟨Sp.map (e.symm : B →+* A), ?_, ?_⟩
  · rw [← Sp.map_comp]
    have h : (e : A →+* B).comp (e.symm : B →+* A) = RingHom.id _ := by ext; simp
    rw [h, Sp.map_id]
  · rw [← Sp.map_comp]
    have h : (e.symm : B →+* A).comp (e : A →+* B) = RingHom.id _ := by ext; simp
    rw [h, Sp.map_id]

/-- Any smooth affine scheme over k lifts along a surjection R ↠ k. -/
public theorem affine {R k : Type u} [CommRing R] [CommRing k]
    (p : R →+* k) (hp : Surjective p) {X : Scheme.{u}}
    [IsAffine X] (f : X ⟶ Sp k) [Smooth f] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Sp R) (i : X ⟶ Y),
      IsAffine Y ∧ Smooth g ∧ IsPullback f i (Sp.map p) g := by
  let := p.toAlgebra
  let A : Type u := Γ(X, ⊤)
  let : CommRing A := inferInstanceAs (CommRing Γ(X, ⊤))
  let : Algebra k A := (Spec.preimage (X.isoSpec.inv ≫ f)).hom.toAlgebra
  have ha : Sp.map (algebraMap k A) = X.isoSpec.inv ≫ f :=
    Spec.map_preimage _
  have : Smooth (Sp.map (algebraMap k A)) := by rw [ha]; infer_instance
  have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp this)
  obtain ⟨B, _, _, _, ⟨e⟩⟩ := (smooth_lifts (A := A)
    (show Surjective (algebraMap R k) from hp))
  let g := Sp.map (algebraMap R B)
  let r : Sp A ⟶ Sp (k ⊗[R] B) := Sp.map e.toAlgHom.toRingHom
  have : IsIso r := iso_ring e.toRingEquiv
  let j : X ≅ pullback (Sp.map p) g :=
    X.isoSpec ≪≫ asIso r ≪≫ (pullbackSpecIso R k B).symm
  have w : j.hom ≫ pullback.fst .. = f := by
    have h : (pullbackSpecIso R k B).inv ≫ pullback.fst (Sp.map p) g =
        Sp.map (algebraMap k _) := pullbackSpecIso_inv_fst' ..
    have he : r ≫ Sp.map (algebraMap k _) = Sp.map (algebraMap k A) :=
      (Sp.map_comp ..).symm.trans (congrArg Sp.map (RingHom.ext e.commutes))
    exact (Category.assoc X.isoSpec.hom (r ≫ _) _).trans
      ((congrArg (X.isoSpec.hom ≫ ·) ((Category.assoc ..).trans
        ((congrArg (r ≫ ·) h).trans (he.trans ha)))).trans (X.isoSpec.hom_inv_id_assoc f))
  exact ⟨_, g, j.hom ≫ pullback.snd .., inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance),
    .of_iso_pullback ⟨by rw [← w, Category.assoc, Category.assoc, pullback.condition]⟩ j w rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Lift
