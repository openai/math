module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Smooth.Field

/-!
# Tangent vectors at complex points vs field derivations

On the locus of a complex point over a subfield, a tangent vector is
exactly a derivation applied to coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open TrivSqZeroExt
open scoped DualNumber
open Function

section Lift

variable {K : Type} [Field K] [Algebra K ℂ]

private theorem smooth (R : Type) [CommRing R] [Algebra R ℂ]
    (h : Injective (algebraMap R ℂ)) : Algebra.FormallySmooth R ℂ := by
  have : IsDomain R := h.isDomain _
  let L := FractionRing R
  let : Algebra L ℂ := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower R L ℂ := .of_algebraMap_eq' (RingHom.ext fun x =>
    (IsFractionRing.lift_algebraMap h _).symm)
  have : Algebra.FormallySmooth R L := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallySmooth L ℂ := by
    obtain ⟨_, _, ht⟩ := exists_isTranscendenceBasis' L ℂ
    have := ht.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable ht.1
  exact .comp R L ℂ

private theorem exists_section {R : Type} [CommRing R]
    (p : R →+* ℂ) (hi : Injective p)
    (q : R →+* ℂ[ε]) (hq : ∀ a, (q a).fst = p a) :
    ∃ f : ℂ →+* ℂ[ε], (∀ a, (f a).fst = a) ∧ ∀ a, f (p a) = q a := by
  let : Algebra R ℂ := p.toAlgebra
  let : Algebra R ℂ[ε] := q.toAlgebra
  have := smooth R hi
  let π : ℂ[ε] →ₐ[R] ℂ :=
    { (fstHom ℂ ℂ ℂ).toRingHom with commutes' := hq }
  have hπ : Surjective π := fun x => ⟨(x,0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R ℂ) π hπ hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ hn, f.commutes⟩

theorem exists_derivation_of_jet {R : Type} [CommRing R] [Algebra K R]
    (p : R →ₐ[K] ℂ) (hi : Injective p)
    (q : R →ₐ[K] ℂ[ε]) (hq : ∀ a, (q a).fst = p a) :
    ∃ D : Derivation K ℂ ℂ, ∀ a, D (p a) = (q a).snd := by
  obtain ⟨f, hfst, hf⟩ := exists_section p.toRingHom hi q.toRingHom hq
  change ∀ a, f (p a) = q a at hf
  have hz (a : K) : f (algebraMap K ℂ a) = algebraMap K ℂ[ε] a := by
    rw [← p.commutes, hf, q.commutes]
  let F : ℂ →ₐ[K] ℂ[ε] := { f with commutes' := hz }
  let D : Derivation K ℂ ℂ :=
    { toFun := fun z => (F z).snd
      map_add' := by intros; simp
      map_smul' := by intros; simp
      map_one_eq_zero' := by simp
      leibniz' := by
        intro x y
        change (f (x * y)).snd = x * (f y).snd + y * (f x).snd
        simp [snd_mul, hfst, mul_comm] }
  exact ⟨D, fun a => congr_arg snd (hf a)⟩

variable {X : Type} [HasSigma X] [Preaffine X] {s : Set X} {x : s}

theorem ZTangent.exists_field_derivation (hi : Injective (rpoint K x)) (v : ZTangent x) :
    ∃ D : Derivation K ℂ ℂ, ∀ a : rcoords K s, D (a.val x) = v.eval a.val := by
  obtain ⟨D, hD⟩ := exists_derivation_of_jet (rpoint K x) hi
    ((v.jet.restrictScalars K).comp (rcoordsMap K s)) (fun _ => rfl)
  refine ⟨D, fun a => (hD a).trans ?_⟩
  exact v.toDual_apply (rcoordsMap K s a)

variable [RationalFrame X]

theorem DefinedOver.exists_tangent (hs : DefinedOver K s) (x : s) (D : Derivation K ℂ ℂ) :
    ∃ v : ZTangent x, ∀ a : rcoords K s, v.eval a.val = D (a.val x) := by
  let φ : ℂ →ₐ[K] ℂ[ε] :=
    { toFun := fun z => (z, D z)
      map_zero' := by rw [map_zero]; rfl
      map_one' := by rw [D.map_one_eq_zero]; rfl
      map_add' := by intros; rw [map_add]; rfl
      map_mul' := by
        intro a b
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
        rfl
      commutes' := by intro; rw [D.map_algebraMap]; rfl }
  let f := φ.comp (rpoint K x)
  have hf : (fstHom ℂ ℂ ℂ).comp (hs.lift f) = point x := by
    refine rcoordsMap_algHom_ext (K := K) fun a => ?_
    rw [AlgHom.comp_apply, hs.lift_rcoordsMap]
    rfl
  obtain ⟨v,hv⟩ := ZTangent.exists_jet_eq _ hf
  refine ⟨v, fun a => (v.toDual_apply (rcoordsMap K s a)).symm.trans ?_⟩
  rw [← v.snd_jet, hv, hs.lift_rcoordsMap]
  rfl

theorem DefinedOver.injective_rpoint_iff (hs : DefinedOver K s) :
    Injective (rpoint K x) ↔ s ⊆ zClosureOver K {x.val} := by
  rw [injective_iff_map_eq_zero, ← Set.image_singleton]
  constructor
  · intro h y hy
    apply (hs.mem_zClosureOver_iff_rcoords (y := ⟨y,hy⟩)).mpr
    intro f hf
    rw [h f (hf x rfl)]
    rfl
  · intro h f hf
    refine Subtype.ext (funext fun y => ?_)
    exact (hs.mem_zClosureOver_iff_rcoords (y := y)).mp (h y.property) f (by simpa using hf)

end Lift

end OAI.NumberTheory.Transcendence.Groups
