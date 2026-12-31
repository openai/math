module

public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Unramified.Finite
public import OAI.NumberTheory.Langlands.AG.ZMT

/-!
# A finite model for a generically étale chart

Local ZMT, then enlarge by multiples of generators so it still sees
all generic sheets (even ones outside the local isomorphism).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

namespace Envelope
open Function Algebra.TensorProduct
open scoped TensorProduct nonZeroDivisors

variable {k : Type} [Field k]
variable {A B : CommAlgCat.{0} k} [Algebra A B] [IsScalarTower k A B]
variable {K L : Type} [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]

/-- The algebra map of a scalar tower. -/
abbrev base (A B : CommAlgCat.{0} k) [Algebra A B] [IsScalarTower k A B] : A ⟶ B :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)

abbrev incl (C : Subalgebra A B) : CommAlgCat.of k C ⟶ B :=
  CommAlgCat.ofHom (C.val.restrictScalars k)

/-- A subalgebra that still detects maps out of the generic algebra. -/
def Spans (K : Type) [Field K] [Algebra K L]
    (e : B →ₐ[A] L) (C : Subalgebra A B) : Prop :=
  ∀ {Ω : Type} [Field Ω] [Algebra K Ω] (u v : L →ₐ[K] Ω),
    (∀ c ∈ C, u (e c) = v (e c)) → u = v

private lemma interpolate
    [Algebra.FiniteType A B] [Module.Finite K L]
    (e : B →ₐ[A] L) (he : Injective e) (sp : Spans K e ⊤)
    (x : (Spec B).Pt) (thin : ThinAt (Spec.map (base A B)) x) :
    ∃ C : Subalgebra A B, Module.Finite A C ∧ Spans K e C ∧
      ∃ w : C, Clears (incl C) w ∧ (w : B) ∉ (ptSpec B x).asIdeal := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  have mul (b : s) : ∃ d : A⁰, IsIntegral A ((d : A) • (b : B)) := by
    obtain ⟨d, hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization A⁰ (e b)
      (Algebra.IsIntegral.isIntegral (R := K) _)
    exact ⟨d, (isIntegral_algHom_iff e he).mp (by rw [map_smul]; exact hd)⟩
  choose d hd using mul
  let t := Set.range fun b => (d b : A) • (b : B)
  obtain ⟨C, g, i, w, fac, fg, cl, hw⟩ :=
    thin.zmt (RingHom.finiteType_algebraMap.mpr inferInstance)
  let := g.hom.toRingHom.toAlgebra
  let := i.hom.toRingHom.toAlgebra
  have : IsScalarTower A C B := .of_algebraMap_eq fun a =>
    congrArg (·.hom a) fac.symm
  have : Module.Finite A C := fg
  let D := Algebra.adjoin C t
  have : Module.Finite C D := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (by rintro _ ⟨b, rfl⟩; exact (hd b).tower_top)
  refine ⟨D.restrictScalars A, (show Module.Finite A D from .trans C _),
    ?_, algebraMap C D w, ⟨Subtype.val_injective, fun b => ?_⟩, hw⟩
  · intro Ω _ _ u v eq
    refine sp u v fun b hb' => ?_
    clear hb'
    have hb : b ∈ Algebra.adjoin A (s : Set B) := by rw [hs]; trivial
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      have z := eq _ (show _ ∈ D from Algebra.subset_adjoin (show _ ∈ t from ⟨⟨b, hb⟩, rfl⟩))
      dsimp only at z
      rw [Algebra.smul_def, map_mul, e.commutes, IsScalarTower.algebraMap_apply A K L,
        map_mul, map_mul, u.commutes, v.commutes] at z
      exact (((IsLocalization.map_units K _).map (algebraMap K Ω)).mul_right_inj).mp z
    | algebraMap a =>
      rw [e.commutes, IsScalarTower.algebraMap_apply A K L, u.commutes, v.commutes]
    | add _ _ _ _ ih jh => simp only [map_add, ih, jh]
    | mul _ _ _ _ ih jh => simp only [map_mul, ih, jh]
  · obtain ⟨c, n, g⟩ := cl.clears b
    exact ⟨algebraMap C D c, n, g⟩

lemma envelope
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra.FiniteType A B]
    (r : B) (inj : Injective (toAway r).hom)
    (et : (base A B ≫ toAway r).hom.toRingHom.Etale)
    (x : (Spec B).Pt) (thin : ThinAt (Spec.map (base A B)) x) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra A L) (_ : Algebra K L),
      IsScalarTower A K L ∧ Algebra.Etale K L ∧ Module.Finite K L ∧
      ∃ e : B →ₐ[A] L, Injective e ∧
        ∃ C : Subalgebra A B, Module.Finite A C ∧ Spans K e C ∧
          ∃ w : C, Clears (incl C) w ∧ (w : B) ∉ (ptSpec B x).asIdeal := by
  let D := Localization.Away r
  have : Algebra.Etale A D := RingHom.etale_algebraMap.mp (by
    rw [IsScalarTower.algebraMap_eq A B D]
    exact et)
  let L := K ⊗[A] D
  have : Algebra.Etale K L := inferInstanceAs (Algebra.Etale K (_ ⊗[_] _))
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  let e : B →ₐ[A] L := includeRight.comp (IsScalarTower.toAlgHom A B D)
  have he : Injective e :=
    (includeRight_injective (IsFractionRing.injective A K)).comp inj
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, he, interpolate e he ?_ x thin⟩
  intro Ω _ _ u v eq
  suffices u.toRingHom = v.toRingHom from AlgHom.ext (RingHom.congr_fun this)
  refine ringHom_ext (RingHom.ext fun a => (u.commutes a).trans (v.commutes a).symm)
    (IsLocalization.ringHom_ext (.powers r) (RingHom.ext fun b => eq b trivial))

end Envelope
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
