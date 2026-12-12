module

public import OAI.NumberTheory.Transcendence.Deep.Et.Strict
import Mathlib.RingTheory.Etale.Field

/-!
# Lifting algebraic extensions to strictly henselian rings

A homomorphism into the residue field lifts uniquely on each finite separable
subextension. These lifts agree on overlaps and hence give a homomorphism
on the full separable extension.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped IntermediateField

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

variable {A K L : Type} [Field A] [Field K] [Algebra A K]
  [CommRing L] [StrictHenselian L] [Algebra A L]

private theorem existsUnique_residue_lift [FiniteDimensional A K] [Algebra.IsSeparable A K]
    (e : K →ₐ[A] ResidueField L) :
    ∃! g : K →ₐ[A] L, ∀ x, residue L (g x) = e x := by
  let : Algebra.FormallyEtale A K := Algebra.FormallyEtale.of_isSeparable A K
  let : Algebra.FinitePresentation A K :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let : Algebra.Etale A K := {}
  obtain ⟨g, hg⟩ := Hensel.smooth_lift e
  refine ⟨g, hg, fun f hf => ?_⟩
  let s := Sp.map (algebraMap A K)
  have : AlgebraicGeometry.Etale s :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hfg : Sp.map f.toRingHom = Sp.map g.toRingHom := by
    refine (isStrictCenter_closedPoint L).hom_ext s ?_ (Sp.map (residue L))
      ⟨default, spMap_field_closed _ _⟩ ?_
    · change Sp.map f.toRingHom ≫ Sp.map (algebraMap A K) =
          Sp.map g.toRingHom ≫ Sp.map (algebraMap A K)
      simp only [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext fun a => (f.commutes a).trans (g.commutes a).symm)
    · simp only [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext fun x => (hf x).trans (hg x).symm)
  exact AlgHom.coe_ringHom_injective (spMap_inj hfg)

/-- An embedding of a separable extension into the residue field of a strictly
henselian algebra lifts to the algebra. -/
public theorem exists_residue_lift [Algebra.IsSeparable A K] (e : K →ₐ[A] ResidueField L) :
    ∃ g : K →ₐ[A] L, ∀ x, residue L (g x) = e x := by
  have h : ∀ F : IntermediateField A K, FiniteDimensional A F →
      ∃! g : F →ₐ[A] L, ∀ x, residue L (g x) = e (x : K) := by
    intro F hF
    have : Algebra.IsSeparable A F := ⟨fun x => IsSeparable.of_algHom A F.val
      (Algebra.IsSeparable.isSeparable A (x : K))⟩
    exact existsUnique_residue_lift (e.comp F.val)
  choose g hg hg_unique using h
  have hfg : ∀ (F G : IntermediateField A K) (hF : FiniteDimensional A F)
      (hG : FiniteDimensional A G) (hFG : F ≤ G) (a : F),
      g G hG (IntermediateField.inclusion hFG a) = g F hF a := by
    intro F G hF hG hFG a
    exact DFunLike.congr_fun (hg_unique F hF
      ((g G hG).comp (IntermediateField.inclusion hFG)) fun x =>
        hg G hG (IntermediateField.inclusion hFG x)) a
  let hsimple (x : K) : FiniteDimensional A A⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsSeparable.isIntegral A x)
  let val (x : K) := g A⟮x⟯ (hsimple x) (IntermediateField.AdjoinSimple.gen A x)
  have eval_in (F : IntermediateField A K) (hF : FiniteDimensional A F) (x : F) :
      val (x : K) = g F hF x := by
    have hle : A⟮(x : K)⟯ ≤ F := IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr x.property)
    exact (hfg _ F (hsimple (x : K)) hF hle (IntermediateField.AdjoinSimple.gen A (x : K))).symm
  refine ⟨{ toFun := val
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ }, ?_⟩
  · change val ((1 : A⟮(1 : K)⟯) : K) = 1
    rw [eval_in _ (hsimple 1), map_one]
  · intro x y
    let F := A⟮x, y⟯
    have hF : FiniteDimensional A F := IntermediateField.finiteDimensional_adjoin
      (fun a _ => Algebra.IsSeparable.isIntegral A a)
    let x' : F := ⟨x, IntermediateField.subset_adjoin A {x, y} (by simp)⟩
    let y' : F := ⟨y, IntermediateField.subset_adjoin A {x, y} (by simp)⟩
    change val ((x' * y' : F) : K) = val (x' : K) * val (y' : K)
    simp only [eval_in F hF, map_mul]
  · change val ((0 : A⟮(0 : K)⟯) : K) = 0
    rw [eval_in _ (hsimple 0), map_zero]
  · intro x y
    let F := A⟮x, y⟯
    have hF : FiniteDimensional A F := IntermediateField.finiteDimensional_adjoin
      (fun a _ => Algebra.IsSeparable.isIntegral A a)
    let x' : F := ⟨x, IntermediateField.subset_adjoin A {x, y} (by simp)⟩
    let y' : F := ⟨y, IntermediateField.subset_adjoin A {x, y} (by simp)⟩
    change val ((x' + y' : F) : K) = val (x' : K) + val (y' : K)
    simp only [eval_in F hF, map_add]
  · intro a
    change val ((algebraMap A A⟮(0 : K)⟯ a : A⟮(0 : K)⟯) : K) = _
    rw [eval_in A⟮(0 : K)⟯ (hsimple 0), AlgHom.commutes]
  · intro x
    exact hg A⟮x⟯ (hsimple x) (IntermediateField.AdjoinSimple.gen A x)

/-- An algebraic extension of the rationals embeds into every strictly
henselian rational algebra. -/
public theorem exists_algHom_of_strictHenselian [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    [Algebra ℚ L] : Nonempty (K →ₐ[ℚ] L) :=
  (exists_residue_lift (IsSepClosed.lift : K →ₐ[ℚ] ResidueField L)).nonempty

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
