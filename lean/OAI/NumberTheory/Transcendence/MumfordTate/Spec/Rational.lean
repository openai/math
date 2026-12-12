module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FChart
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Field
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.General
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Reduction to rational function fields
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

variable {r : ℕ}

def point (s : FracPol r →+* ℂ) (i : Fin r) :=
  s (algebraMap (MvPolynomial (Fin r) ℚ) _ (MvPolynomial.X i))

lemma point_gener (c : Chart r) (s : FracPol r →+* ℂ) : (c.gener s).val = point s :=
  funext (c.gener_val s)

/-- Rational procedure gives both universal claims and equality
when our point lies in a set with algebraically thin complement. -/
class RationalCase : Prop where
  proc (r : ℕ) :
    ∃ p : (Fin r → ℂ) → Prop, Most p ∧ ∀ s : FracPol r →+* ℂ, AllBounds s (p (point s))

variable {K : Type} [Field K] [CharZero K]


variable [Algebra.EssFiniteType ℚ K]

lemma frac_finite {x : Fin r → K} (hx : TBasis x) :
    ∃ _ : Algebra (FracPol r) K, Module.Finite (FracPol r) K ∧
      ∀ i, algebraMap (FracPol r) K
        (algebraMap (MvPolynomial (Fin r) ℚ) _ (MvPolynomial.X i)) = x i := by
  have inj : Function.Injective (MvPolynomial.aeval (R := ℚ) x) := hx.1
  let f : FracPol r →ₐ[ℚ] K := IsFractionRing.liftAlgHom inj
  have eq : f.fieldRange = IntermediateField.adjoin ℚ (Set.range x) :=
    IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq inj (MvPolynomial.aeval_range _)
  let := f.toRingHom.toAlgebra
  have : Algebra.EssFiniteType (FracPol r) K := .of_comp ℚ _ _
  let := f.equivFieldRange.symm.toRingHom.toAlgebra
  have : IsScalarTower f.fieldRange (FracPol r) K := .of_algebraMap_eq fun y =>
    congrArg Subtype.val (f.equivFieldRange.apply_symm_apply y).symm
  have : Algebra.IsAlgebraic f.fieldRange K := eq.symm ▸ hx.isAlgebraic_field
  have : Algebra.IsAlgebraic (FracPol r) K := ⟨fun _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ↥f.fieldRange) _).tower_top _⟩
  refine ⟨inferInstance, Algebra.finite_of_essFiniteType_of_isAlgebraic, fun i => ?_⟩
  change f _ = _
  simp [f]

open Groups

variable [Basics] [RationalCase]

private lemma bounds (x : Fin r → K) (hx : TBasis x) :
    ∃ p, Most p ∧ ∀ s : K →+* ℂ, AllBounds s (p (s ∘ x)) := by
  obtain ⟨_, _, he⟩ := frac_finite hx
  obtain ⟨p, hp, h⟩ := RationalCase.proc r
  refine ⟨p, hp, fun s => ?_⟩
  let t := s.comp (algebraMap (FracPol r) K)
  rw [← show point t = s ∘ x from funext fun i => congrArg s (he i)]
  intro _ _ _ X
  exact AllBounds.finite (s := t) (t := s) rfl (h t) X

theorem Specialization.assemblyStep [StructureTheory] : Specialization where
  frames := inferInstance
  assertions K := {
    manyEmbeddings := manyEmbeddings
    restriction := fun _ _ _ _ _ => restriction
    exactAt := by intros; apply exactAt <;> assumption
    valid := by
      intro s n _ _ X h
      obtain ⟨_, _, hx⟩ := tbasis_exists K
      obtain ⟨_, -, hb⟩ := bounds _ hx
      have hX := hb s X h
      exact ⟨generatedMhs h, generatedReadable h, hX.red.semisimple,
        hX.red.semisimple.absolute, hX.contained⟩
    compared := by
      intro _ x hx
      obtain ⟨_, ⟨E, hc, h0, hp⟩, hb⟩ := bounds x hx
      exact ⟨E, hc, h0, fun s hs _ _ _ X h => (hb s X h).compared (hp _ hs)⟩
  }

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
