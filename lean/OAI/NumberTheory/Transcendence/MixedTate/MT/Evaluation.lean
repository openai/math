module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorIso
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs

/-!
# Evaluation of mixed Tate periods after scalar extension

Captures also injectivity on any subalgebra, including motivic
multiple zeta values. We use the full period ring; in particular,
without needing any condition of being unramified at finite primes.

The comparison coordinates are on all objects (no finite-generation
assumption).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups RSys

/-- Generator predicate from effective mixed Tate motives.
Here we work over K **also for de Rham**, not extending the coefficients. -/
def localGen (K : IntermediateField ℚ ℂ) : Pred K HT :=
  fun {n} _ _ X => ∃ M : DAgm K, M.IsMT ∧
    ∃ r : M.stripped.Frames (algebraMap K ℂ) 0 n, X = r.hsys.dual.restrict K id

/-- Model for mixed Tate motives over K with de Rham over K. -/
abbrev localMT (K : IntermediateField ℚ ℂ) : Pred K HT := (localGen K).Generate

lemma closed_localMT (K : IntermediateField ℚ ℂ) : (localMT K).TensorClosed :=
  (localGen K).tensorClosed_generate

abbrev inQbar {K : IntermediateField ℚ ℂ} (h : K ≤ qbar) : Algebra K qbar :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

def evalOver {K : IntermediateField ℚ ℂ} (h : K ≤ qbar) (A : Subalgebra K ℂ) :
    letI := inQbar h; TensorProduct K qbar A →ₐ[K] ℂ :=
  letI := inQbar h
  have : IsScalarTower K qbar ℂ := .of_algebraMap_eq (fun _ => rfl)
  Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K qbar ℂ) A.val (fun _ _ => .all ..)

/-- Period map injectivity for mixed Tate motives. -/
def Evaluation.{v} : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (h : K ≤ qbar),
  -- Multiple zeta values have motivic lifts.
  Hoffman.mzvAlgebra K ≤ (localMT K).periodRing ∧
  ∀ (p : Pred K HT), p.TensorClosed → p ≤ localMT K →
  -- The period ring in ℂ is the coordinate ring of the torsor,
  -- with the actual comparison point given by inclusion.
  (∃ u : p.ComparisonIso p.periodRing,
    u.post p.periodRing.val = p.comparisonIso ∧
    ∀ (R : Type v) [CommRing R] [Algebra ℚ R] [Algebra K R],
      Function.Bijective (fun f : p.periodRing →ₐ[K] R => u.post f)) ∧
  -- Even after extending scalars, evaluation is injective.
  ∀ A : Subalgebra K ℂ, A ≤ p.periodRing → Function.Injective (evalOver h A)

end OAI.NumberTheory.Transcendence.MixedTate.MT
