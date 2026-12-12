module

public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import OAI.NumberTheory.Transcendence.Eff.Tactic

/-!
# Fields with an effective embedding

For tasks that can use a complex embedding but whose specification
doesn't depend on that choice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

def embedsEff (K : Type) [Field K] [ERep K] : ETask :=
  SOME s : K →+* ℂ, INPUT x, exactC (s x)

/-- Enumerable field equipped with an effective embedding at
algebraic values; `eff_intro K _ _ _ _`. -/
scoped macro "EDRFIELD " Ks:ident+ ", " t:term : term => do
  Ks.foldrM (init := t) fun K t =>
    `(ALL ($K:ident : Type) [Field $K] [ERep $K],
       enumField $K ⟶ₑ embedsEff $K ⟶ₑ $t)

@[effect] lemma embedsEff_intermediate :
    Can (ALL K : IntermediateField ℚ ℂ, embedsEff K) := by
  eff_intro K
  eff_use algebraMap K ℂ
  eff_intro (x, h)
  eff_apply h

@[effect] lemma embedsEff_rat :
    Can ((INPUT x : ℚ, exactC x) ⟶ₑ embedsEff ℚ) := by
  eff_intro h
  eff_use algebraMap ℚ ℂ
  eff_intro x
  rw [eq_ratCast]
  eff

end OAI.NumberTheory.Transcendence.Effective
