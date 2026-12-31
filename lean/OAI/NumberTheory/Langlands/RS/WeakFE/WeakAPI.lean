module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.RS.Gamma
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import OAI.NumberTheory.Langlands.Place.WithInfinite

/-!
# Weak functional equation

With the exceptional places omitted and gamma factors inserted.
This is the equation used to derive temperedness before having a
comparison of local L-factors.
-/

@[expose] public section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.RS

open Extensions

class WeakFE (F : Type) [Field F] [NumberField F] : Prop where
  eqn {n m : ℕ} [NeZero n] [NeZero m] (π : UCusp F n) (τ : UCusp F m)
    (S : Finset (FinPlace F))
    (hs : ∀ v ∉ S, (π.loc (.finite v)).Spherical ∧
      (τ.loc (.finite v)).Spherical ∧ (stdCharacter (Place.finite v).Comp).conductor = 0)
    (D E : EulerData F)
    (hd : ∀ v ∉ S, D.roots v =
      (π.loc (.finite v)).satake.tensor (τ.loc (.finite v)).satake)
    (he : ∀ v ∉ S, E.roots v = (D.roots v).map conj) :
    D.HasContinuation ∧ E.HasContinuation ∧
      (D.omit S).L = (E.omit S).L.reflect 1 *
        ∏ v ∈ Place.withInfinite S, pairGamma (π.loc v) (τ.loc v)

end OAI.NumberTheory.Langlands.RS
