module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Mark
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Torsion.Realize

/-!
# Measurement interface

Statement pattern for the form of measured-space existence we will use
(paper 1 §M). In place of measuring certain specified representations
directly, we find target geometric spaces as subquotients, up to a Tate twist,
of **some** measured geometric space. Space, core, levels and actual
realizations are simultaneous here. The argument in §F will be adapted to
this variant too.

Additional compatibility needed at particular stations is isolated
as a predicate `extra`. Principally: E and D need no additional hypotheses
here; F needs the extension gauges for large primes; B needs the family
period package at a fixed prime `p`. Effectivity uses a different version.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Filter

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- A system matches a core and integral Galois action; levels exist. -/
structure Realizes (X : Sys ⊥ T) (C : L.Core T F) (ρ : GQ →* GL T ZHat) : Prop where
  period : X.P = C.P
  rho (ℓ : Nat.Primes) (σ : GK ⊥) : X.rho ℓ σ = realize ρ ℓ σ
  continuous : Continuous ρ
  levels : L.AllLevels C ρ

/-- Additional measurement condition, as needed by a particular station. -/
abbrev Append :=
  Nat.Primes → ∀ ⦃T F : Type⦄ [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F],
    Sys ⊥ T → L.Core T F → (GQ →* GL T ZHat) → Prop

/-- No additional condition. -/
def trivialAppend : Append := fun _ _ _ _ _ _ _ _ _ _ => True

/-- Measurement exists for every target Y, every requested prime p, every
sufficiently large twist. Intended t is Tate (+1). -/
def Measures (geo : GeoPred) (t : Sys ⊥ Unit) (extra : Append) : Prop :=
  ∀ (p : Nat.Primes) ⦃n : Type⦄ [DecidableEq n] [Fintype n] (Y : Sys ⊥ n), geo ⊥ Y →
    ∀ᶠ d : ℕ in atTop,
      ∃ (T F : Type) (_ : Fintype T) (_ : DecidableEq T) (_ : Fintype F) (_ : DecidableEq F)
        (X : Sys ⊥ T) (C : L.Core T F) (ρ : GQ →* GL T ZHat),
        geo ⊥ X ∧ Realizes X C ρ ∧ extra p X C ρ ∧ (Y.tateTwist t d).Subquotient X

theorem Measures.mono {geo : GeoPred} {t : Sys ⊥ Unit} {a b : Append}
    (h : Measures geo t a)
    (le : ∀ (p : Nat.Primes) ⦃T F : Type⦄ [Fintype T] [DecidableEq T]
        [Fintype F] [DecidableEq F] (X : Sys ⊥ T) (C : L.Core T F) (ρ : GQ →* GL T ZHat),
      geo ⊥ X → Realizes X C ρ → a p X C ρ → b p X C ρ) :
    Measures geo t b := by
  intro p n _ _ Y hY
  apply (h p Y hY).mono
  rintro d ⟨T, F, t1, t2, f1, f2, X, C, ρ, g, r, e, q⟩
  exact ⟨T, F, t1, t2, f1, f2, X, C, ρ, g, r, le p X C ρ g r e, q⟩

theorem Measures.trivial {geo : GeoPred} {t : Sys ⊥ Unit} {a : Append}
    (h : Measures geo t a) : Measures geo t trivialAppend :=
  h.mono (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => True.intro)

end OAI.NumberTheory.Transcendence.MumfordTate.M
