module

public import OAI.NumberTheory.Langlands.LatticeModifications.JogCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Jog

/-!
# Jog API on poses

The relation `Hashes` gives equal trajectories' songs, in the sense of
`Terrain.Coincide`; it covers both sides, including on tiers with only one
step of loss. This file has **no anchoring** hypotheses or conclusions.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Supply

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {v w : ℕ → S.QuakeShape}

structure Path (f : Face) (t : Terrain l v) (u : Terrain l w) (J : ℕ → S.Jog)
    (Z : Finset ℕ) : Prop where
  src : Terrain.Fits f t
  tgt : Terrain.Fits f u
  slots : Z ⊆ f.slots
  runs (j) : j ∈ Z → (J j).Runs f t u j

structure Covers (f : Face) (t : Terrain l v) (u : Terrain l w) (J : ℕ → S.Jog)
    (Z : Finset ℕ) : Prop where
  echo {x : t.venue.Pose Z} {y : u.venue.Pose Z} :
    Terrain.Hashes J x y → t.Coincide u f x y
  forward (x : t.venue.Pose Z) : ∃ y : u.venue.Pose Z, Terrain.Hashes J x y ∧
    ∀ n, x.Tier n → y.Tier (n+1)
  backward (y : u.venue.Pose Z) : ∃ x : t.venue.Pose Z, Terrain.Hashes J x y ∧
    ∀ n, y.Tier n → x.Tier (n+1)

end

class JogKit : Prop where
  covers {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {v w : ℕ → S.QuakeShape}
    {f : Face} {t : Terrain l v} {u : Terrain l w} {J Z} :
    Path f t u J Z → Covers f t u J Z

end OAI.NumberTheory.Langlands.LatticeModifications.Author
