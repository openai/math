module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Drive

/-!
# Keep policies and rerun books across changes of velocity

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {H : Head P}

/-- Keep one policy, except speed-dependent choice of layout. -/
abbrev Policy.drive (q : Policy H) (w : S.clock.Panel → ℝ)
    (L : Layout (P.drive w)) : Policy (H.drive w) :=
  ⟨L,q.j,q.τ,q.lounge,q.mark,q.stamp,q.a,q.A⟩

/-- The very same spindle (and associated geometry) at another speed. -/
abbrev Book.drive (e : Book H) (w : S.clock.Panel → ℝ) : Book (H.drive w) :=
  ⟨e.n,e.d,e.wing⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
