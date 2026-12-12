module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup

/-! # The ring structure on projective cohomology
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Betti

open AlgebraicGeometry PSpace

/-- Together with `ProjectiveRanks`, describes the cohomology ring:
any two nonzero classes multiply nontrivially if total degree is in range. -/
def ProjectiveCup : Prop :=
  ∀ {S : Scheme.{0}} (s : S.pt ℂ) {ι : Type} [Finite ι] {i j k : ℤ}
    (e : i+j=k), k < 2*Nat.card ι →
    ∀ {x : cohom ℚ ((rel ι S).pt s) i} {y : cohom ℚ ((rel ι S).pt s) j},
      x ≠ 0 → y ≠ 0 → cupH e x y ≠ 0

end OAI.NumberTheory.Transcendence.Betti
