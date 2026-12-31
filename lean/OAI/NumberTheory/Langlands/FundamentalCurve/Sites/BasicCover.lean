module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Aff

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable {k : Type} [CommRing k]

/-- Coordinate algebra map of an affine map. -/
abbrev coeff {S T : Aff k} (f : S ⟶ T) := f.unop.hom

/-- Principal open inclusion with given defining equation. -/
def IsPrincipal {S T : Aff k} (f : S ⟶ T) (a : T.unop) : Prop :=
  letI := (coeff f).toRingHom.toAlgebra
  IsLocalization.Away a S.unop

/-- Positive finite free algebra. -/
def PositiveFree {S T : Aff k} (f : S ⟶ T) : Prop :=
  letI := (coeff f).toRingHom.toAlgebra
  ∃ n : ℕ, Nonempty (Module.Basis (Fin (n+1)) T.unop S.unop)

/-- Principal open covering. -/
def PrincipalCover {ι : Type*} {T : Aff k} {S : ι → Aff k}
    (f : ∀ i, S i ⟶ T) : Prop :=
  ∃ a : ι → T.unop, Ideal.span (Set.range a) = ⊤ ∧ ∀ i, IsPrincipal (f i) (a i)

/-- Generators for the vertical topology on affines. -/
def AffBasic {ι : Type*} {T : Aff k} {S : ι → Aff k}
    (f : ∀ i, S i ⟶ T) : Prop :=
  PrincipalCover f ∨ ((Nonempty ι ∧ Subsingleton ι) ∧ ∀ i, PositiveFree (f i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
