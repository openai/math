module

public import OAI.NumberTheory.Transcendence.Groups.MatrixField
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
public import OAI.NumberTheory.Transcendence.Arith.Scale.Defs

/-!
# The character obstruction property

We name here a property `CharObstruction G p` of an algebraic group (`G` defined
over the algebraic numbers) and a point `p` of it. These are exactly assertions
(1) and (2) of P4 (exponential independence) thm:main, without specifying where
`G` and `p` come from.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Groups Arith

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The character obstruction at a given scale and coefficient field.

`ι` embeds the constants into the sequence field of P4, with identity giving the
ordinary exact-relation variant. -/
structure CharObstructionAt
    (G : Subgroup (GL n ℂ)) (p : G)
    (ι : ℂ →ₐ[qbar] ℂ) (K : IntermediateField qbar ℂ) : Prop where
  /-- (1) Genericity: the locus over K is the whole group. -/
  generic : zClosureOver K {GeneralLinearGroup.map ι.toRingHom p.val} = (G : Set (GL n ℂ))
  /-- (2) Only powers of character values can explain a relation. -/
  obstruction (β : qbar)
    (H : IsAlgebraic ↥(K ⊔ (matrixField qbar p.val).map ι) (ι (Complex.exp β))) :
    ∃ (a : ℕ), 0 < a ∧ ∃ (χ : G →* ℂˣ), Regular χ ∧ RationalOn qbar χ ∧
      IsAlgebraic K (ι ((Complex.exp β)^a / (χ p : ℂ)))

/-- The assertion at all scales and fields in P4 thm:main. -/
def CharObstruction (G : Subgroup (GL n ℂ)) (p : G) : Prop :=
  ∀ (σ : Scale) (K : IntermediateField qbar ℂ), K ≤ σ.S →
    CharObstructionAt G p σ.ι K

/-- We often work on a comparison torsor rather than a group.
`P` on the torsor gives `p` in the group after choosing any algebraic base point,
i.e. `p` such that `P * p⁻¹` has algebraic entries. -/
def TorsorCharObstruction (G : Subgroup (GL n ℂ)) (P : GL n ℂ) : Prop :=
  ∀ (p : G), IsRationalPoint qbar (P * p.val⁻¹) → CharObstruction G p

end OAI.NumberTheory.Transcendence.Exponential
