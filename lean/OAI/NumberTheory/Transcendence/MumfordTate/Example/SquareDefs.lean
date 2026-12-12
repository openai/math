module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs

/-!
# The two comparison points

Specifications for the example in the introduction of paper 1
about `Spec ℚ(√2)`.

As in the manuscript the closure loci and component group are
considered on complex points; the rational common monodromy group
is identified by giving this finite group (and explicit matrices).
We index frames by embeddings. For one comparison, the rows of
its inverse are the two embeddings applied to a basis; the other
comparison exchanges the rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

namespace Square

open AlgebraicGeometry Cell Groups Module Matrix

variable (k : Type) [Field k] [NumberField k]

variable {k}

abbrev PointFrame := (artin k).Frames (algebraMap ℚ ℂ) 0 (k →+* ℂ)

variable [DecidableEq (k →+* ℂ)]

/-- Monodromy in that Betti basis, transported to matrices over ℂ. -/
def monodromy (r : PointFrame (k := k)) (p : Nat.Primes) (g : GK ⊥) :
    GL (k →+* ℂ) ℂ :=
  GeneralLinearGroup.map (Arith.Local.stdEmb p) ((artin k).etTrans p g.val r.b r.b)

/-- Exhibiting the two comparison points. -/
structure Picture
    (r : PointFrame (k := k)) (d : Basis (k →+* ℂ) ℚ k)
    (u : GL (k →+* ℂ) ℂ) (G : Subgroup (GL (k →+* ℂ) ℂ)) : Prop where
  embeddings : ∃ a b : k →+* ℂ, a ≠ b ∧ ∀ s, s = a ∨ s = b
  betti : r.b = artinBBasis k (Sp.pt (algebraMap ℚ ℂ)) ℚ
  deRham (j) : (artinPt k).pullD 0 (r.d j) = unitD k (d j)
  rows (s j) : r.period⁻¹ s j = s (d j)
  exchange (s j) : u s j = if s = j then 0 else 1
  square : u * u = 1
  distinct : r.period ≠ r.period * u
  conjugate : ∃ σ : GalC, twist σ r.period = r.period * u
  rational_locus :
    zClosureOver (⊥ : IntermediateField ℚ ℂ) {r.period} = {r.period, r.period * u}
  geometric_locus : zClosureOver qbar {r.period} = {r.period}
  component : zIdentityComponent G = ⊥
  group : (G : Set _) = {1, u}
  closure (p) : zClosure (Set.range (monodromy r p)) = (G : Set _)

variable (k)

def Result : Prop :=
  ∃ r : PointFrame (k := k), ∃ d u G, Picture r d u G

/-- ℚ(√2). -/
def field : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.sqrt 2}

open Classical in
def Statement : Prop := ∃ _ : NumberField field, Result field

end Square

end OAI.NumberTheory.Transcendence.MumfordTate.Example
