module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate Matrix

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

namespace Groups.RSys

/-- The comparison assertion. See also `ArithmeticComparison`. -/
structure Comparison (X : Sys K n) : Prop extends X.ArithmeticComparison where
  mhs : X.IsMHS RI.hod
  /-- The Mumford–Tate group is the identity component of the system group. -/
  mt_eq : X.mt RI.hod = zIdentityComponent X.group
  /-- Period closure over K is the torsor under the system group. -/
  generic : X.Generic

/-- Hodge version over qbar. -/
structure HComparison (X : HSys n) : Prop where
  mhs : X.IsMHS id
  group_eq : X.group = X.mt id
  generic : X.Generic

/-- Geometric input: vectors with common rational comparisons
lie in Fil⁰. (Immediate from filtered p-adic comparison.) -/
def FiltrationLemma (X : Sys ⊥ n) : Prop :=
  ∀ v : n → ℂ, IsRationalPoint ℚ v →
    IsRationalPoint ℚ (X.P.val *ᵥ v) →
    (∀ p ι, (X.pp p ι).val *ᵥ v = X.P.val *ᵥ v) →
    v ∈ X.F RI.hod 0

/-- Character input: on a rational line stable at 2, the square of the
Galois character becomes trivial after a twist. -/
def CharacterLemma (X : Sys ⊥ n) (t : Sys ⊥ Unit) : Prop :=
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  ∀ v : n → ℂ, v ≠ 0 → IsRationalPoint ℚ v →
    (∀ σ, (X.rho p σ).val *ᵥ v ∈ (Submodule.span ℂ {v})) →
    ∃ a : ℤ, ∀ σ,
      (((X.tens X).tateTwist t a).rho p σ).val *ᵥ vecTensor v v = vecTensor v v

end Groups.RSys

namespace MumfordTate

/-- Comparison on a geometric class. -/
def ComparisonAll (geo : GeoPred) : Prop :=
  AllSys geo (fun _ _ _ _ _ X => X.Comparison)

namespace G

/-- Basic geometric input: closure, presence of Artin systems, Tate,
weights and polarization. -/
structure Basic (geo : GeoPred) (t : Sys ⊥ Unit) : Prop extends GeoClosed geo where
  artin : ArtinSupply geo
  tate : geo ⊥ t
  tateAction : t.TateAction RI.hod
  etale : AllSys geo (fun _ _ _ _ _ X => X.Etale)
  weights : AllSys geo (fun _ _ _ _ _ X => X.GoodWeights RI.hod)
  polarizable :
    AllSys geo (fun _ _ _ _ _ X => ∀ w : ℤ, X.PureWeight RI.hod w →
      X.Polarizable (.hod weilParam) ((t.base bot_le).linePow (-w)))

end G
end MumfordTate
end OAI.NumberTheory.Transcendence
