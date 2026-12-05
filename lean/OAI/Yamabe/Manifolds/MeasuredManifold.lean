module
public import OAI.Yamabe.Manifolds.Model
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace OAI

@[expose] public section

/-!
Commands generating section variables for the most common manifold
assumptions. `venue X E` assumes the type `E` already has the real
normed space instances, and adds the implicit venue `X` with that model.
`venues X E` adds both. It assumes finite-dimensionality too. By
default these commands create types in universe zero; to specify other
universes write `venue.{u}` or `venues.{u,v}`. By default they assume
smooth; to specify a lower regularity use e.g. `venue X E (n := 1)`.

`MeasuredManifold E` bundles the data, e.g. for use when a construction *produces*
a venue. For lemmas prefer the unbundled style `venue` so they apply
also to arbitrary types satisfying the assumptions. Link by `MeasuredManifold.of`.

Note that in `venues X E`, if a lemma statement does not mention the
model type `E`, you may have to `include E` to have it in scope in the
proof.
-/

noncomputable section

open TopologicalSpace

namespace Yamabe.Manifolds

universe u v

-- Don't reuse `venue` both as a sub-command and command, to keep
-- parser simple. Generate `variable` directly in both macros.
syntax "venue" (noWs ".{" level "}")? ppSpace ident ppSpace term:max
    (ppSpace "(" &"n" " := " term ")")? : command

open Lean in
macro_rules
| `(venue $[.{$u }]? $X $E $[(n := $n)]?) => do
  let u ← match u with
    | none => `(level|0)
    | some u => pure u
  let n ← match n with
    | none => `(⊤)
    | some n => pure n
  `(variable {$X : Type $u}
      [TopologicalSpace $X] [Space $X] [Model $X $E]
      [MeasurableSpace $X] [T2Space $X] [SecondCountableTopology $X]
      [LocallyCompactSpace $X] [BorelSpace $X] [Unparameterized $X] [RegularModel $X $n])

syntax "venues" (noWs ".{" level ", " level "}")? ppSpace ident ppSpace ident
    (ppSpace "(" &"n" " := " term ")")? : command

open Lean in
macro_rules
| `(venues $[.{$u , $v}]? $X $E $[(n := $n)]?) => do
  let u ← match u with
    | none => `(level|0)
    | some u => pure u
  let v ← match v with
    | none => `(level|0)
    | some v => pure v
  let n ← match n with
    | none => `(⊤)
    | some n => pure n
  `(variable {$X : Type $u} {$E : Type $v}
      [NormedAddCommGroup $E] [NormedSpace ℝ $E] [FiniteDimensional ℝ $E]
      [TopologicalSpace $X] [Space $X] [Model $X $E]
      [MeasurableSpace $X] [T2Space $X] [SecondCountableTopology $X]
      [LocallyCompactSpace $X] [BorelSpace $X] [Unparameterized $X] [RegularModel $X $n])

/-- Bundled smooth venue. -/
structure MeasuredManifold (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  carrier : Type u
  [instTopology : TopologicalSpace carrier]
  [instSpace : Space carrier]
  [instModel : Model carrier E]
  [instMeas : MeasurableSpace carrier]
  [instT2 : T2Space carrier]
  [instSecond : SecondCountableTopology carrier]
  [instLocallyCompact : LocallyCompactSpace carrier]
  [instBorel : BorelSpace carrier]
  [instPlain : Unparameterized carrier]
  [instReg : RegularModel carrier ⊤]

namespace MeasuredManifold

attribute [instance] instTopology instSpace instModel instMeas
  instT2 instSecond instLocallyCompact instBorel instPlain instReg

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : CoeSort (MeasuredManifold.{u,v} E) (Type u) where
  coe := carrier

venue.{u} X E
variable (X)

abbrev of : MeasuredManifold E where
  carrier := X

end MeasuredManifold

end Yamabe.Manifolds

end

end

end OAI
