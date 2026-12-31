module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.NumberTheory.Langlands.Rack.Defs

/-!
# Joint Jensen families on a curve

Paper 1, calculus:primitives, calculus:jensen.
Here curve means (an open subset of) the Berkovich line.
See also smooth curve applications via charts.

`Jensen.On S U g` is similar to `Rack.Joint` with harmonicity and
weak subharmonicity in place of mean (in)equalities.
The intended domain parameter `U` is an open set.
The primitive sample tests *produce* joint families, with
all fixed testers available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Jensen
open Rack BLine Filter

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Regularity for metric point families: classical continuity and
metric bounds locally in the Berkovich topology. -/
structure RegOn {X : Type*} [MetricSpace X] [Zero X]
    (U : Set (BLine K)) (x : K → X) : Prop where
  cont (z) : pt z ∈ U → ContinuousAt x z
  bounded (p) : p ∈ U → ∃ M, ∀ᶠ z in p.cn, dist (x z) 0 ≤ M

variable {C : Ac} [Tensor C] [Rows C]

/-- As in `Rack.In`, test expressions with allowed shifts (harmonic germs,
or any shift criterion `H` here). -/
abbrev Expr (S : LMS C) {Ω : Type*} (H : (Ω → ℝ) → Prop) (g : Gens S Ω)
    {A} (x : Ω → S A) : Prop := Rack.Word H S g x

/-- Joint Jensen families on the open set `U`. -/
structure On (S : LMS C) (U : Set (BLine K)) (g : Gens S K) : Prop where
  reg {A} {x} : x ∈ g A → RegOn U x
  rank {A} {x} : x ∈ g A → HarmOn U (fun z ↦ rk (x z))
  test {p} (hp : p ∈ U) {A} {x} (hx : Expr S (HarmAt p) g x) (y : S A) :
    WPSHAt p (fun z ↦ gap (x z) y)

end OAI.NumberTheory.Langlands.Jensen
