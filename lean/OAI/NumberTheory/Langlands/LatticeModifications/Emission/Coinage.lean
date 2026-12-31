module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootRecord

/-!
# Comparing station preparations

A `Year` fixes the raw environment: coefficient bench with lamp, roles,
and prescription of grading at every record.

For comparison with a family of other years, a `Coinage` assigns
a foot to each suitable pair of preparations. `Authority` says
that it can issue fractions for every arrow, and `Coherent` says that
when the given preparations are themselves enlarged, existing fractions
carry over for the relevant token inventory.

All done before considering the decks, palettes, stations' validity,
studios or prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter
open scoped Ac

/-- Coefficient environment. First seven fields form a scenery.
Lamp will at least specify the basic eye at which we compare coefficients. -/
structure Year (K : Ac.{0}) [Tensor K] (S : Script) where
  bench : Bench
  gear : S.Record → Graded bench.N Grade
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  regionSeed : bench.S.Region
  regionTest : bench.S.Region
  stampAux : ℚ → bench.N
  lamp : Lamp bench
  wires : TFun K bench.N

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Script} {T : Theme I}

abbrev Years (K : Ac.{0}) [Tensor K] (T : Theme I) :=
  ∀ i, Year K (T i)

@[instance_reducible]
def Year.rod (x : Year K S) (m : S.Record) : Rod K Grade :=
  ⟨x.bench,x.lamp.H,x.lamp.eye,x.wires,x.gear m⟩

def Year.rank (x : Year K S) (a : K) : ℝ :=
  x.bench.rank (x.wires a)

abbrev Years.rod (x : Years K T) (m : T.Records) (i) := (x i).rod (m i)

/-- Roles extend. Any prescribed positive rational rank is available on
both sides (eventually) on a single global wire. -/
structure Year.Changes (x : Year K S) (U : UFrame I) (y : Years K T) : Prop where
  seed : ∀ᶠ i in U.f, x.rolesSeed ⊆ (y i).rolesSeed
  test : ∀ᶠ i in U.f, x.rolesTest ⊆ (y i).rolesTest
  coins (q : ℚ) : 0 < q → ∃ a : K, x.rank a = q ∧ ∀ᶠ i in U.f, (y i).rank a = q

variable [Serre.Available.{0}]

structure Coinage (x : Year K S) (U : UFrame I) (y : Years K T) where
  accepts : S.Record → T.Records → Prop
  foot (m n) : accepts m n → Foot (x.rod m) U (y.rod n)

instance (x : Year K S) (U : UFrame I) (y : Years K T) :
    Inhabited (Coinage x U y) :=
  ⟨⟨fun _ _ => False, fun _ _ h => h.elim⟩⟩

namespace Coinage

variable {x : Year K S} {U : UFrame I} {y : Years K T}

def Authority (c : Coinage x U y) : Prop :=
  ∀ m n h, (c.foot m n h).lens.Issues₂ x.regionSeed (fun i => (y i).regionSeed)

variable {m m' : S.Record} {n n' : T.Records}

/-- Criterion for upward compatibility on a given inventory.
For entries which are copies pertaining to this inventory,
a good fraction presentation remains good after copying to the new foot. -/
def NestedOn (B : Tokens) (F : Foot (x.rod m) U (y.rod n))
    (G : Foot (x.rod m') U (y.rod n')) : Prop :=
  ∀ (a b : Atom K Grade) (f : (x.rod m).entry a b) (p : ∀ i, (y.rod n i).peg a)
    (g : ∀ i, (y.rod n i).entry a b) (f' : (x.rod m').entry a b)
    (g' : ∀ i, (y.rod n' i).entry a b),
    (∀ t, t ∉ B → a.g t = b.g t) →
    ArrowEq f.arr f'.arr →
    (∀ᶠ i in U.f, ArrowEq (g i).arr (g' i).arr) →
    F.Sail a b f p g → G.Sail a b f' p g'

def Coherent (c : Coinage x U y) : Prop :=
  ∀ m n m' n' h h', m'.Enlarges m → (∀ᶠ i in U.f, (n' i).Enlarges (n i)) →
    NestedOn m.tray.kit.tokens (c.foot m n h) (c.foot m' n' h')

end Coinage
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
