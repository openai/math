module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Growth
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift

/-!
# Layout change for Shift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

namespace Shift

variable [Serre.Available.{0}]

/-- Resize, retaining the same Reel and Lens. -/
abbrev resize (k : Shift x b y) (a : x.Layouts) (c : y.Layouts) :
    Shift (x.resize a) b (y.resize c) :=
  ⟨fun i => ⟨(k.coil i).reel, ⟨(k.coil i).day.accepts, (k.coil i).day.foot⟩⟩⟩

/-- Criterion to retain stability through resize. -/
structure Connects (k : Shift x b y) (a : x.Layouts) (c : y.Layouts) : Prop where
  seed : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, (a i).rolesSeed ⊆ (c j).rolesSeed
  test : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, (a i).rolesTest ⊆ (c j).rolesTest
  authority : ∀ᶠ i in U.f, ∀ m n h, ((k.coil i).day.foot m n h).lens.Issues₂
    (a i).regionSeed (fun j => (c j).regionSeed)

variable {k : Shift x b y}

theorem Stable.resize (h : k.Stable)
    {a : x.Layouts} {c : y.Layouts} (t : k.Connects a c) :
    (k.resize a c).Stable := by
  filter_upwards [h, t.seed, t.test, t.authority] with i v seed test authority
  exact {
    changes := ⟨seed, test, v.changes.coins⟩
    authority
    coherent := v.coherent
    works := v.works
    accepts := v.accepts
  }

theorem Links.resize {m : S.Records} {n : T.Records} (h : k.Links m n)
    (a : x.Layouts) (c : y.Layouts) : (k.resize a c).Links m n :=
  ⟨h.tray, h.reel⟩

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
