module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Roster.Checks
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# The station interpretation catalog
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open Filter Roster

/-- A catalog records sets of finite tests which can be simultaneously
realized. Rosters can be large; we use small summaries (`ledger`). -/
structure Catalog (t : Terrain) where
  has {σ : Roster} : Set (σ.Check t) → Prop

namespace Catalog

variable {t : Terrain}

structure Laws (c : Catalog t) : Prop where
  mono {σ : Roster} {s s' : Set (σ.Check t)} : s' ⊆ s → c.has s → c.has s'
  pull {σ τ : Roster} (f : σ.Map τ) {s} : c.has s → c.has (f.check ⁻¹' s)
  funds {σ : Roster} {s : Set (σ.Check t)} : c.has s →
    ∃ s', s ⊆ s' ∧ Funded s' ∧ c.has s'

abbrev Ledger (t : Terrain) := (r : Code) → Set (Set (r.book.Check t))

def ledger (c : Catalog t) : Ledger t := fun _ => {s | c.has s}

/-- Limit receipt: a funded set passes provided each test holds eventually. -/
def Upper {I : Type} (l : Filter I) (c : I → Catalog t) (C : Catalog t) : Prop :=
  ∀ {σ : Roster} (s : I → Set (σ.Check t)), (∀ᶠ i in l, (c i).has (s i)) →
    ∀ {S}, Funded S → (∀ x ∈ S, ∀ᶠ i in l, x ∈ s i) → C.has S

universe u

variable {X : Type u}

/-- A family of catalogs on "worlds" (later arithmetic universes), admitting
limits. -/
structure Complete (c : X → Catalog t) : Prop where
  laws (x : X) : (c x).Laws
  upper {I : Type} (U : UFrame I) [U.CI] (x : I → X) :
    ∃ y, Upper U.f (fun i => c (x i)) (c y)

/-- Ledger-maximal world. Those with at least this ledger will play all
future continuation constructions. -/
def Peak (c : X → Catalog t) (x : X) : Prop :=
  ∀ y, (c x).ledger ≤ (c y).ledger → (c y).ledger ≤ (c x).ledger

end Catalog

end OAI.NumberTheory.Langlands.GaloisReciprocity
