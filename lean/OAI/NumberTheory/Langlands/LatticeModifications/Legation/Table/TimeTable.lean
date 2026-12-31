module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Hydra
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under

/-!
# Limited calendars

Like Hydra but **one need not test at all the microscopic scales**.

The `Table` can be thought of as a ceiling on the unary saturation
hypothesis: which badge campaigns and zooms are permitted.
An appointment (`Deck`) is through the table if its zooms are permitted
even on each subdeck, for any available collection of badges.
The extra qualification on subdecks matters for a deck
whose several regimes cause epoch to depend on deck.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open Supply Tender Filter

structure Table where
  permits {I : Type} (U : UFrame I) (A : Badges) (z : I → Badge → ℕ) : Prop

namespace Table

variable {I : Type} {U : UFrame I}

def Annotates (T : Table) (d : Deck U) : Prop :=
  ∀ c : Deck U, c ⊆ d → c.Nonempty → ∀ᶠ i in U.f, ∀ A ⊆ (c.tray i).badges,
    T.permits (c.epoch.inn i) A (fun j => (c.tray j).badgeZoom)

theorem Annotates.sub {T : Table} {d e : Deck U} (a : T.Annotates d) (h : e ⊆ d) :
    T.Annotates e :=
  fun c hc => a c (hc.trans h)

abbrev clock (θ : UFrame ℕ) : Table where
  permits V A z := ∃ k, Tendsto k V.f θ.f ∧ ∀ i b, b ∈ A → z i b = k i

/-- A free filter obtainable by reindexing from our fixed one. -/
abbrev Fast (θ : UFrame ℕ) : Prop := θ.f ≤ atTop ∧ ∃ k, Tendsto k UFrame.omega.f θ.f

abbrev Rushes (T : Table) : Prop :=
  ∀ f : Face, f.Nonempty → ∃ d : Deck Rush.frame, T.Annotates d ∧ d.Under f ∧ d.Covers f

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N} {D : Type}

def Hydra (T : Table) (x : D → Row S W) (f : Face) : Prop :=
  ∀ {I : Type} (U : UFrame I) A z, Rate U f A z → T.permits U A z →
    ∃ m, ∀ d, (x d).Wins U A z m

end Table
end OAI.NumberTheory.Langlands.LatticeModifications.Legation
