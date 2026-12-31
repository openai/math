module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# Color stability requirement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

/-- Colors agree to tolerance `ε` on `f`. No requirements on colors
or sides off `f`. Venues agree. -/
structure Terrain.Shake (f : Face) (t t' : Terrain l y) (ε : ℝ) : Prop where
  venue : t.venue = t'.venue
  side c : c ∈ f → t.side c = t'.side c
  colors c : c ∈ f → dist (t.colors c) (t'.colors c) < ε

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}

def Outpost.Shakes (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {y} {I : Type} {U : UFrame I} {f} {T T' : I → Terrain l y} {t A z},
    Terrain.Climate U f T t →
    Terrain.On U f A z →
    (∀ ε : (Badge → ℕ) → ℝ, (∀ q, 0 < ε q) →
      ∀ᶠ i in U.f, Terrain.Shake f (T i) (T' i) (ε (z i))) →
    ∀ x,
      Tender.Pass (Tender.actual o T) U A z x ↔ Tender.Pass (Tender.actual o T') U A z x

end OAI.NumberTheory.Langlands.LatticeModifications
