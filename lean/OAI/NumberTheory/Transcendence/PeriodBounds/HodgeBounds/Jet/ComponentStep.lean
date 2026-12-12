module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Change

/-!
# Step on a component

Reading bridge. *Arithmetic estimates* H4a, H6b.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
open MarkedSystems Equiv

variable {A G R : Type} [CommRing A] [Algebra ℚ A] [Group G] [CommRing R]
    {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar} (z : Island C T b)

/-- A solution belonging to the component. -/
def Island.Lit (σ : qbar →+* R) (x : T →+* R) : Prop :=
  LinesUp C T b false σ x ∧ z.On σ x

variable {z}

lemma Island.Lit.map {S : Type} [CommRing S] {σ : qbar →+* R} {x : T →+* R}
    (h : z.Lit σ x) (φ : R →+* S) :
    z.Lit (φ.comp σ) (φ.comp x) :=
  ⟨h.1.map φ, h.2.map φ⟩

lemma Island.Lit.reflect {S : Type} [CommRing S] {σ : qbar →+* R} {x : T →+* R}
    {φ : R →+* S} (h : z.Lit (φ.comp σ) (φ.comp x)) (inj : Function.Injective φ) :
    z.Lit σ x := by
  refine ⟨fun a ha => inj (h.1 a ha), inj ?_⟩
  rw [Island.test, price_map, map_one]
  exact h.2

/-- Equality with the step of the component's square frame.
By `Island.Good.factors`, valid on any endpoints where
`Island.Lit` holds. -/
def Restriction : Prop :=
  ∀ {A G R : Type} [CommRing A] [Algebra ℚ A] [Group G] [Fintype G] [CommRing R]
    {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar} {z : Island C T b}
    {s : Square z.F} {f : Kit C T},
    z.Good → z.Flies s f →
    ∀ {σ : qbar →+* R} {x y : z.F →+* R},
    x.comp z.root = σ → y.comp z.root = σ →
    ∀ {X : Type} [DecidableEq X] [Fintype X] (ρ : G →* Perm X) (n : Bool) (d m : ℕ),
      step C T f σ ρ (x.comp z.inc) (y.comp z.inc) n d m =
        step (C.map b) z.F s.kit σ (ρ.comp z.H.subtype) x y n d m

/-- Change coefficient ring for an entire packet and step. -/
structure RingChange : Prop where
  cuts {A G R S : Type} [CommRing A] [Group G] [CommRing R] [CommRing S]
    (D : PuncturedLineData A) (F : Torsor D.B G)
    (σ : qbar →+* R) (x : F →+* R) (δ : R) (φ : R →+* S) (v) :
    PowerSeries.map φ (cut D F σ x δ v) = cut D F (φ.comp σ) (φ.comp x) (φ δ) v
  steps {A G R S U : Type} [CommRing A] [Group G] [CommRing R] [CommRing S]
    (D : PuncturedLineData A) (F : Torsor D.B G)
    [DecidableEq U] [Fintype G] [Fintype U] (f : Kit D F) (σ : qbar →+* R)
    (ρ : G → Perm U) (p q : F →+* R) (normalize : Bool) (d m : ℕ) (φ : R →+* S) :
    (step D F f σ ρ p q normalize d m).map φ =
      step D F f (φ.comp σ) ρ (φ.comp p) (φ.comp q) normalize d m

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
