module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Regime
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral

/-!
# Assumptions on a station

* Balanced (neutral) shapes, ordinary or adjacent exchange;
  standard limit tags with distinct exchange tags.
* Convergence and strict folded limit chambers.
* Speed assumptions.

Sometimes we ask also that in a crossing both sides are active.
Additional hypotheses may be needed; see individual theorems.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*} {U : UFrame I} {V : UFrame J}

/-- Standing single-slot hypothesis. In an exchange, distinct
means different ideals. -/
structure FieldSetup.Scope.Quake.Legal (q : l.Quake) : Prop where
  neutral : ∀ s, Neutral l.perm (q.profile s).word
  orders : q.shape.Ordinary ∨ ∃ i j, q.shape.Adjacent i j ∧
    ¬ Associated (q.tag (.inl i)).α (q.tag (.inl j)).α

/-- Uses tags of standard form `p-[q]`. -/
def FieldSetup.Scope.Quake.Standard (q : l.Quake) : Prop :=
  ∀ i, ∃ x hx, q.tag i = Tag.standard p x hx

def Venue.Limit (U : UFrame I) (Z : Finset ℕ)
    (v : I → Venue l y) (v0 : Venue l y) : Prop :=
  ∀ z ∈ Z, ∀ i d, ∀ᶠ j in U.f, ((v j).tag z i).α - (v0.tag z i).α ∈ Tags.integralDepth p _ d

namespace Station

structure Valid (r : Station I l y) (U : UFrame I) (A : Badges) : Prop where
  legal : ∀ z ∈ A.slots, (r.v0.quake z).Legal
  standard : ∀ z ∈ A.slots, (r.v0.quake z).Standard
  v : Venue.Limit U A.slots r.v r.v0
  strict : r.s0.Strict p (fun z => (y z).order) A
  s : Schedule.Limit U A r.s r.s0
  flight : Flight U A r.x r.micro

/-- All sides active. -/
def Full (r : Station I l y) (A : Badges) : Prop :=
  ∀ z ∈ A.slots, ¬ (y z).Ordinary →
    ∀ side, ∃ b ∈ A, b.slot = z ∧ r.s0.side b.col = side

variable {r : Station I l y} {A B : Badges}

lemma Valid.restrict (h : r.Valid U A) (sub : B ⊆ A)
    (k : Royal U B r.x r.micro) : r.Valid U B where
  legal _ hz := h.legal _ (Finset.image_subset_image sub hz)
  standard _ hz := h.standard _ (Finset.image_subset_image sub hz)
  v _ hz := h.v _ (Finset.image_subset_image sub hz)
  strict _ hb := h.strict _ (sub hb)
  s := h.s.mono sub
  flight := h.flight.restrict sub k

lemma Valid.singleton (h : r.Valid U A) {b : Badge} (hb : b ∈ A) : r.Valid U {b} :=
  h.restrict (Finset.singleton_subset_iff.mpr hb) (.singleton _)

lemma Valid.region (h : r.Valid U A) (sub : B ⊆ A)
    (eq : ∀ z ∈ B.slots, B.atSlot z = A.atSlot z) : r.Valid U B :=
  h.restrict sub (h.flight.royal.region eq)

lemma Valid.mono (h : r.Valid U A) (sub : B ⊆ A)
    (can : ∀ b, (r.x b).radius = none := by intro; rfl) : r.Valid U B :=
  h.restrict sub (h.flight.mono sub can).royal

lemma Valid.reindex (h : r.Valid U A) (f : V.Reindex U) : (r.reindex f).Valid V A where
  legal := h.legal
  standard := h.standard
  v z hz i d := f.tendsto.eventually (h.v z hz i d)
  strict := h.strict
  s := h.s.reindex _
  flight := h.flight.reindex _

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
