module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.HorizonAPI

/-!
# Issuing at explicit mints

Variant of Service.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S}

variable {R : Type} {L : Lineup W R} {m : L.Seal}

structure Taste (e : Exhibit L m) (q : Window) (h : Face)
    (X : Col → S.clock.Color) (s : Seasoning (L.a.order false)) : Prop where
  colors (d : R) : ∀ c ∈ h, S.clock.Strict (L.a.order false) (X c) ∧
    S.clock.Spread (Real.log (L.donor d).p) (X c)
  expansion : ∀ j ∈ h.slots, ∀ u : Lift,
    let f := slice h j
    let Z := extend X f (s.hue u)
    ∃ c : Col, c.1 = j ∧ c ∉ f ∧ Slow L q f c Z ∧
      ∀ (x : e.s.I → ℤ) y, y ∈ e.market → L.Light (insert c f) Z (e.point x) y

variable {h : Face} {X : Col → S.clock.Color}

omit [Serre.Available] in
lemma Test.taste {e : Exhibit L m} {q} (h₀ : Test e q h X) : ∃ s, Taste e q h X s := by
  obtain ⟨s,f⟩ := h₀.expansion
  exact ⟨s,h₀.colors,f⟩

omit [Serre.Available] in
theorem taste_of_trip {e : Exhibit L m} (q : Window) (s)
    (trip : L.Trip h X) (light : e.Bright h X) :
    Taste e q h X s := by
  refine ⟨trip.colors, ?_⟩
  intro j hj u f Z
  obtain ⟨c,cj,fresh⟩ := extra_column f j
  have sip : L.Sip h X (insert c f) Z := extension_sip s u hj cj fresh
  refine ⟨c,cj,fresh,?_,fun x y hy => light x y hy _ _ sip⟩
  intro I U A z _ _ slots _ C w hon _ _ face _ _ _ _ _ d d'
  obtain ⟨m,win⟩ := trip.arid _ _ sip U C w
    ⟨hon, by rw [slots_extended slots face, Finset.card_singleton]⟩
  exact ⟨m,win d,win d'⟩

abbrev MintIndex (e : Exhibit L m) (v : S.FanMap) :=
  {x : Fin v.n × (e.s.I → ℤ) // (v.mask x.1).carrier.Nonempty}

abbrev liveCoffer (e : Exhibit L m) (s : Seasoning (L.a.order false))
    (v : S.FanMap) (d) : Coffer (L.g d) (MintIndex e v) where
  gem := {
    base := L.center m d
    pose x := e.point x.val.2 d
    foot x := v.foot _ x.val.1
  }
  thrum := s.thrum _ rfl

omit [VelocityKit] [Serre.Available] in
theorem liveTyped (e : Exhibit L m) (s : Seasoning (L.a.order false))
    (v : S.FanMap) : e.Typed v (liveCoffer e s v) :=
  fun x => ⟨_,x.property,x.val.2, fun _ => ⟨rfl,rfl⟩⟩

structure Catalog (e : Exhibit L m) (D : Daylight S) (r : Reservoir) (c : Census)
    (b : e.Tokens) (Y : L.Caches) : Prop where
  stock (d) : (e.salon b Y d).Stock r
  bills {q h X s} : Taste e q h X s →
    ∀ v : S.FanMap, v.front ⊆ e.market →
      ∃ p : Silverware L.seat (MintIndex e v),
        ∀ (d : R) {f j K}, f ⊆ h → Cove (L.g d) K (L.t X d) f j →
          ∀ {I : Type} {U : UFrame I} {k : Deck U}, (k.Nonempty → q.Covers k) →
            ((L.pack h X).pulp d).Dawn D r c
              (e.salon b Y d).pantry K f j v (liveCoffer e s v d) p k

structure SalonService (W : Palace S) (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  issue {R : Type} {L : Lineup W R} {m} (e : Exhibit L m) :
    L.Ready → e.Good → ∀ b : e.Tokens, e.Fundable r b →
      Catalog e D r c b e.stockpile

lemma SalonService.service {D : Daylight S} {r : Reservoir} {c : Census}
    (s : SalonService W D r c) : Service W D r c where
  issue e ready good b fund := by
    have c := s.issue e ready good b fund
    refine ⟨c.stock, ?_⟩
    intro q h X test v support
    obtain ⟨u,t⟩ := test.taste
    obtain ⟨p,h⟩ := c.bills t v support
    exact ⟨_,_,p,liveTyped e u v,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade
