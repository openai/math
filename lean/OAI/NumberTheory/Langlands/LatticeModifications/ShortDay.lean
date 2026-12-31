module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age

/-!
# Coupons on a short day

For comparing two one-car stations by overlay, one doesn't need
the full strength of `Age` at overlay (licensing coupons mixing both
cars). Every actual manufacturing run happens in a single car.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply PIT

/-- One lane at a time. -/
def OneCar (E : Tokens) : Prop := ∃ k, ∀ t ∈ E, t.addr.lane = k

theorem OneCar.mono {A B} (h : OneCar B) (sub : A ⊆ B) : OneCar A :=
  ⟨_,fun _ h' => h.choose_spec _ (sub h')⟩

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d : Deck U} {F : Face} {m : T.Records}

/-- We use licenses also at k=1 for sunrise; no `Tendsto` requirement. -/
structure ShortDay (x : Years K T) (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ)
    (d : Deck U) (F : Face) (m : T.Records) : Prop extends x.Equipped U p where
  nonempty : F.Nonempty
  decks : m.decks d F
  sound : ∀ᶠ i in U.f, (m i).Sound
  bright : x.Bright U m F
  sun {w E} : F.Sunray w → (∀ᶠ i in U.f, OneCar (E i)) →
    ∀ k, (x.axis p s m w).Licensed w.path (x.edict m U F) E k

theorem axis_axis {w} (ray : F.Sunray w) :
    (x.axis p s m w).Axis (m.station U F) (w.path (D := Idle)) :=
  ⟨ray.nonneg,ray.supports,one_smul ℚ w,funext fun _ => one_smul ℚ w⟩

theorem ShortDay.one {a : Card U} (h : x.ShortDay U p s {a} F m) :
    ∀ᶠ i in U.f, OneCar (m.kit i).tokens := by
  filter_upwards [h.decks.kit] with i kit
  change m.kit i = _ at kit
  rw [kit]
  refine ⟨(a.ticket i).lane.name,fun _ hm => ?_⟩
  obtain ⟨b,hb,hl⟩ := Tray.tokens_iff.mp hm
  simp [Deck.tray] at hb
  cases hb
  exact hl.name

theorem ShortDay.age {a : Card U} (h : x.ShortDay U p s {a} F m) :
    x.Age U p s {a} F m where
  toEquipped := h.toEquipped
  nonempty := h.nonempty
  decks := h.decks
  sound := h.sound
  bright := h.bright
  sun _ ray :=
    ⟨axis_axis ray,fun _ u k _ => h.sun ray ((h.one.and u.valid).mono
      fun _ g => g.1.mono g.2) k⟩

