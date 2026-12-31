module

public import OAI.NumberTheory.Langlands.LatticeModifications.Carousel.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pricing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Restock

/-!
# Comparing the plate price at two gate-3 tickets

Pure Records. Adapts the early-marker argument of `KH.Basin`
so as to apply also at rank.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Carousel

open Filter Supply PIT Emission KH
open scoped Topology
set_option autoImplicit false

-- As Basin.breaks_key
private lemma breaks {K : Kit} {n n' : Marker}
    (before : K.Before n.word n'.word) (e : n.slots = n'.slots)
    (ne : n.slots.Nonempty) (high : n.low = false) :
    K.key n.addr < K.key n'.addr := by
  obtain ⟨_,h⟩ := ne
  have w := Marker.token_mem h
  have z := Marker.token_mem (e ▸ h : _ ∈ n'.slots)
  have b := before _ w _ z
  rw [Marker.score_of_mem _ w, Marker.score_of_mem _ z] at b
  rcases Prod.Lex.toLex_lt_toLex.mp b with h | h
  · exact h
  · cases low : n'.low <;> simp [low,high] at h

variable {I : Type} {U : UFrame I} {T : Theme I} {d : Deck U} {g : Face}
    {m : T.Records} {x : Qty}

local notation "s" => Podium.stand 0 m U g

/-- Get an earlier gate-2 mark. -/
private lemma seam (h : m.decks d g) (ne : g.Nonempty) (w : g.White x) :
    ∃ Y n, OrdMark s x Y n ∧ Sack.High s n ∧
      ∀ {A n'}, Tier d g 3 x A n' → ∀ᶠ i in U.f,
        (m.kit i).key (n i).addr < (m.kit i).key (n' i).addr := by
  let z := { s with batch := 3, starts := fun i => (m.kit i).Struck g 2 }
  have r : z.Refills :=
    Station.refills_struck h.daybreak (show 2 < 3 by decide)
      (.of_forall fun _ _ => id) (fun _ => id)
  obtain ⟨Y,sp,e,c⟩ := r x w.supports w.nonneg _ Buffered.empty
  obtain ⟨n, he⟩ := U.eventually_exists.mp (e.terms.mono fun _ hi => hi.2)
  refine ⟨Y, n, {
    white := w
    width := ⟨w.supports,e.width.mono (fun _ h => h.symm ▸ w.supports),
      e.width.mono (fun _ h => h.ge), fun k ε pos => e.width.mono fun _ h => by
        change _ ≤ x k + 0 + ε
        rw [h,add_zero]
        exact le_add_of_nonneg_right pos.le⟩
    allowed := e.allowed
    marked := he.mono fun _ h => ⟨h.1,h.2.1.1⟩
    gate := he.mono fun _ h _ => h.2.2.1.ge
    trim := sp
    plain := e.terms.mono fun _ h => h.1
  }, he.mono (fun _ h => h.2.1.2.1), ?_⟩
  intro A n' tier
  have u := prism h.kit tier
  filter_upwards [c, he, u.marked, tier.gate, u.allowed.valid] with i ci eq t gate a
  have non : (n i).slots.Nonempty := eq.2.1.1.symm ▸ ne.image _
  exact breaks ((ci.2 _ t.2 (t.1.subset.trans a) gate).mono eq.1.subset le_rfl)
    (eq.2.1.1.trans t.2.symm) non eq.2.1.2.1

variable [Serre.Available.{0}] [OpenWater]
    {K : Ac.{0}} [Tensor K] {r : Years K T} {p : r.Buttons} {f : ℕ → ℕ}

theorem switch (a : r.Age U p f d g m) {Q : Plate (r.lamp m)}
    (sq : Squeeze s x x Q Q) {A n B n'}
    (t : Tier d g 3 x A n) (t' : Tier d g 3 x B n') :
    Tendsto (fun i => plateQuote s ⊤ Q A n i - plateQuote s ⊤ Q B n' i) U.f (𝓝 0) := by
  have ab : Aboard s (r.lamp m) := {
    stock := a.decks.wellStocked
    pad := le_rfl
    trim _ := id
    refills := Station.refills_struck a.decks.daybreak (show 0 < 2 by decide)
      (.of_forall fun _ _ => id) (fun _ => id)
    furnished i := (a.lamp i).toFurnished
    bound := ⟨_,.of_forall fun i => (a.lamp i).unit.le⟩
    positive := a.bright
    full i := (a.lamp i).toFull
  }
  obtain ⟨_, _, y, high, early⟩ := seam a.decks a.nonempty t.white
  have P {Z n} (u : Tier d g 3 x Z n) :=
    Pricing.compare ab rfl (P := ⊤) .top sq y (prism a.decks.kit u) y.trim u.trim
      (.inr ⟨high, .inr (early u)⟩)
  simpa using! (P t').sub (P t)

end OAI.NumberTheory.Langlands.LatticeModifications.Carousel
