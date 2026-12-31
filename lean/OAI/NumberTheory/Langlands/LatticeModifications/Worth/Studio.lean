module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Teller
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Outfit
public import OAI.NumberTheory.Langlands.LatticeModifications.Observer
public import OAI.NumberTheory.Langlands.LatticeModifications.Optics
public import OAI.NumberTheory.Langlands.LatticeModifications.Alloy

/-!
# Era studio

Fixed geometry, palette, layout and display.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Filter _root_.Topology Set PIT Custodian Supply Wall Pillar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {s : Spire l}
  {u : EaglePath s} {Ω : Mask S}
  {K : LabelKit} {R : RateAtlas K}
  {I : Type} {M : Machine I} {lm : Lamps M} {h : Holders lm} {b : Books h.gears}
  {H : Fleet R p} {t : Terrain l y}

structure Studio [Vent] (σ : Summit u Ω) (k : Crown u.D)
    (P : Parade H t b) (r : PIT.Station I) (D : Deck r.U)
    (paint : Paint S r) (z : Booklet h b s.Pair) where
  bases : Bases H l
  vital : H.Vital.{0} l
  sound : σ.Sound
  reads : σ.Reads
  deals : σ.Deals σ.Selected
  turn : Turn t r.F (σ.eagle k) paint
  screen : P.Display r D z
  L : Campaign.Layout l y s.slots
  atLim : L.At t.venue.tariff t.venue

namespace Studio
variable [Vent]
  {σ : Summit u Ω} {k : Crown u.D}
  {P : Parade H t b} {r : PIT.Station I} {D : Deck r.U}
  {paint : Paint S r} {z : Booklet h b s.Pair}
  (st : Studio σ k P r D paint z)

variable {i : I} {A : Badges} (x : Passenger P r D z i A)

abbrev office := x.office st.sound.valid.air st.vital st.atLim

include st

lemma passengers : ∀ᶠ i in r.U.f, ∀ A, ok r D i A → Passenger P r D z i A :=
  st.screen.passengers st.bases

lemma deep {c} (hc : 0 ≤ c) :
    ∀ᶠ i in r.U.f, ∀ A, ok r D i A → (reg D z i A).crate.Deep c :=
  st.screen.prints.deep st.screen.ready hc

lemma restores (j) :
    u.air.Restores (st.office x).weights (paint (r.here A.width,j)) :=
  (st.office x).restores (x.total st.turn j)

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
