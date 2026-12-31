module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Redraw
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Resonating along repeats
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}

lemma Sticker.Lit.inFrame {t : Sticker I} {p : PIT.Station I} (h : t.Lit p)
    (r : I → Tray) (x y : ℕ) :
    ∀ᶠ i in p.U.f, InFrame p.F (t.shipment x y r i) := by
  filter_upwards [h.plain, h.allowed.fits, h.width.current] with i pl fit supp
  have key (t' : Sticker I) (sub : t'.bag i ⊆ t.bag i) :
      (t'.word r i).forget.face ⊆ p.F := by
    have pl' : (t'.bag i).Plain := fun _ a => pl _ (sub a)
    rw [Sticker.word, Badges.forget_withZoom, pl'.base]
    exact (Finset.image_subset_image (Tokens.pay_mono sub)).trans (pl.face fit supp)
  exact ⟨key _ (Finset.filter_subset ..), key _ (Finset.filter_subset ..), key _ le_rfl⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]

private lemma resonate
    {K : Career s U W} {L : Career s V Y} {M : Meeting S W}
    {b : U.Branch V} {P : Projector K.lot L.lot b} {k : Tracks W Y}
    {wide : Qty → Prop} {μ} {y : L.Draft}
    (step : Step K L P k) (lamp : StepLamp s)
    (h : K.Broker M wide μ) (r : L.Runs)
    (voices : ∀ t : Buoy I B.N.op, wide t.fare → t.Valid K.lot →
      (t.reindex b.base).Valid L.lot → ∃ q,
      (L.radio (t.reindex b.base)).Says V q (y.k (t.reindex b.base)) ∧
      ∀ Ω, Flows b k (K.issue M t.toSticker Ω) (q Ω)) :
    Sails step.plugged wide (K.invoice M) y ∧
      (Escapes K L b → K.Resonates M wide μ (K.invoice M)) := by
  constructor
  · intro u t v d v' Ω
    obtain ⟨q,a,e⟩ := voices t d v v'
    exact (lamp.matching step h.runs r v v' _ _ e a).2 Ω u
  · intro esc
    apply h.resonates
    intro t d v
    have v' := esc t v
    obtain ⟨q,a,e⟩ := voices t d v v'
    exact (lamp.matching step h.runs r v v' _ _ e a).1

theorem beacon (lamp : StepLamp s) : Beacon s := by
  constructor
  · intro I J W U V K M wide μ b L P k w T f ν y step h g e
    have := h.runs.ci
    have := g.runs.ci
    apply resonate step lamp h g.runs
    intro t d v v'
    have s : K.Covers wide t.toSticker := ⟨d,v.focal⟩
    have s' : L.Covers wide (t.reindex b.base).toSticker := ⟨d,v'.focal⟩
    obtain ⟨_,good⟩ := h.audited _ s
    choose q eq a using fun Ω => (Escrow.copy (M := M)
      (ν := ν t.fare) good (v.focal.toLit.inFrame ..) (step.note _ _ _)
      e (g.redeemed s').invests _ (h.reads s Ω)).2
    exact ⟨q,g.says d v' q eq,a⟩
  · intro I J W Y U V K M wide μ b L P k r ν y step h g e
    have := h.runs.ci
    have := g.runs.ci
    apply resonate step lamp h g.runs
    intro t d v v'
    have s : K.Covers wide t.toSticker := ⟨d,v.focal⟩
    have s' : L.Covers wide (t.reindex b.base).toSticker := ⟨d,v'.focal⟩
    obtain ⟨_,good⟩ := h.audited _ s
    obtain ⟨_,good'⟩ := g.audited _ s'
    choose q eq a using fun Ω => Pact.copy (M := M)
      good (v.focal.toLit.inFrame ..) (step.note _ _ _) good' e _ (h.reads s Ω)
    exact ⟨q,g.voices _ d v' q eq,a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
