module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cistern
public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow

/-!
# Launching the pilot

Economics for lead player here, joint masked pricing on one book.
Other player needs only the services, plus common ordinary recognition.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack

open Supply Terrain

variable {I F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  (z : I → Badge → ℕ) (A W : Badges) (U : UFrame I)
  (p : Notary.Claim S T)

abbrev watershed := Point.watershed (p.run.during U) ((p.run.land p.limit z).Allows W)

abbrev price (η) :=
  p.limit.sched.harvest W - ((p.lease z W).r p.u + η)

variable {z W} (r : Rack z W)
  {f : Face} {t : Tuner} (g : r.Tour S f)

variable {p} (H : Booth p f)

/-- Pricing all joint books. -/
def Surplus (t : Tuner) (η : ℝ) :=
  ∀ (v : Viewport (p.run.during U)) (hc : (full z W p).Valid (p.run.during U)),
  (∀ i, v.width i = 1) → ∀ a, r.Shows g U H a t →
    Freshet (pool hc v (r.reveal a)) (watershed z W U p) (price z W p η)

variable (z W p)

/-- Enlarged word framing and lead-player pressure.
One also needs a common winning ordinary sensor (on that word). -/
structure Spark (q : Notary.Claim S T) : Prop where
  sub : A ⊆ W
  slots : W.slots = A.slots
  flight : Flight U W Badge.chip (fun i => (lens (z i)).micro)
  fast : ∃ a ∈ A, Fastest U z W a
  first : p.Gloss U z W
  second : q.Gloss U z W
  usual : Terrain.Paid p.o p.run.site p.limit (p.run.during U) (p.run.zoom z) W
  paid : ∃ hc, ∀ v : Viewport (p.run.during U), v.Macro → ∀ d > 0,
    (p.lease z W).Paid hc v d p.u
  full : (p.lease z W).job.Full (p.run.during U) p.u
  common : ∃ x, p.run.Wins U p.limit z W x ∧ q.run.Wins U q.limit z W x

variable {r g U H A z W p} {η : ℝ}

lemma launch {q : Notary.Claim S T} {K : Booth q f}
    [(p.run.during U).CI]
    (sp : Spark z A W U p q)
    {φ : ∀ i, Broadcast S B (T i) f t} {z₀}
    (hp : r.Service g U H φ z₀)
    (hq : r.Service g U K φ z₀)
    (hs : Surplus U r g H t η) :
    p.Pilot U z A q η W := by
  refine ⟨sp.sub,sp.slots,sp.flight,sp.fast,sp.first,sp.second,sp.paid,?_⟩
  obtain ⟨hc,_⟩ := sp.paid
  obtain ⟨x,wp,wq⟩ := sp.common
  refine ⟨_,hp.strong wp.hits,hq.strong wq.hits,hp.lead ?_ sp.full wp⟩
  intro a ha y hy
  let v := Viewport.one (p.run.during U)
  have one : ∀ i, v.width i = 1 := fun _ => rfl
  exact flooded hc v (r.reveal a) one sp.usual ⟨_,wp⟩ _ (hs v hc one a ha) hy
