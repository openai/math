module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress.Train
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Lumen
public import OAI.NumberTheory.Langlands.LatticeModifications.Pale
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Rack.Launch

/-! From a claim to a study, passing the gallery back. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Point Terrain _root_.Filter Supply _root_.Topology

variable {I F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  (p : Claim S T)
  (D : Daylight S) (U : UFrame I) (z : I → Badge → ℕ) (A : Badges)
  (b : Col) {f : Face} {t : Tuner}
  (φ : ∀ i, Broadcast S B (T i) f t)

structure Fife : Prop where
  glow : p.Glow D U z A
  vib : p.Vibrato U A b f φ
  pale : p.Pale

namespace Fife

variable {p D U z A b φ}
  (h : p.Fife D U z A b φ)

include h in
lemma dawn : D.Morn (p.run.during U) p.run.site p.limit (p.run.zoom z) A p.fleck p.u :=
  let ⟨_,d,k⟩ := h.glow.dawn
  d.down k.2.le

include h

lemma slots : (insert b A.face).slots = {p.j} := by
  have e : A.face.slots = {p.j} :=
    (Finset.image_image ..).trans h.dawn.slots
  rw [Face.slots,Finset.image_insert,h.vib.slot,← Face.slots,e]
  simp

def drift := h.vib.beat.choose

lemma tuned : p.o.tuner = t :=
  let ⟨_,_,_,_,k⟩ := h.vib.beat
  let ⟨_,_,g,_⟩ := k.exists
  g.tuner

def play : Antenna S B b f t where
  o := Beacon.const _ p.o
  l := p.l
  I := p.run.Log
  s := {
    U := p.run.during U
    ci := letI := h.glow.ci; (p.run.down U).ci
    x := Badge.chip
    k i := lens (p.run.zoom z i)
    j := p.j
    y := p.y
    f := insert b A.face
    T := p.run.site
    t := p.limit
    blotter := p.fleck
    u := p.u
    pos := let ⟨_,_,k⟩ := h.glow.dawn; k.1
    slots := h.slots
    ordinary := h.dawn.ordinary
    climate := h.vib.climate
    fits := by
      have e : (insert b A.face).slots = A.face.slots :=
        h.slots.trans ((Finset.image_image ..).trans h.dawn.slots).symm
      refine ⟨h.vib.climate.toLegal,?_,?_⟩
      · rw [e]; exact h.glow.fits.openQ
      · rw [e]; exact h.glow.fits.dividedQ
    side := h.pale.limit_false
    sideT := h.pale.side
    native := h.dawn.native
    root := h.dawn.firstLight.choose
    light := h.dawn.firstLight.choose_spec
  }
  hub := Finset.mem_insert_self ..
  sub := h.vib.shaft
  tuned := h.tuned
  leg := h.vib.hub
  drift := h.drift
  still := let ⟨_,_,g,_⟩ := h.vib.beat.choose_spec; g

abbrev on : Rack.Booth p f := h.play.On

lemma screen : ∀ᶠ k in atTop, h.on.Screen φ U k :=
  let ⟨_,w,_,g⟩ := h.vib.beat.choose_spec
  (eventually_ge_atTop w).mono fun _ le => g.mono fun _ => Exists.imp fun _ => And.imp_left (·.mono le)

variable {E : Dress}

lemma wears (w : E.Sewn U z A) (e : E.f = insert b A.face) :
    h.play.s.Wears E :=
  h.play.s.wears_regular (p.run.zoom z) e (w.sky.reindex (p.run.down U))
    (fun _ => congrArg zoomMicro (w.equal _))

lemma slots_eq (e : E.f = insert b A.face) :
    E.hull.slots = A.slots := by rw [E.hull_slots, e, h.slots,h.dawn.slots]

lemma gloss (w : E.Sewn U z A) (e : E.f = insert b A.face) :
    p.Gloss U z E.hull :=
  h.glow.gloss h.vib (h.slots_eq e) (E.hull_face.trans e) w.sky.rocket.flight

variable [Serre.Available.{0}] {G : Show S f E}

lemma service (w : E.Sewn U z A) (e : E.f = insert b A.face)
    (paid : h.play.s.Festival h.play.o E)
    {k} (sc : h.on.Screen φ U k)
    (fits : Show.Fits B t G k) (thin : G.Thin)
    (guard : h.play.Guards G) :
    w.rack.Service (w.tour G) U h.on φ k where
  live := (h.gloss w e).live
  pos := h.play.s.pos
  valid := paid.evening
  tier _ pb :=
    let ⟨_,tier⟩ := paid.tier
    ⟨_,tier.mono fun _ q _ le => q _ (pb.trans_le le)⟩
  screen := sc
  fits := w.big.eventually fits
  thin := thin.comp w.big
  guards lo hlo := ⟨1,one_pos, (guard lo hlo).mono fun _ g c b _ le _ hx _ hm _ act => by
    rw [one_mul]; exact g c b _ le _ hx _ hm _ act⟩

lemma surplus (w : E.Sewn U z A) (e : E.f = insert b A.face)
    (paid : h.play.s.Festival h.play.o E)
    {η} (wins : ∀ P, h.play.Watches G P → P.Revenue η) :
    Rack.Surplus U w.rack (w.tour G) h.on t η := by
  intro v hc hv a ha
  exact wins ⟨h.wears w e,hc,paid.evening,v,hv,a,paid.usual⟩ ha

end Fife
end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim
