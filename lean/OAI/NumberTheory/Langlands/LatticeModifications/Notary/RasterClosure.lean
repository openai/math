module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Raster
import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim.Detector.RasterPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Telephony.Pager
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.ScreenLaw

/-!
# Gallery design through any tailoring
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim

open Point Terrain _root_.Filter _root_.Topology Supply

variable {I F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}]
  {S : FieldSetup F} {B : Backdrop} {T : I → WireSys B.N}
  {p : Claim S T} {U : UFrame I} {A : Badges} {f : Face}

namespace Focus

variable (k : p.Focus U f)
  (tint : p.Pale) (z : I → Badge → ℕ)
  {δ : p.run.Log → Offset S.n F}
  (drift : Tendsto δ (p.run.during U).f (𝓝 1))

def aim : Antenna S B k.hub.choose f p.o.tuner where
  I := p.run.Log
  o := Beacon.const _ p.o
  l := p.l
  s := {
    U := p.run.during U
    ci := letI := k.ci; (p.run.down U).ci
    x := Badge.chip
    k := fun j => lens (z j.1)
    j := p.j
    y := p.y
    f := f
    T := p.run.site
    t := p.limit
    blotter := p.fleck
    u := p.u
    pos := k.pos
    slots := k.slots
    ordinary := k.ordinary
    climate := k.climate
    fits := k.fits
    side := tint.limit_false
    sideT := tint.side
    native := k.native
    root := k.light.choose
    light := k.light.choose_spec
  }
  hub := k.hub.choose_spec.1
  sub := le_rfl
  tuned := rfl
  leg := k.hub.choose_spec.2
  drift := δ
  still := drift

variable {z} {D : Dress}
local notation "play" => k.aim tint z drift

omit [VelocityKit] in
lemma wears (w : D.Woven U z A) (face : D.f = f) :
    (play).s.Wears D where
  face := face
  valid := k.climate.valid
    ⟨(D.hull_face.trans face).le,w.flight.reindex (p.run.down U)⟩
  fastest := w.fast.reindex (p.run.down U)
  wide j := congrArg zoomMicro (w.wide j.1)
  uniform j b h := congrArg zoomMicro (w.workers j.1 b h)
  price _ _ := rfl
  wide_chip := rfl
  dab_top _ := rfl
  dab_reserve _ := rfl

variable [Serre.Available.{0}]
  {z₀ η : ℝ}

lemma green (R : p.Detector U z A f)
    (fest : (play).s.Festival (play).o R.D)
    (nice : Antenna.Good play play R.G z₀)
    (money : ∀ P, (play).Watches R.G P → P.Revenue η) :
    R.Green δ z₀ η := by
  obtain ⟨hc,-⟩ := fest.paid
  refine R.plate δ z₀ η k ((play).selfLit rfl) nice.fits nice.thin hc
    fest.evening ?_ fest.usual ?_ ?_
  · intro lo hl
    obtain ⟨_,tier⟩ := fest.tier
    exact ⟨_,tier.mono fun _ h _ le => h _ (hl.trans_le le)⟩
  · intro lo hl
    refine ⟨1,one_pos,(nice.left lo hl).mono ?_⟩
    intro j g c hc d hd x hx q hq a act
    rw [one_mul]
    exact g c hc d hd x hx q hq a act
  · intro v hc hv a ha
    exact money ⟨k.wears tint drift R.w R.face,hc,fest.evening,v,hv,a,fest.usual⟩ ha

include k tint drift in
lemma select {good : ∀ o : Outpost B, S.Scope o.p → Prop}
    (ph : Telephony good) (gp : good p.o p.l)
    {P} (tail : Dress.Tailor U z A f P)
    (W : ℚ) (z₀ : ℝ) (pos : 0 < η) :
    ∃ R : p.Detector U z A f, W ≤ R.D.W ∧ P R.D ∧ R.Green δ z₀ η := by
  obtain ⟨ok,waves,valid⟩ := ph
  have here : ok (play).o (play).l := valid gp
  have v := waves.traffic (a := play) (a' := play) here here ⟨rfl,rfl,rfl,rfl⟩ z₀ η pos
  have e := (waves.sub here (play).s).festival
    ((play).s.usual_regular (p.run.zoom z) (waves.income here)) (waves.ranks here)
  obtain ⟨_,⟨n,hn,v⟩,e,tail,ge⟩ :=
    (v.and_eventually (e.and (tail.and (eventually_ge_atTop W)))).exists
  obtain ⟨D,w,face,rfl,rfl,mark⟩ := tail n hn
  have wears := k.wears tint drift w face
  obtain ⟨G,nice,money⟩ := v D rfl rfl wears wears
  let R : p.Detector U z A f := ⟨D,w,face,hn,k.slots,G⟩
  exact ⟨R,ge,mark,k.green tint drift R (e _ rfl wears) nice money⟩

end Focus

variable [Serre.Available.{0}]
  {good : ∀ o : Outpost B, S.Scope o.p → Prop}

public theorem _root_.OAI.NumberTheory.Langlands.LatticeModifications.Notary.Telephony.raster
    (phones : Telephony good) (gp : good p.o p.l) : p.Raster := by
  intro U z A f P δ k drift tail W z₀ η pos
  obtain ⟨R,h,e,g⟩ := k.pale.select k.tinted drift phones gp tail W z₀ pos
  exact ⟨_,h,e,R.unpale k g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Notary.Claim
