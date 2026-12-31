module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reserve

/-!
# Career ignition

Carry a flame from deck zoom to record zoom. Flight used literal
equalities for same-tier regimes; they persist here because all
tolls are on a marker's lane.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter Stereo Almanac Supply

variable {I : Type} {U : UFrame I}

private lemma steered {A : Badges} {x : Badge → Chip} {m n : I → Badge → Micro}
    (can : ∀ b ∈ A, (x b).radius = none)
    (h : Flight U A x m) (e : m =ᶠ[U.f] n)
    (same : ∀ i a b, a ∈ A → b ∈ A → n i a = n i b) :
    Flight U A x n := by
  have big : ∀ a ∈ A, BigMicro U (fun i => n i a) :=
    fun a ha => Tendsto.congr' (e.mono fun i p => show (m i a).M = _ from p ▸ rfl) (h.big a ha)
  refine ⟨big,?_,.canonical big can⟩
  intro a ha b hb slot ne
  have f (a) (ha : a ∈ A) (b) (hb : b ∈ A)
      (t : FasterChip U (x a) (fun i => m i a) (x b) (fun i => m i b)) :
      FasterChip U (x a) (fun i => n i a) (x b) (fun i => n i b) := by
    rcases t with t | t
    · exact .inl ⟨funext fun i => same i a b ha hb,t.2⟩
    · refine .inr (Tendsto.congr' ?_ t)
      filter_upwards [e] with i eq
      rw [eq]
  exact (h.compare a ha b hb slot ne).imp (f a ha b hb) (f b hb a ha)

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {D : Daylight S} {g : Dial l a} {s : Script}
  {x : Well l a U s} {k : Sticker I}

lemma Kindling.ignite (service : Kindling D o l a) {ask}
    (lic : x.Licensed D ask g) (ord : x.Orders g k) :
    Ignition D g.pair.face (x.book o g k) x.recordZoom x.d.epoch := by
  have ap := lic.pass.approval
  obtain ⟨_,st⟩ := lic.static service ord
  refine ⟨g.σ / 2,fun i => (half_lt_self ap.pos).trans_le (ap.speed i),?_⟩
  filter_upwards [st,lic.dispatch ord.1,x.d.epoch.eventually_iff.mp lic.ok.tray]
    with i stat load tr t c fits
  have m := stat t c fits
  let r := x.stamp g k i
  let V := x.d.epoch.inn i
  change x.m.tray =ᶠ[V.f] x.d.tray at tr
  have tz : x.zoom =ᶠ[V.f] x.recordZoom :=
    tr.symm.fun_comp (·.badgeZoom)
  have frame : Terrain.On V g.pair.face r.A x.recordZoom := by
    refine ⟨m.frame.face,steered (fun _ _ => rfl) m.frame.flight
      (tz.fun_comp fun z => (Terrain.lens z).micro) ?_⟩
    intro j a b ha hb
    have e : x.recordZoom j a = x.recordZoom j b := by
      unfold Well.recordZoom Tray.badgeZoom
      rw [load.lane ha,load.lane hb]
    exact congrArg zoomMicro e
  have left := frame.sub m.part.cat.left
  have right := frame.sub m.part.cat.right
  let r' : Route I := {r with zoom := x.recordZoom}
  have rt : r'.shipment =ᶠ[V.f] x.cargo g k := by
    refine EventuallyEq.trans ?_ m.route
    filter_upwards [tz] with j e
    change _ = r.shipment j
    unfold Route.shipment
    have : r.zoom j = r'.zoom j := e
    rw [this]
  refine ⟨r.X,r.Y,r.A, {
    part := m.part
    route := rt
    valid := c.valid frame
    same := m.same
    left := ?_
    right := ?_
    frame := frame
    dawnX := fun _ p n h => {m.dawnX _ p n h with flight := left.flight}
    dawnY := fun _ p n h => {m.dawnY _ p n h with flight := right.flight} }⟩
  · intro p l hw
    have a := m.dawnX p l (hw.symm ▸ ap.good.sane.native)
      (by rw [hw]; exact fun j => (half_le_self ap.pos.le).trans (ap.speed j))
    exact service.issues (fits.mono left.face) {a with flight := left.flight}
      (rt.mono fun _ e => congrArg Shipment.x e)
  · intro p l hw
    have a := m.dawnY p l (hw.symm ▸ ap.good.sane.native)
      (by rw [hw]; exact fun j => (half_le_self ap.pos.le).trans (ap.speed j))
    exact service.issues (fits.mono right.face) {a with flight := right.flight}
      (rt.mono fun _ e => congrArg Shipment.y e)

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
