module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Pavilion
public import OAI.NumberTheory.Langlands.LatticeModifications.OasisDawn
import OAI.NumberTheory.Langlands.LatticeModifications.Sides

public section

set_option autoImplicit false

noncomputable section

/-!
# Flash ignition

The point service supplies a lease jet on the route, since a signet
receipt transported from the requested shipment coincides eventually
with the receipt on the route.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter Supply Stereo Almanac Anchor

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {s : Script}

@[expose] def Kindling (D : Daylight S) (o : Outpost B) (l : S.Scope o.p) (a : S.QuakeShape) : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → Terrain l fun _ => a} {v} {z} {A : Badges}
    {j} {φ : Fleck (venues T) j} {h},
    Terrain.Fits A.face v → D.Morn U T v z A φ h →
    ∃ hc : (Terrain.cap o T v z A).Valid U, (Terrain.lease o T v z A φ).Settled hc h

variable {D : Daylight S} {g : Dial l a} {x : Well l a U s}

lemma Kindling.issues (service : Kindling D o l a)
    {T : I → Terrain l fun _ => a} {t} {z} {A : Badges} {j}
    {f : Fleck (venues T) j} {h}
    (fits : Terrain.Fits A.face t) (m : D.Morn U T t z A f h)
    {L : I → Sigils} (align : ∀ᶠ i in U.f, A.withZoom (z i) = L i) :
    (Terrain.lease o T t z A f).Issues U h
      (fun u i => redirect o S (A.withZoom (z i))
        (Terrain.signet o (T i) f.blot (f.center i) u (L i))) := by
  obtain ⟨hc,settled⟩ := service fits m
  have : U.CI := ⟨_, m.flight.serial m.nonempty⟩
  refine ⟨hc,settled,fun {u} hu => ?_⟩
  have owes := settled.redeemable hu
  refine ((Terrain.pass_wax owes _).mp ?_).1
  have pass := (Terrain.pass_wax owes _).mpr (Terrain.signet_redeems owes m.nonempty m.flight)
  intro n
  filter_upwards [align,pass n] with i e p
  unfold redirect
  rw [← e,changeWord_self]
  exact p

namespace Well

variable {k : Sticker I} {f : Face} {j : ℕ} {i : I} {t : Terrain l fun _ => a}

lemma Dispatch.launch (d : x.Dispatch k f i)
    (hot : g.Approval D (x.d.epoch.inn i) x.T t)
    (service : Kindling D o l a) (sub : f ⊆ g.pair.face)
    (slots : f.slots = {j}) {c : Supply.Col} (high : g.hi * g.j < k.fare c)
    {r : l.RootDay a} (hzn : D.horizon r g.K g.σ ≤ g.hi)
    (p : Fleck (venues x.T) j) (light : p.FirstLight (x.d.epoch.inn i) r) :
    (S.clock.Native o.p (a.order false) p.blot.w → (∀ j, g.σ / 2 ≤ p.blot.w j) →
      D.Morn (x.d.epoch.inn i) x.T t x.zoom (k.toll i) p g.j) ∧
    (p.blot.w = g.w →
      (Terrain.lease o x.T t x.zoom (k.toll i) p).Issues (x.d.epoch.inn i) g.j
        (fun u n => redirect o S _
          (Terrain.signet o (x.T n) p.blot (p.center n) u (k.word x.m.tray n)))) := by
  have face := d.frame.face.trans sub
  have dawn := hot.dawns ⟨face,d.frame.flight⟩ (d.slots.trans slots)
    (fun _ => Tokens.pay_exp_lt_one)
    hzn (high.le.trans (Rat.cast_le.mpr (d.bill c))) light
  refine ⟨dawn,fun hw => service.issues (hot.good.fits.mono face) (dawn ?_ ?_) d.ticket⟩
  · rw [hw]; exact hot.good.sane.native
  · rw [hw]; exact fun j => (half_le_self hot.pos.le).trans (hot.speed j)

theorem Licensed.static {ask} (h : x.Licensed D ask g)
    (service : Kindling D o l a) (orders : x.Orders g k) :
    x.Static o D g k := by
  have twin := h.pass.approval.twin
  refine ⟨h.pass.seasons.2, ?_⟩
  filter_upwards [h.dispatch orders.1,h.dispatch (orders.left twin),h.dispatch (orders.right twin),
    orders.cat twin,h.pass.approval.months x.d.epoch zero_lt_one 0] with i d X Y cat hm t c f
  have hot := (hm t c f).1
  have lft := X.launch hot service Finset.subset_union_left twin.left (orders.left_high twin)
    hot.horizon
  have rht := Y.launch hot service Finset.subset_union_right twin.right (orders.right_high twin)
    hot.horizon
  refine {
    part := ⟨twin.ne, ⟨Tokens.pay_disjoint cat.1, ?_⟩,
      X.slots.trans twin.left,Y.slots.trans twin.right⟩
    route := ?_
    valid := hot.climate.valid d.frame
    same := hot.sync.mono fun _ z => z.2
    left := fun p hp => (lft p hp).2
    right := fun p hp => (rht p hp).2
    approval := hot
    frame := d.frame
    dawnX := fun p hp => (lft p hp).1
    dawnY := fun p hp => (rht p hp).1 }
  · exact Tokens.pay_union.symm.trans (congrArg Tokens.pay cat.eq)
  · exact ((X.ticket.and Y.ticket).and d.ticket).mono fun _ ⟨⟨u,v⟩,w⟩ => Shipment.ext u v w

end Well
end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

/-!
# Activating the pavilion

Monthly focal loads give a stock robust to changes of wells where the
target colours agree and the target tags agree with residual tags through
a common depth.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Filter Stereo Almanac Supply PIT

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {a : S.QuakeShape} {D : Daylight S}

section
variable {p : Nat.Primes} {l : S.Scope p} {g : Dial l a} {t : Terrain l fun _ => a}

lemma le_hubWidth {L : Link.Patch l} (nn : 0 ≤ L.width)
    {c : Col} (hc : c ∈ L.face) {z} (hz : c.1 = z) (hub : L.color c = L.hub) :
    L.width c ≤ L.hubWidth z := by
  classical
  unfold Link.Patch.hubWidth
  refine le_trans ?_ (Finset.single_le_sum ?_ hc)
  · rw [ite_eq_left ⟨hz,hub⟩]
  · intros; split; exact nn _; exact le_refl _

lemma Dial.Open.fits_patch (h : g.Open D t) {w : Qty} (nw : 0 ≤ w) (high : g.High w) :
    Almanac.Fits g.b (g.patch t w) (g.price t w) := by
  let L := g.patch t w
  have nn : 0 ≤ L.width := fun c => Rat.cast_nonneg.mpr (nw c)
  have pos : (0:ℝ) < g.j := Rat.cast_pos.mpr h.aperture
  have pos' := mul_pos h.clear.pos pos
  have low := h.low high
  have left : g.lo * g.j ≤ L.hubWidth L.base := low.1.le.trans
    (le_hubWidth nn (Finset.mem_union_left _ g.left.property) (h.good.slot_x g.left.property) rfl)
  have right : g.lo * g.j ≤ L.hubWidth L.arm := low.2.le.trans
    (le_hubWidth nn (Finset.mem_union_right _ g.right.property)
      (h.good.slot_y g.right.property) h.good.hub)
  have := h.good.panels
  refine ⟨⟨Finset.sum_pos (fun _ _ => h.good.dim _) Finset.univ_nonempty, h.good.dim, h.twin.ne,
      h.good.legal,h.good.sane.ordinary,h.good.standard,?_,fun c _ => nn c,
      fun _ hc => h.good.strict hc false, fun _ hc => h.good.spread hc, ?_, h.good.spans⟩,
    rfl, rfl, rfl, rfl, ⟨pos,?_⟩, rfl⟩
  · intro c hc
    change c.1 ∈ ({g.pair.x,g.pair.y} : Finset _)
    rw [← h.twin.slots]
    exact Finset.mem_image.mpr ⟨c,hc,rfl⟩
  · intro z hz
    simp only [Link.Patch.slots,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact pos'.trans_le left
    · exact pos'.trans_le right
  · calc
      g.b.j ≤ g.lo * (g.site t).fuel * g.j := by
        simpa using mul_le_mul_of_nonneg_right h.clear.stock.le pos.le
      _ = (g.site t).fuel * (g.lo * g.j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min left right) h.good.fuel_pos.le
end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {g : Dial l a} {s : Script}
  {I : Type} {U : UFrame I} {x : Well l a U s} {k : Sticker I}

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma force {P : I → Prop} (h : ∀ᶠ i in U.f, P i) :
    ∃ e, e =ᶠ[U.f] id ∧ ∀ i, P (e i) := by
  classical
  obtain ⟨i, hi⟩ := h.exists
  refine ⟨fun j => if P j then j else i, h.mono fun _ hj => ite_eq_left hj, fun j => ?_⟩
  dsimp
  split <;> assumption

lemma Well.Month.stock {i t} (m : x.Month o D g k i t)
    (d : x.Dispatch k g.pair.face i) (nn : 0 ≤ k.fare)
    {ρ δ} (tune : g.Tuned t ρ) (hδ : 0 < δ) {t₀ : Terrain l fun _ => a}
    (near : ∀ c ∈ g.pair.face, dist (t.colors c) (t₀.colors c) < δ) :
    (x.book o g k).Stock (x.d.epoch.inn i) (x.stamp g k i) t (g.patch t₀ k.fare)
      ρ δ g.K (capacity g.pair.face k.fare) := by
  refine ⟨m.toRegistered, ?_, (fun _ => Tokens.pay_exp_lt_one),
    fun _ hb => interior_subset (m.approval.colors (d.frame.col hb)), d.load⟩
  obtain ⟨e,he,eq⟩ := force m.same
  refine ⟨e, he, m.part.slots, fun _ _ => rfl, eq,
    m.approval.match_self.2, tune, k.toll i, Finset.Subset.refl _, ?_,
    fun _ hb => (near _ (d.frame.col hb)).le, ?_⟩
  · intro b hb c hc j
    exact congrArg (fun z => zoomMicro ((x.d.tray (e j)).zoom z))
      ((d.lane hb).trans (d.lane hc).symm)
  · intro c _
    calc
      _ ≤ (k.fare c : ℝ) :=
        mul_le_of_le_one_left (Rat.cast_nonneg.mpr (nn c)) (sub_le_self _ hδ.le)
      _ ≤ ((k.toll i).width c : ℝ) := Rat.cast_le.mpr (d.bill c)
      _ = _ := Badges.width_real _ _

theorem Kindling.pavilion (service : Kindling D o l a) {ask} :
    Pavilion D o (s := s) ask g where
  annual := Dial.annual
  flash lic := lic.stageLight
  static lic := lic.static service
  uniform {t w ρ} h white high pos := by
    refine ⟨⟨h.cradle, _, h.fits_patch white.nonneg high, ρ, pos, g.K, h.day.1,
      capacity g.pair.face w⟩, ?_⟩
    intro I U x lic colors tune k orders eq δ hδ
    subst w
    obtain ⟨seasons, stat⟩ := lic.static service orders
    refine .of (averages_epoch x.d.epoch) ?_
    filter_upwards [lic.dispatch orders.1, seasons, stat,
      lic.pass.approval.months x.d.epoch hδ ρ] with i d se st ms
    obtain ⟨y,f,c⟩ := se.limit
    obtain ⟨_,sync,near⟩ := ms y c f
    refine ⟨_, _, (st y c f).stock d white.nonneg (sync.trans tune) hδ ?_⟩
    intro z hz
    rw [← colors z hz]
    exact near z hz

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
