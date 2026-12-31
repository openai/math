module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Unilateral
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Certified

/-!
# Credentials for using the specialization criterion

See `Qualified` and its lemmas. These give the standard
premises for the previous lemmas, at a session
with the qualifications used by PK.

* The kits (typeclass hypotheses, as in previous lemmas)
  are not discharged here.
* `stencil_iff_cut` wants `Vouches`, to be supplied at any Bond
  by `Day.vouches`, and an additional inertia hypothesis.
* `horizontal` also asks for attainment (PK premise).
* And, of course, to *deduce* specialization of a kernel, one
  must supply a proof of Stencil on that kernel, such as
  via `stencil_iff_cut` (at a Bond).

For the arithmetic coupon reading we give
Aura's credentials and leave their interpretation
to PK.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open scoped Ac
open ArithmeticIntersections Arith Supply Stereo Cuisine Tide Emission Anchor ArithmeticShtukas Choreo Pair.Illum Stamp
open Filter _root_.Topology

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {D : Daylight S}
  {I : Type} {U : UFrame I} {d : Deck U} {m : (P.seat.script.theme I).Records}

variable [Reamp.{0}]
variable (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)

variable [VelocityKit.{0}] [Serre.Available.{0}]

structure Qualified (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ) (D : Daylight S)
    (d : Deck U) (m : (P.seat.script.theme I).Records) : Prop where
  scene : P.Scene t θ j D
  rank : (P.pulp t).RankDeck θ.pair.face d m
  certified : (P.pulp t).Certified
  glow : Aura.Glow W D

namespace Qualified

variable (q : Qualified t θ j D d m)
include q

lemma ready : W.foundry.Ready := q.certified.shop
lemma key : P.seat.tailor.Key W.shop := q.certified.seat.key

section Prices
variable [SprintKit]

lemma price : priced P t U m (gemBuoy h x y) (1/P.vol^2) :=
  pearl_priced h x y q.ready q.key q.scene q.rank

lemma price_left : priced P t U m x.toBuoy (1/P.vol) :=
  left_price x q.ready q.key q.scene q.rank

lemma price_right : priced P t U m y.toBuoy (1/P.vol) :=
  right_price y q.ready q.key q.scene q.rank
end Prices

/-- Good years for a unary reading. -/
lemma unary [Lander.PrintedKit] {f : Face} (w : Pearl P.playing U m f) :
    ∀ᶠ i in U.f, Eligible w i ∧ (m i).Sound ∧
      (issueOne w i).Epic ∧
      (issueOne w i).ker = (model P).cut (tape P m _ (ordinary P m w.toBuoy) i) := by
  filter_upwards [eligible w, q.certified.left q.rank] with i ew sound
  exact ⟨ew, sound, quotient _ _ _ _ (q.key.quotes sound) ew.stock ew.plain⟩

lemma epic [Lander.PrintedKit] {f : Face} (w : Pearl P.playing U m f) :
    ∀ᶠ i in U.f, (issueOne w i).Epic :=
  (q.unary w).mono fun _ e => e.2.2.1

/-- Rank of the ordinary plan cut, in terrain units. -/
theorem plan_rank [Lander.PrintedKit] {f : Face} (w : Pearl P.playing U m f)
    {c : ℝ} (price : priced P t U m w.toBuoy c) (pos : 0 < c) :
    Tendsto (fun i => rk (ordinary P m w.toBuoy i) / unit P t m w.toBuoy i) U.f
      (𝓝 (len _ w.slate.full / c)) := by
  let turned : DomainLog P m w.toBuoy :=
    fun i => P.turn ((m i.1).plan (text w i.1))
  have s := unary_colength w (q.epic w) price pos turned (fun _ => ⊥) (by
    apply tendsto_const_nhds.congr'
    filter_upwards [q.unary w] with i e
    rw [curb_eq w e.1 (q.key.quotes e.2.1)]
    exact (dist_self _).symm)
  have h := (len (plan P U).cat).sb_add_quot (⊥ : Sb w.slate.full)
  rw [(len _).sb_bot,zero_add] at h
  erw [(plan P U).sub_bot,h] at s
  exact s.congr fun i => congrArg (· / _) (P.turn.rk_app _)

/-- Coupons: more general variant (given a joint Buoy). -/
theorem coupons {z : Buoy I W.bg.N.op} (focal : z.Focal (m.station U θ.pair.face))
    (high : (θ.high j).Wide z.fare) :
    Aura.Lit P t θ j d m z Set.univ ∧ Aura.Descent P t θ j U m z := by
  have hi := ((Tune.high_wide_iff q.scene.sky.pair _ _).mp high).2
  exact ⟨q.glow q.scene q.rank focal hi, Aura.Glow.descent q.glow q.scene q.rank focal hi⟩

theorem joint_coupons (high : (θ.high j).Wide (x.fare + y.fare)) :
    Aura.Lit P t θ j d m (gemBuoy h x y) Set.univ ∧ Aura.Descent P t θ j U m (gemBuoy h x y) :=
  q.coupons (joinedPearl h x y).valid.focal high

end Qualified

/-! Some further checks. -/

omit [VelocityKit] [Serre.Available] in
theorem Eligible.inventory {f : Face} {w : Pearl P.playing U m f} {i : I}
    (h : Eligible w i) (s : (m i).Sound) :
    (m i).tray.base (w.bag i) = (w.bag i).pay ∧ text w i ⊆ (m i).tray.sigils :=
  ⟨h.plain.base _, Badges.withZoom_mono (s.names.base_sub h.stock)⟩

variable {h x y} {Ω : Plaque S}

theorem Qualified.unique [Lander.PrintedKit] [SprintKit]
    (q : Qualified t θ j D d m) {a b}
    (ha : P.Stencil t θ j U m h x y Ω a) (hb : P.Stencil t θ j U m h x y Ω b) :
    a = b := by
  obtain ⟨a,rfl⟩ := kernel_surjective x y a
  obtain ⟨b,rfl⟩ := kernel_surjective x y b
  obtain ⟨p,ok,la⟩ := (stencil_iff_wrap q.ready q.key _).mp ha
  have lb := (stencil_iff_fixed q.ready q.key (q.price h x y) ok _).mp hb
  obtain ⟨_,sq⟩ := squares h x y q.ready q.key
  exact (sub_eq_iff _ _ _).mpr ((tendsto_congr' (sq.mono fun _ s => s.distance _ _)).mp
    (la.trans lb.symm))

open Almanac Aura

section Clip

omit [VelocityKit] [Serre.Available] [HaveSun] [Wires.ExtensionKit] [Reamp]

variable {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {b : Banner l a}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
  {placard : Placard o b T s} {p : Selections S o I}
  {record : b.Plaint (venues T)} {μ : ℝ}

abbrev clipped (placard : Placard o b T s) (p : Selections S o I) (record : b.Plaint (venues T)) :=
  fun i => (s i).actual S o (jx placard record i ⊓ p i _) (jy placard record i ⊓ p i _)

/-- Clipping yields representatives of exactly that coupon.
Use at any node: bilateral and fees from Descent, invests from Lit. -/
theorem tracks_clipped (h : Bilateral placard U p record)
    (fees : ∀ᶠ i in U.f, Proportionate T s B.gears i)
    (invests : placard.Invests U μ) (good : record.Good U Ω) :
    (actualTariff o T s U).Tracks (clipped placard p record) (placard.coupon U record) := by
  have g := invests.tracks good
  have le : ∀ᶠ i in U.f, clipped placard p record i ≤ placard.sale record i := .of_forall fun _ => by
    rw [coupon_sale]
    exact Shipment.freight_mono _ _ _ inf_le_left inf_le_left
  exact ⟨g.1.of_le le,((g.1.of_le le).tracks.eq_iff g).mpr (h.clip fees)⟩

end Clip

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
