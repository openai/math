module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Sew
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Accrue
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.TerminusInk
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Replay
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.BeaconProof
import OAI.NumberTheory.Langlands.LatticeModifications.StitchingTint
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Elevator
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene.SoloCred
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Voucher

/-!
# Stitchback

Promotion across record enlargements preserves the mirror thread tests:
characterize by accrual, which reads the **actual arithmetic mask**. Years
of a common sticker agree almost everywhere even at issue. Thus the annual
shares tests as well as earnings transfer both ways, and so we can sew.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay

open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide Stereo Anchor Almanac
open Filter _root_.Topology
open scoped Ac

section
variable {I : Type} {U : UFrame I}

private lemma exists_congr_ae {A B : I → Type} [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (u : ∀ᶠ i in U.f, A i = B i) {p : (∀ i, A i) → Prop} {q : (∀ i, B i) → Prop}
    (h : ∀ x y, (∀ᶠ i in U.f, x i ≍ y i) → (p x ↔ q y)) :
    (∃ x, p x) ↔ ∃ y, q y := by
  constructor
  · rintro ⟨x,a⟩
    have e : ∀ᶠ i in U.f, ∃ y : B i, x i ≍ y := u.mono fun i eq => by
      rw [← eq]; exact ⟨_,.refl _⟩
    obtain ⟨y,w⟩ := U.eventually_exists.mp e
    exact ⟨_,(h x y w).mp a⟩
  · rintro ⟨y,a⟩
    obtain ⟨x,w⟩ := U.eventually_exists.mp
      (show ∀ᶠ i in U.f, ∃ x : A i, x ≍ y i from u.mono fun i eq => by
        rw [eq]; exact ⟨_,.refl _⟩)
    exact ⟨_,(h x y w).mpr a⟩

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {D : Daylight S}

namespace Stamp

noncomputable section
variable (P)

/-- This year's shares test after putting on an arbitrary common suit.
Like Stereo.Louder, expose dependence on sigil, wheel and bill. -/
private def cost (y : P.Suit)
    (m : (P.seat.script.theme I).Records) (z : Buoy I W.bg.N.op)
    (i : I) :
    let s := (radio P m z i).shot
    ∀ (w : Sigils) (H : s.x.a.B.N),
      Mor (s.wire (W.foundry.lib.v w)) H → P.out.Cuts S w →
      Sb (s.eval (bipro (fun _ : Unit => s.aux ⊗ₒ H))) → ℝ :=
  let s := (radio P m z i).shot
  fun w H d p x =>
  let L := P.out.sys.op
  let glare := L.ten.cyl s.X (L.ten.cyl (W.foundry.ribbon.v w) (P.out.sys.toOp _ p))
  let feed := s.eval.map ((s.wire.mul (W.foundry.lib.v w) s.X).inv ≫ₐ
    (d ▷ₐ s.aux) ≫ₐ (tBraid ..).hom ≫ₐ bipro.incl (fun _ : Unit => s.aux ⊗ₒ H) ())
  dist (transport P y (s.port.tag (feed.pull x))) (y.direct.base glare)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Reamp] [Serre.Available] in
private lemma cost_eq {W : Type} {C : Ac} {F : W → C}
    {G : W → Type} {K : C → Type}
    (f : ∀ (w : W) (H : C), Mor (F w) H → G w → K H → ℝ)
    {w w' H H'} {d : Mor (F w) H} {d' : Mor (F w') H'}
    (e : w = w') (b : ArrowEq d d') {p : G w} {p' : G w'} {x : K H} {x' : K H'}
    (hp : p ≍ p') (hx : x ≍ x') : f w H d p x = f w' H' d' p' x' := by
  subst w'
  have := b.tgt
  subst H'
  rw [b.eq, eq_of_heq hp, eq_of_heq hx]

private abbrev bill (m : (P.seat.script.theme I).Records) (z : Buoy I W.bg.N.op)
    (i : I) :=
  P.seat.actor.bill (m i) (z.bag i)
end
end Stamp

open Stamp

variable {d d' : Deck U} {m n : (P.seat.script.theme I).Records}
  {y y' : P.Suit} {s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets}
  {s' : ((P.shadow t y').role d' ((P.pulp t).project n)).sheets}
  {z : Buoy I W.bg.N.op}

local notation "R" => Stamp.radio P m z
local notation "R'" => Stamp.radio P n z
local notation "X" => Years.harbor (P.seat.years I) U θ.pair.face m
local notation "Y" => Years.harbor (P.seat.years I) U θ.pair.face n

omit [VelocityKit] [Serre.Available] in
-- Through a common suit: shares amounts to Tendsto of `cost`.
private lemma shares (y : P.Suit)
    (bill : ∀ᶠ i in U.f, ArrowEq (Stamp.bill P m z i) (Stamp.bill P n z i))
    (e : ∀ᶠ i in U.f, word P m z i = word P n z i)
    {x : (R).Domain} {x' : (R').Domain} (hx : ∀ᶠ i in U.f, x i ≍ x' i)
    {p : DomainLog P m z} {p' : DomainLog P n z} (hp : ∀ᶠ i in (timing U).f, p i ≍ p' i) :
    Shares P U m z (neg P m z x) p ↔ Shares P U n z (neg P n z x') p' := by
  rw [shares_suit y, shares_suit y]
  apply tendsto_congr'
  change ∀ᶠ i in U.f, p ⟨i,()⟩ ≍ p' ⟨i,()⟩ at hp
  filter_upwards [e, bill, hp, hx] with i e b hp hx
  exact cost_eq (cost P y m z i) e b hp hx

private lemma invests (h : P.Curtain t θ j U d m y s)
    (a : z.Valid X) (hi : (θ.high j).Wide z.fare) :
    ∃ μ, (actual P t θ j m z).Invests (timing U) μ := by
  obtain ⟨_,g⟩ := h.booked.claim.resonates.audited z.toSticker ⟨hi,(h.valid_shadow a).focal⟩
  exact ⟨_,g.redeemed.invests⟩

-- Annual earnings transport by the replay lemma (both directions use this).
private lemma earned (h : P.Curtain t θ j U d m y s) (g : P.Curtain t θ j U d' n y' s')
    (a : z.Valid X) (b : z.Valid Y) (hi : (θ.high j).Wide z.fare)
    (e : ∀ᶠ i in (timing U).f, post P θ m z i = post P θ n z i)
    {p : DomainLog P m z} {p' : DomainLog P n z} (hp : ∀ᶠ i in (timing U).f, p i ≍ p' i)
    {Ω} (l : Earned P t θ j U m z Ω p) :
    Earned P t θ j U n z Ω p' := by
  obtain ⟨_,r⟩ := invests h a hi
  obtain ⟨_,s⟩ := invests g b hi
  have := h.booked.ci
  refine Replay.earns (φ := .id _) (f := θ.pair.face) ?_ r s l hp
  have w := a.focal.toLit.inFrame m.tray θ.pair.x θ.pair.y
  exact (e.and w).mono fun _ k => ⟨.refl ..,k.2,k.1⟩

-- Thus accrual matches both ways: tests passed by annual witnesses stay
-- passed if one copies the witnesses at almost all years.
private lemma transfers
    (h : P.Curtain t θ j U d m y s) (g : P.Curtain t θ j U d' n y' s')
    (a : z.Valid X) (b : z.Valid Y) (hi : (θ.high j).Wide z.fare)
    (e : climbs (P.seat.years I) m n U (z.batch X))
    (posts : ∀ᶠ i in (timing U).f, post P θ m z i = post P θ n z i)
    (bill : ∀ᶠ i in U.f, ArrowEq (Stamp.bill P m z i) (Stamp.bill P n z i))
    (Ω k) :
    P.Accrues t θ j U m z Ω k ↔ P.Accrues t θ j U n z Ω ((climb e).sub k) := by
  apply exists_congr_ae (U := U)
  · exact e.mono fun i u => congrArg Sb u
  intro x x' hx
  refine and_congr ?_ ?_
  · -- Table.vote is totalSub
    have v : (climb e).sub (((R).table U).vote x) = ((R').table U).vote x' :=
      ULPlan.rankedJump_push (C := fun i => ((X).H i).C) e a.holds hx
    exact (climb e).sub.injective.eq_iff.symm.trans
      ⟨v.symm.trans, v.trans⟩
  have w := posts.mono fun _ p => congrArg Shipment.w p
  apply exists_congr_ae (U := timing U)
  · exact w.mono fun _ => congrArg (P.out.Cuts S)
  intro p p' hp
  exact and_congr ⟨earned h g a b hi posts hp,
      earned g h b a hi (posts.mono fun _ => Eq.symm) (hp.mono fun _ => HEq.symm)⟩
    (shares y bill w hx hp)

variable [SprintKit] [Lander.PrintedKit]

private lemma Curtain.stocks (h : P.Curtain t θ j U d m y s)
    (v : P.Scene t θ j D) : h.Stocks := by
  intro C r b z a hi Ω
  apply (h.accrues_iff v a hi _ _ h.band).mp
  rcases b.back with ⟨rfl,book⟩ | ⟨_,_,f,c⟩
  · exact book.accrues v a hi Ω
  obtain ⟨_,sw,-⟩ := a.swell b.ready.xy
  exact (f.accrues_iff v a hi _ _ f.band).mpr (c _ hi sw a.holds Ω)

variable [Dust.ChartKit]

private lemma needle (f : Delight W D)
    (v : P.Scene t θ j D) (h : P.Curtain t θ j U d m y s)
    (g : P.Curtain t θ j U d' n y' s')
    (r : Rise U θ.pair.face m θ.pair.face n) :
    Needles h g := by
  refine ⟨h.stocks v, g.stocks v, ?_⟩
  intro z a b e hi Ω k
  have := h.booked.ci
  have p := ((v.patron h.rank).ready f.shoulder (f.backs v.vi h.rank).seated).2
  have q := ((v.patron g.rank).ready f.shoulder (f.backs v.vi g.rank).seated).2
  refine ((h.accrues_iff v a hi _ _ h.band).symm.trans
    (transfers h g a b hi e ?_ ?_ Ω k)).trans (g.accrues_iff v b hi _ _ g.band)
  · exact ((P.role d m).series θ.pair).extend_note r q θ.pair.x θ.pair.y a.focal.toLit
  · filter_upwards [p.keyed,p.sound,q.sound,r.larger,a.focal.allowed.valid,a.focal.plain]
      with i key s t big sub pl
    exact key.shiny.bill_agrees s t big sub pl

public theorem stitch [SqueezeKS]
    (p : Procurement W D) (f : Delight W D) : Stitchback W D where
  hem v h g r :=
    letI := f.solver
    hem_of_needles p v h g r (fun h g => needle f v h g r)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
