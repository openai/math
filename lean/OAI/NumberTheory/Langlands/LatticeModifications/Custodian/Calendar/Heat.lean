module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Adjust

/-!
# Heat passes to the year

`Market.revenue`: Honor criterion to year's toll, by slicing a
yearly tenant.
`Market.toll`: Adjust a flame's payer fee; shortfall control
and toll survive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

open Budget

abbrev button (q : Calendar s h O H S T J) (B : I → Tokens) (t : T) :=
  Move (g := q.gears t) ((q.books t).v (q.tag B t))

def Echo (q : Calendar s h O H S T J) {B : I → Tokens} (t : T)
    (x : Button M B) (w : q.button B t) :=
  ∀ᶠ i in (q.v t).f, Sync Spigot (x (q.when_ t i)) (w i)

abbrev PairReads (q : Calendar s h O H S T J) (A B C : I → Tokens) (t : T) :=
  ReadsMul (q.books t) (q.v t) (A ∘ q.when_ t) (B ∘ q.when_ t) (C ∘ q.when_ t)
    (q.tag A t) (q.tag B t) (q.tag C t)

lemma Bid.echo (D : q.Bid j B) (x : Button M B) : ∀ᶠ t in q.u.f, ∃ w, q.Echo t x w := by
  filter_upwards [D.reads] with t d
  exact get_sync (fun _ => Spigot) (fun i => ⟨tUnit (q.gears t i).N, 0⟩)
    (fun i => x (q.when_ t i)) d.page

variable {F : Battery M} {U : h.Cuts (cell B F)} {x : Button M B}


lemma Echo.earn {t} {w : q.button B t} (echo : q.Echo t x w)
    (e : q.Quote k A a t) (g : q.Quote (k+j) C c t) (rd : q.PairReads A B C t) :
    Earn (q.mul A B C t) w e.plate g.plate =ᶠ[(q.v t).f] q.read t (q.toll k A j B C x a c) := by
  filter_upwards [echo, e.sync, g.sync, rd] with _ y E G mul using (E.fee_eq G y mul).symm

namespace Market

variable (D : q.Market k A j B C)
include D

lemma revenue (ha : O.Valid a) (hb : O.Valid b) (hc : O.Valid c) {δ δ' r : ℝ}
    (honors : ∀ᶠ t in q.u.f,
      (q.reg A t).Honors (q.reg B t) (q.reg C t) (q.shelves t) (q.mul A B C t)
        (q.fee k a t) (q.fee j b t) (q.fee (k+j) c t)
        (δ * q.area t) (r * q.area t))
    (l : q.Leasing F U x)
    (short : (q.coin B).max δ' (q.shortfall j B b F U))
    (lt : δ' < δ) :
    (q.coin A).min r (q.toll k A j B C x a c) := by
  apply D.ctx.min_annual D.base
  filter_upwards [D.ctx.readout ha, D.buyer.readout hb, D.product.readout hc,
    D.matched.reads, D.buyer.trim U, D.buyer.echo x, honors, D.base.year.mp l,
    D.buyer.max_era D.base short lt]
  rintro t ⟨e⟩ ⟨f⟩ ⟨g⟩ rd ⟨W,sync⟩ ⟨w,echo⟩ warm ten bound
  refine minLe (warm _ _ _ e.full f.full g.full (q.sliceBattery F t) W w ?_ ?_)
    ((echo.earn e g rd).mono fun _ h => h.le)
  · filter_upwards [sync, echo, ten] with _ s y v using s.tenant y v
  · refine maxLe bound ?_
    filter_upwards [f.sync, sync] with _ f s using ((f.wr _).gap_eq s).ge

lemma raise_toll {c' r} (hc : O.Valid c) (hc' : O.Valid c') (le : c ≤ c')
    (rank : q.Rank x)
    (won : (q.coin A).min r (q.toll k A j B C x a c)) :
    (q.coin A).min r (q.toll k A j B C x a c') := by
  refine minTick won (D.par.pays (D.product.anti D.base hc hc' le)) ?_
  filter_upwards [rank] with i hr using fee_loss_right (g := h.gears i) hr ..

lemma toll (flame : q.Flame k A j B C a)
    (ha : O.Valid a) (hb : O.Live (q.z j B) b) : q.Toll k A j B C a b := by
  intro w hw ε he
  let r := w * O.gross (q.z k A) - ε
  have hr : r < w * O.gross (q.z k A) := sub_lt_self _ he
  obtain ⟨u, m, b₀, b', hu, hr', l₁, l₂, up, _, hb', margin⟩ :=
    adjust_slab (q.z k A) D.base.sound ha hb hw hr
  obtain ⟨δ, hd, honors⟩ := flame b' hb' ⟨m, margin⟩ u hu _ (sub_pos.mpr hr')
  rw [sub_sub_cancel] at honors -- under event
  refine ⟨δ/2, half_pos hd, ?_⟩
  intro F U x l short
  change q.Leasing F U x at l
  have hc := (ha.add hb'.valid).shift D.base.sound hu.le
  refine D.raise_toll hc ((ha.add hb.valid).shift D.base.sound hw.le) up (Lease.rank l)
    (D.revenue ha hb'.valid hc honors l ?_ (half_lt_self hd))
  apply maxTick short (D.buyer.anti_box D.base hb.valid hb'.valid (l₁.trans l₂) (Lease.light l))
  exact .of_forall fun i => le_trans (gap_triangle _ _ _) (add_comm _ _).le

end Market

lemma Reliable.files (z : q.Reliable) (buyer : q.Bid j B) (warm : q.Heats j B)
    (hb : O.Live (q.z j B) b) (rk : q.Rank x)
    (ca : ∀ k A C, q.Market k A j B C → q.Carried k A j B C b x)
    (fo : ∀ k A C, q.Market k A j B C → ∀ a, O.Live (q.z k A) a →
      q.Toll k A j B C a b → q.Fortune k A j B C a b x) : q.annual.Earns x j b where
  rank := z.toSetup.button rk
  clears k A C m ctx prod later := by
    obtain ⟨matched, fire⟩ := warm _ _ _ _ ctx prod later
    have D := z.market ctx buyer prod matched
    exact (z.post ctx).2.1.clears z.toSetup D.ctx D.product (ca _ _ _ D)
      (fun a ha => fo _ _ _ D a ha (D.toll (fire _ ha) ha.valid hb))

lemma Reliable.earns (z : q.Reliable) (buyer : q.Bid j B) (warm : q.Heats j B)
    (hb : O.Live (q.z j B) b) (c : q.Coupon j B b x) : q.annual.Earns x j b :=
  z.files buyer warm hb c.rank (fun _ _ _ D => c.carried D hb.valid) (fun _ _ _ _ _ _ => c.fortune)

end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
