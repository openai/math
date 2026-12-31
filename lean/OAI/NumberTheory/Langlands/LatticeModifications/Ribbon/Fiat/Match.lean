module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Fiat.Public
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Drum
public import OAI.NumberTheory.Langlands.LatticeModifications.Headwaters
public import OAI.NumberTheory.Langlands.LatticeModifications.Weak
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Live.OpenChest

/-!
# Staff pricing: on schedule

First issue on the stereo schedule.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Wall Supply Mandate Sleeve
set_option autoImplicit false
open AG _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
open scoped Flume
open LongBridge Lighthouse Rees

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}
    [Flume]
    [Serre.Available.{0}]
    (j : Jubilee P) (r : Cab M P) (a : Staff M)

namespace Fiat

omit [Serre.Available.{0}] in
lemma blanket {s : Spire l} {t : EaglePath s} {Ω} {σ : Summit t Ω} (w : σ.Waters)
    (u : t.D.A.Usable) {f : t.air.shape.Flare} (hf : Flame f) :
    Blanket σ f.toBrocade := by
  have v := w.usable u
  obtain ⟨g⟩ := w.epoch
  obtain ⟨_,k⟩ := hf.ready
  intro b c
  obtain ⟨c',p⟩ := hf.tour.portable t.D.A (σ.view b) c
  refine ⟨c',fun n => ⟨p n,k.trade _ _ _ v g,?_⟩⟩
  intro ν a i
  unfold Summit.crop
  rw [w.ledger]
  exact hf.jets σ.A v g w.forged a.toBalanced w.pos σ.F w.vetted w.pennant w.lift c' n i

variable {j r a}

lemma activated_of_schedule [Custodian.PrintingKit] (w : j.σ.Waters)
    (u : j.H.D.A.Usable) (s : Schedule j r a (office j r a)) :
    Activated j r a := by
  constructor
  intro f k b ray c n U e price clopen cost d pos reserve h hh
  obtain ⟨_,ready⟩ := k.ready
  have zero := discharge_zero f.toBrocade j.T.path.fan (f.dim.trans (two_mul _)) f.pos k.tips
  have main := staff_rail (b := b) (ray := ray) s (blanket w u k) zero
    (ready.trade j.H.D.A c n u j.H.k.epoch) clopen price cost pos reserve hh
  rwa [loss_debit _ _ w.sound.valid.air] at main

variable (j r a)

/-- Ledger inputs for `Activated` from one championship appointment. -/
structure Accord (paint : Worth.Paint S r.wheel) : Prop where
  bank : Clerk.Bank (j.Q r) paint
  stable : (j.Q r).Stable
  money : Wealth M
  route : j.Route
  loose : (j.duo r a).Loose
  cardX : (j.H.price false j.X).Good
  cardY : (j.H.price true j.Y).Good
  radiance :
    Lighthouse.Radiance (j.Q r) paint (left j r a) (right j r a) (j.duo r a)
      (j.envelope r a.z)
  polish : (j.envelope r a.z).Polish
  sales : ∃ u n, (season j r a.z paint u).Valid n ∧ ∀ k, j.σ.Selected (u k)

variable {j r a} {paint : Worth.Paint S r.wheel}

lemma Accord.activated [Custodian.PrintingKit] [BerryAPI]
    (w : j.σ.Waters) (u : j.H.D.A.Usable) (h : Accord j r a paint) :
    Activated j r a := by
  obtain ⟨sales,n,season,ok⟩ := h.sales
  refine activated_of_schedule w u {
    bank := ⟨_,h.bank⟩
    stable := h.stable
    money := h.money
    route := h.route
    card := fun | false => h.cardX | true => h.cardY
    valid := h.radiance.valid
    live := fun {_} _ {_} hz => hz.wlive h.loose
    ready := fun {b} pos {_} hz => (h.radiance.ready hz b ⟨pos,le_rfl⟩).toLive.good
    pays := payroll j r a.z paint w.sound h.polish season ok
    dispatch := ?_
  }
  intro b pos d x y yaw q z f hz
  have row := h.radiance.row hz b ⟨pos,le_rfl⟩
  cases d
  · exact ⟨row.left.yaw.live.valid,
      congrArg _ (booth_left (a := z) (j.Q r) (left j r a) (right j r a) rfl)⟩
  · exact ⟨row.right.yaw.live.valid,
      congrArg _ (booth_right (a := z) (j.Q r) (left j r a) (right j r a) rfl)⟩

end Fiat
end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
