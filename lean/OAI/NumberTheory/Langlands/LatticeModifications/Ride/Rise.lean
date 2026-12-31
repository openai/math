module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.RideBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceHarp
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceMorning
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceFreight

/-!
# Paying Sparks

When a morning occurs in an activated ride, it satisfies
solvency and regional fiscal rules; when plugged, its full
receipts can be read through the harps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ride
open Filter Mirror Epic

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}]
  (d : Ride H fit)

abbrev Train (g : d.I → Gear) (b : ∀ i, Book (g i).N Badge) :=
  ∀ i, Spark S (d.q i).vox (d.z i) (g i) (b i)

variable {d} {g : d.I → Gear} {b : ∀ i, Book (g i).N Badge}
  (k : d.Train g b)

structure Rise : Prop where
  base : d.Base
  allows : d.Allows g
  morning : Spark.Morning k d.U H d.f d.T d.t d.mask

abbrev wallet {Z σ} (L : Legend l d.y Z σ) :=
  Spark.wallet k d.U d.T (H.ore S) L

namespace Rise
variable {k} (u : Rise k)
include u

variable {A : Badges}

lemma solvent : Spark.Solvent k d.U d.T d.t (H.ore S) d.mask := by
  intro A e ne
  let site := fun i (_ : (d.T i).poses A) => ()
  let paid := u.morning.paid _ e ne
  have legit := u.base.legit site e
  refine paid.fiscal site legit (u.morning.mono e).good ?_
  have ok := paid.healthy site legit
  rw [← Spark.ship_eq_reg (t := d.t)] at ok ⊢
  exact fun _ deep => (u.base.constant_price site e u.allows ok deep).ge

variable {Z : Finset ℕ} {σ : Type} (L : Legend l d.y Z σ)

omit u [Serre.Available.{0}] in
private lemma ledger (k : d.Train g b) (A : Badges) :
    (Spark.ship k d.T d.t (H.ore S) A).crate (shop L A) d.U =
      (wallet k L A).crate :=
  Spark.ship_eq_reg _ _ _ _ _ _ _

lemma healthy (e : d.ok Z A) : (wallet k L A).crate.Healthy :=
  (Spark.Solvent.reg_fiscal u.solvent e.sub e.ne (fun _ => L.loc)).special.healthy

lemma fiscal {L : Legend l d.y Z σ} (hl : L.Honest) (e : d.ok Z A) (fare : d.Fare L A) :
    (wallet k L A).crate.Fiscal L.O (L.width d.t A) := by
  have ok := u.healthy L e
  rw [← ledger] at ok ⊢
  exact u.base.ship_fiscal hl e fare u.allows ok

lemma receipt (r : ∀ i, Spark.Harp (d.q i) (k i))
    (hr : ∀ᶠ i in d.U.f, (r i).Valid d.mask)
    (e : d.ok Z A) {a : L.O.Fee} (room : (wallet k L A).crate.Room a) :
    ∃ (E : _) (F : Shipment.Short (d.cap A) g),
      (wallet k L A).crate.Full a E ∧
      ((d.cap A).sound d.v).Shows (Shipment.enlarge d.v F) (d.still L A a) ∧
      ∀ᶠ i in d.U.f, ((r i).tuner A).sp (F i) = E i := by
  have ok := u.healthy L e
  rw [← ledger] at ok room ⊢
  obtain ⟨E,full,F,shows,eq⟩ := u.base.receipt L e.sub u.allows ok room
  refine ⟨E,F,full,shows,?_⟩
  filter_upwards [hr,eq] with i v eq
  rw [← v.sp _ e.sub]
  exact eq

end Rise
end OAI.NumberTheory.Langlands.LatticeModifications.Ride
