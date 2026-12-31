module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Mood
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Keep
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic

/-!
# Wax optimizer at a stationary tier

Stay, mood, fleck on the slot. If paid in a morning, the lease is
redeemable. In particular a query pass is optimal. Compare such a
cut to the plan, or to a larger aperture cut. Serves criterion POST.

We keep the two scales distinct: raw ranks are divided by the
terrain unit; after billing, ranks must be divided by marker unit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
open Terrain
variable {x : Qty} {A : I → Tokens}
    {j : ℕ} {z : ℚ}

omit [VelocityKit] [Wires.ExtensionKit] in
lemma lease_gains {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    {sites : I → Type} {c : Capsule C sites} {L : Lease c}
    {u k q} (g : L.Redeemable U u) (p : L.Redeems U u k) (h : L.job.Strong U u q)
    {d : I → ℝ} (e : ∀ i, c.unit i = d i) :
    Tendsto (fun i => gap (k i) (q i) / d i) U.f (𝓝 0) := by
  rw [← funext e]
  have w := p.1.rank.sub (g.redeems_inf p h).1.rank
  simp only [sub_self, ← sub_div] at w
  exact w

namespace Stay

variable (v : Stay h.plate U y)

abbrev Panels (A : I → Tokens) := ∀ n, m.outpost.Cuts S (v.letters A n)

def Soft (u w : v.Panels A) :=
  Tendsto (fun n => gap (u n) (w n) / v.scale A n) U.f (𝓝 0)

abbrev lease (φ : Fleck (fun i => (v.T i).venue) j)
    (t : Terrain l y) (A : I → Tokens) (i : I) :=
  Terrain.lease m.outpost v.T t v.zoom (A i).pay φ

/-- Mood at i, yaw z, with the assay office open. -/
structure Shift (φ : Fleck (fun i => (v.T i).venue) j)
    (x : Qty) (z : ℚ) (A : I → Tokens) (i : I) (t : Terrain l y) : Prop
    extends v.Mood x A i t where
  slots : v.g.slots = {j}
  cased : φ.Cased (v.inner i)
  takes : (v.lease φ t A i).Redeemable (v.inner i) z


abbrev labels (_ : Stay h.plate U y) := ∀ (_ : I) w, m.outpost.Cuts S w

abbrev unfoldYear (k : v.labels) (A) : v.Panels A := fun n => k n _

abbrev WaxAt (φ : Fleck (fun i => (v.T i).venue) j) (z : ℚ) (u : v.Panels A) (i) :=
  Query.Pass (v.inner i).f
    (fun n => wax m.outpost (v.T n) φ.blot (φ.center n) z (v.letters A n)) u

variable {v} {φ : Fleck (fun i => (v.T i).venue) j}

namespace Shift
variable {i : I} {t : Terrain l y} (g : v.Shift φ x z A i t)
include g

lemma strong :
    (v.lease φ t A i).job.Strong (v.inner i) z (fun n => v.plan n (v.lot A i n)) :=
  Station.lease_strong _ g.cased (g.toMood.slots.trans g.slots)
    g.earns.hits g.takes.pos

lemma wax_iff (k : v.labels) :
    v.WaxAt φ z (v.unfoldYear k A) i ↔
      (v.lease φ t A i).Redeems (v.inner i) z (fun n => k n (v.lot A i n)) := by
  refine Iff.trans ?_ (pass_wax g.takes _)
  apply forall_congr'
  intro _
  apply eventually_congr
  filter_upwards [g.lot] with n hn
  dsimp only [unfoldYear]
  rw [hn]


lemma achieves (k : v.labels) (wk : v.WaxAt φ z (v.unfoldYear k A) i) (q)
    (qs : (v.lease φ t A i).job.Strong (v.inner i) z q) :
    Tendsto (fun n => gap (k n (v.lot A i n)) (q n) / v.billUnit n (v.lot A i n))
      (v.inner i).f (𝓝 0) := by
  exact lease_gains g.takes ((g.wax_iff k).mp wk) qs (prize_unit _ _ _ _ _)

lemma wins (k : v.labels) (wk : v.WaxAt φ z (v.unfoldYear k A) i) (q : v.labels)
    (qs : (v.lease φ t A i).job.Strong (v.inner i) z (fun n => q n (v.lot A i n))) :
    Tendsto (fun n => gap (k n (v.letters A n)) (q n (v.letters A n)) / v.scale A n)
      (v.inner i).f (𝓝 0) :=
  (g.achieves k wk _ qs).congr' <| g.lot.mono fun n hn => by dsimp; rw [scale, hn]

end Shift
end Stay

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
    {v : Stay h.plate U y} {φ : Fleck (fun i => (v.T i).venue) j} {a : ℚ}

namespace Permit
variable (g : Permit D c h)
include g


lemma takes {T : I → Terrain l y} {t : Terrain l y} {z : I → Badge → ℕ}
    {A : Badges} {φ : Fleck (fun i => (T i).venue) j} {a u : ℝ}
    (f : Fits A.face t) (d : D.Morn U T t z A φ a) (e : u ∈ Set.Ioo 0 a) :
    (lease m.outpost T t z A φ).Redeemable U u := by
  have := (d.flight.big _ d.nonempty.choose_spec).ci
  obtain ⟨_,hc⟩ := g.settles f d
  exact hc.redeemable e

lemma shift {i t} (r : v.Mood x A i t) (m : Morning D (v.inner i) v.T v.g φ a)
    (dawn : XP.Live v.g a x z) (p : 0 < z) :
    v.Shift φ x z A i t := by
  obtain ⟨_,e,d⟩ := m.morn r.on r.mild (r.climate.mono r.on.face) (r.live m.pos.le dawn)
  obtain ⟨_,c⟩ := d.firstLight
  exact ⟨r,m.slots,c.cased d.native,g.takes (r.fits.mono r.on.face) d ⟨Rat.cast_pos.mpr p,e⟩⟩

variable (morn : Morning D U v.T v.g φ a)
    (u : Load v.d v.g x A) (dawn : XP.Live v.g a x z) (p₀ : 0 < z)
include morn u dawn p₀


lemma shifts : ∀ᶠ i in U.f, ∃ t, v.Shift φ x z A i t := by
  filter_upwards [v.mood u dawn.white, morn.epoch v.d.epoch]
  rintro i ⟨t,r⟩ m
  exact ⟨t,g.shift r m dawn p₀⟩

lemma soft_plan (k : v.labels) (wk : WaxYears v.d v.T φ z (v.unfoldYear k A)) :
    v.Soft (v.unfoldYear k A) (v.unfoldYear v.plan A) := by
  apply tendsto_epoch v.d.epoch
  filter_upwards [g.shifts morn u dawn p₀, wk]
  rintro i ⟨_,s⟩ w
  exact s.wins k w v.plan s.strong

lemma soft_wax {z' : ℚ} (e : z ≤ z')
    (k k' : v.labels) (wk : WaxYears v.d v.T φ z (v.unfoldYear k A))
    (wk' : WaxYears v.d v.T φ z' (v.unfoldYear k' A)) :
    v.Soft (v.unfoldYear k A) (v.unfoldYear k' A) := by
  apply tendsto_epoch v.d.epoch
  filter_upwards [g.shifts morn u dawn p₀, wk,wk']
  rintro i ⟨t,s⟩ w w'
  apply s.wins k w k'
  have s' : (v.lease φ t A i).job.Strong (v.inner i) z' (fun n => k' n (v.lot A i n)) := by
    apply ((wax_pass_iff _ _ _ _ _ _ _ _ _).mp ?_).1
    intro n
    filter_upwards [w' n, s.lot]
    intro j h hj
    dsimp only [Stay.unfoldYear] at h
    rw [hj] at h
    exact h
  exact s'.smaller (Rat.cast_le.mpr e)

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.KH
