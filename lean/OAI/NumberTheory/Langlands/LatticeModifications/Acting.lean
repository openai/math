module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Transmit
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Service

/-! # A single activation -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Mirror Custodian Crystal

universe u

namespace Ride

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}]
  (d : Ride H fit)

open Boiler

variable {d} {Z : Finset ℕ} {M : Type u} {g : d.I → Gear} {b : Books g}
  {k : d.Train g b} {site : d.Seat Z M} {W : Wallet d.U g M b} {pic : d.box.Still M}
  {A B C : Badges}
  (pact : d.Recording k site W pic)

variable [BroadcastKit.{u}] [ServiceKit.{u}]

include pact in
lemma Recording.griddle {L : Shelves g} (stock : ∀ᶠ i in d.U.f, Stock (L i))
    (n : ℕ) (hn : n = Fintype.card (S.Pegboard Z)) (pos : 0 < n)
    {T act q times} (t : Tunes T)
    (gig : d.box.Gig Z T (d.ok Z) act pic q times)
    {h : ℝ} (hp : 0 < h) (time : times h)
    (w : CatWords A B C) (lag : Terrain.Behind d.U d.z B A)
    {a c m N} (p : q.plays A a m) (s : q.plays B c 1) (z : q.plays C (a+c) N)
    (ml : 1 ≤ m)
    (ra : (W A).crate.Room (a+h • act))
    (rc : (W B).crate.Room (c+h • act))
    (rz : (W C).crate.Room (a+c+h • act)) :
    (W A).Griddle (W B) (W C) L (b.mul A B C) n (temp n T)
      a (a+h • act) c (c+h • act) (a+c+h • act) h m (q.budget / n.factorial) := by
  subst n
  have oa := gig.sound.ok_of p
  have oc := gig.sound.ok_of z
  have bows := BroadcastKit.solos pact.broadcast pos t gig w (dominates oc w lag)
    p s z ml hp time ra rc rz
  rw [Hum.vol,one_pow,div_one,← mul_div_assoc,mul_one] at bows
  refine bows.griddle stock (pact.fiscal oa) (pact.par oa oc w lag) ?_ ra hp.le (gig.sound.pos p).le
  obtain ⟨-,r,d,b⟩ := ra
  exact ⟨gig.sound.nonneg p,r,d,fun x =>
    le_trans (le_add_of_nonneg_right (mul_nonneg hp.le (gig.active_range x).1)) (b x)⟩

lemma act {T} (box : Fleet.BoxLaw.{0} H T) :
    Act.{u} d (fun n => temp n (T.list n)) := by
  intro g b k Z M site W pic L q act h pact stock sound range pos scores n hp A B C a c m N w lag
  obtain ⟨tent,issues⟩ := box l
  obtain ⟨B,b,f⟩ := d.friends (Z := Z)
  obtain ⟨K,gc,hw,s⟩ := scores tent B b
  exact pact.griddle stock _ rfl hp (T.tunes n)
    ((d.license issues).gig f gc hw sound range s) pos rfl w lag

end Ride

lemma acting [Boiler.BroadcastKit.{u}] [ServiceKit.{u}] : ActKit.{u} :=
  ⟨fun T => ⟨fun n => Boiler.temp n (T.list n),fun _ => Boiler.temp_pos _ _,
    fun box d => Ride.act (d := d) box⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications
