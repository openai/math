module

public import OAI.NumberTheory.Langlands.LatticeModifications.Act
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint

/-!
# Spark transmitter

Match the actual wallet, pack-year ambient price meters and
recorded photos. Harps provide the tensor-pair matching law.
-/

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

section
omit [Serre.Available.{0}]

lemma fast (a : d.ok Z A) (j : Z) : ∃ f, d.r.Fast d.U A j f :=
  (d.valid.sub a.sub).flight.fastest (by rw [a.slots]; exact j.property)

open Finset in
lemma dominates (c : d.ok Z C) (w : CatWords A B C) (lag : Terrain.Behind d.U d.z B A) :
    BoxOffice.Dominates d.r d.U Z A C := by
  intro j
  obtain ⟨f,h⟩ := fast c j
  refine ⟨_,h,?_⟩
  obtain ⟨m,s⟩ := Badges.mem_atSlot.mp h.1
  rw [← w.eq] at m
  rcases mem_union.mp m with m | m
  · exact m
  obtain ⟨a,ha,t⟩ := lag j (mem_image.mpr ⟨_,m,s⟩)
  have u := t f (Badges.mem_atSlot.mpr ⟨m,s⟩)
  obtain ⟨aA,s'⟩ := Badges.mem_atSlot.mp ha
  by_cases e : a = f
  · exact e ▸ aA
  exact (u.asymm (h.2 a (Badges.mem_atSlot.mpr ⟨w.left aA,s'⟩) e)).elim

end

namespace Recording
include pact

lemma fiscal (a : d.ok Z A) : (W A).Fiscal (d.t.sched.harvest A) := by
  rw [pact.payer A a]
  exact pact.rise.journal_fiscal a.sub a.ne

lemma par (a : d.ok Z A) (c : d.ok Z C)
    (w : CatWords A B C) (lag : Terrain.Behind d.U d.z B A) :
    Par (W A).money (W C).money := by
  have h := pact.rise.morning.good
  rw [pact.payer A a,pact.payer C c]
  exact (Spark.reg_bounty _ h a.sub).trans
    (EventuallyEq.trans (lag.bounty w (d.valid.sub c.sub) ..) (Spark.reg_bounty _ h c.sub).symm)

section
open scoped Ac
variable (r : ∀ i, Spark.Harp (d.q i) (k i))
  (hr : ∀ᶠ i in d.U.f, (r i).Valid d.mask)
  (a : d.ok Z A) {X : Register d.U g M (fun i => (b i).v A)}
  (e : X = d.journal (site a.slots) k)

omit pact in
/-- Transport the actual tuner to the register. -/
private def dial (i) :
    Tone.Tuner (r i).clef (X.amb i) ((d.box.aerial A).bundle i) :=
  e.symm ▸ (r i).tuner A

include hr

omit pact in
private lemma meter :
    ∀ᶠ i in d.U.f,
      X.money.unit i = (d.box.aerial A).unit i * len _ (win 1 (dial r a e i).pad) := by
  subst X
  filter_upwards [hr] with i h
  change 1 * (((k i).stamp A).factor * _) = _
  rw [one_mul, mul_comm, h.factor A a.sub]
  congr 1
  rw [Terrain.unit_withZoom]
  exact (Reserve.top_unit ..).symm

private lemma receipt {f} (room : X.crate.Room f) :
    ∃ E, ∃ R : ∀ i, Sb (win (g i).c.W ((d.box.aerial A).bundle i)),
      X.crate.Full f E ∧
      ((d.box.aerial A).sound d.v).Shows (fun i => (slit (d.box.aerial A) d.v g i).push (R i))
        (pic A f) ∧ ∀ᶠ i in d.U.f, (dial r a e i).sp (R i) = E i := by
  subst X
  have v := pact.rise.base.valid A a.sub
  rw [pact.photo A a f v]
  obtain ⟨E,full,R,shows,eq⟩ := (pact.rise.prints a.sub a.ne (v := v) room).capture
  refine ⟨E,R,full,shows,?_⟩
  filter_upwards [hr,eq] with i h eq
  change ((r i).tuner A).sp _ = _
  rw [← h.sp A a.sub]
  exact eq

private lemma link (a' : d.ok Z B) (c : d.ok Z C)
    {Y P} (e' : Y = d.journal (A := B) (site a'.slots) k)
    (e'' : P = d.journal (A := C) (site c.slots) k) (w : CatWords A B C) :
    ∃ p, X.Blend Y P (b.mul A B C) p ∧
      ∃ φ : ∀ i, IsoA (dial r c e'' i).pad ((dial r a e i).pad ⊗ₒ (dial r a' e' i).pad),
        ∀ᶠ i in d.U.f, (dial r a e i).Matches (dial r a' e' i) (dial r c e'' i)
          (p i) ((d.box.split w).send i) (φ i) := by
  subst X Y P
  refine ⟨(fun i => (k i).amb.mul A B C),?_,(fun i => (r i).pad w),?_⟩
  · have h := (pact.rise.morning.mono c.sub).good
    refine Spark.reg_blend _ _ _ h w (a.slots.trans c.slots.symm).le
      (a'.slots.trans c.slots.symm).le _ (Eventually.of_forall fun i v => ?_)
    have key (D : Finset ℕ) (y : D = Z) (e : D = C.slots) :
        site y i (v.restrict e.le) = site c.slots i v := by
      cases e.symm
      rfl
    exact ⟨key _ _ (a.slots.trans c.slots.symm),key _ _ (a'.slots.trans c.slots.symm)⟩
  exact hr.mono fun i h => h.matches' w c.sub
end

lemma broadcast : Broadcast d.box W Z (d.ok Z) pic := by
  obtain ⟨r,hr⟩ := pact.plugged
  refine ⟨{
    sigma A _ := d.t.sigma A
    width := d.width
    fits := pact.rise.allows
    fast _ := Ride.fast
    fiscal _ a := ⟨_,pact.fiscal a⟩
    scale := ?_
    clef i := (r i).clef
    tuner A a := dial r a (pact.payer A a)
    split := ?_
    meter _ a := meter r hr a _
    receipt _ a := pact.receipt r hr a _
    link a b c := pact.link r hr a _ b c _ _
  }⟩
  · intro A a
    rw [pact.payer A a]
    exact fun _ => rfl
  · intro A a
    rw [pact.payer A a]
    exact pact.rise.morning.good.mono fun i h => h.epi A a.sub

end Recording
end Ride
end OAI.NumberTheory.Langlands.LatticeModifications
