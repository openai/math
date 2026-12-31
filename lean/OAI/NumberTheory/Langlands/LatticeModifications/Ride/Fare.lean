module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Gig
public import OAI.NumberTheory.Langlands.LatticeModifications.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Inlet

/-!
# The lens at home

Era activation claims per Legend.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ride

open Filter

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop} [Serre.Available.{0}] (d : Ride H fit)
  {Z : Finset ℕ} {σ : Type} (L : Legend l d.y Z σ)

def fee (A : Badges) (a : L.O.Fee) (x : d.U.Sky (d.r.poses A)) : ℝ :=
  limUnder x.f (fun e => a (L.loc e.2))

open Classical in
def still : d.box.Still L.O.S :=
  fun A a =>
    if hv : d.box.valid A then (d.box.surface A hv).env (d.r.Home d.U A) (d.fee L A a)
    else ⊥

lemma still_eq {A} (h : d.box.valid A) (a : L.O.Fee) :
    d.still L A a = (d.box.surface A h).env (d.r.Home d.U A) (d.fee L A a) := dite_eq_left h

structure Fare (A : Badges) : Prop where
  pay {a} : L.O.weak (L.width d.t A) a → 0 ≤ a →
    rk (d.still L A a) = L.O.pay (L.width d.t A) a
  leak {a b w} : L.O.leak (L.width d.t A) a b w → 0 ≤ a → 0 ≤ b →
    rk (d.still L A b) - rk (d.still L A a) ≤ w
  deep (h : d.box.valid A) {a} : a ∈ L.O.costs → ∀ k, 0 < k →
    (d.box.surface A h).env (d.r.Below d.U A k) (d.fee L A a) = d.still L A a

structure Welcome (T : Crystal.Tuning) : Prop where
  fare {A} : d.ok Z A → d.Fare L A
  gigs : (∃ A, d.ok Z A) →
    L.O.Heats (d.ok Z) (L.width d.t)
      (fun q => d.box.Gig Z (T.list L.O.dim) (d.ok Z) 1 (d.still L) q (fun _ => True))

def Housed (P : Legend.Patch l) (T : Crystal.Tuning) : Prop :=
  ∀ {Z σ} (L : Legend l d.y Z σ), P.OpenAt L d.t.venue → d.Welcome L T

end OAI.NumberTheory.Langlands.LatticeModifications.Ride
