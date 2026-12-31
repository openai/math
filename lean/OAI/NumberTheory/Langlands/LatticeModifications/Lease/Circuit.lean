module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Currency
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Limit

/-!
# Paid return transport, including both wages

Invoke with the renewal bridge (`RenewLaw`) and train driver
(`Whistle`); closures elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Cuisine Primetime Stereo Tide PIT Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {T : Theme I} {U : UFrame I} {T' : Theme J} {V : UFrame J}
variable {x : Years K T} {y : Years K T'} {t : Twin}
variable {m : T.Records} {n : T'.Records}


open Cuisine.Terminus

variable {z : Zoom t Z}
variable [GeneralizedBooleanAlgebra Z]
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {r : Recipe U (x.lamp m) Z} {v : Recipe V (y.lamp n) Z}
variable {k : Bool → XP.Narrow x} {e : Bool → XP.Narrow y}

local notation "X" => x.harbor U t.face m
local notation "fare" => Cart.wage (car t r k) (plan z)

private lemma capacity_limit (u) :
    Capacity z r k u ↔
      ∀ i q b b' Ω δ, z.lease i q b → z.lease (!i) q b' → z.allow i q b b' Ω δ →
        Limit X r Ω q ((fare i).cut q b) ((fare (!i)).cut q b') (u * δ) :=
  Iff.rfl

lemma PairRoom.capacity [Coast] (law : Whistle)
    {c} (a : PairRoom z p s r k) (tests : TestCap z r k c) : Capacity z r k c := by
  rw [capacity_limit]
  intro i q b b' Ω δ pose pose' allow
  have g := a.stop law
  intro _ _ _ _ ship
  exact g.purse.limit_of_sparse Ω ((g.circulates i).wide pose)
    ((g.circulates i).steady pose) ((g.circulates (!i)).steady pose') _
    (tests i q b b' Ω δ pose pose' allow) ship

lemma capacity_transport {c u u'}
    (f : Train (plan z) (car t r k) (car t v e) c)
    (calibrate : c * u = u') :
    Capacity z r k u ↔ Capacity z v e u' := by
  rw [capacity_limit, capacity_limit, ← calibrate]
  refine forall_congr' fun i => forall_congr' fun q => forall_congr' fun b =>
    forall_congr' fun b' => forall_congr' fun Ω => forall_congr' fun δ =>
      forall_congr' fun pose => forall_congr' fun pose' => forall_congr' fun _ => ?_
  rw [mul_assoc]
  exact f.limit i (!i) pose pose' Ω _

lemma treaty_transport {c u u'}
    (f : Train (plan z) (car t r k) (car t v e) c)
    (renew : Licence z r k ↔ Licence z v e)
    (calibrate : c * u = u') :
    PairTreaty z r k u ↔ PairTreaty z v e u' := by
  have i := income_transport f calibrate
  have c := carrier_transport f
  have d := capacity_transport f calibrate
  constructor
  · rintro ⟨l,y,h,w⟩
    exact ⟨renew.mp l, i.mp y, c.mp h, d.mp w⟩
  · rintro ⟨l,y,h,w⟩
    exact ⟨renew.mpr l, i.mpr y, c.mpr h, d.mpr w⟩

variable [Coast] (law : Whistle) (ferry : RenewLaw)
include law ferry

lemma PairHop.treaty {b : U.Branch V} {f : Shift x b y} {c u u'}
    (a : PairRoom z p s r k) (a' : PairRoom z q s v e)
    (h : PairHop z f c p q s r v k e)
    (calibrate : c * u = u') :
    PairTreaty z r k u ↔ PairTreaty z v e u' :=
  treaty_transport (h.along law a a').train (ferry.hop a a' h) calibrate

lemma PairStair.treaty {n : T.Records} {v : Recipe U (x.lamp n) Z} {u}
    (a : PairRoom z p s r k) (a' : PairRoom z p s v k)
    (h : PairStair z p s r v k) :
    PairTreaty z r k u ↔ PairTreaty z v k u :=
  treaty_transport (h.along law a a').train (ferry.stair a a' h) (one_mul u)

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
