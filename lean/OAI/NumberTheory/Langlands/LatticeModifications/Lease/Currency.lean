module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Tram
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Carriage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Sparse

/-!
# Income and carrier along the lease train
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

lemma income_earn (u) :
    Income z r k u ↔ ∀ i q b, z.lease i q b → ∀ Ω,
      Earn X (fare i) q b Ω (royalty z i u q b Ω) := by
  simp only [car_wage]
  constructor
  · intro h i q b pose Ω a y d c s
    exact h i pose s Ω
  · intro h i q b a y d c pose s Ω
    have val := h i q b pose Ω s
    exact val

lemma income_transport {c u u'}
    (f : Train (plan z) (car t r k) (car t v e) c) (calibrate : c * u = u') :
    Income z r k u ↔ Income z v e u' := by
  rw [income_earn,income_earn]
  apply forall_congr' fun i => forall_congr' fun q => forall_congr' fun b =>
    forall_congr' fun pose => forall_congr' fun Ω => ?_
  rw [f.earn i pose]
  simp only [royalty,← calibrate,mul_assoc]

private lemma portion_term (i q b Ω a) :
    Terminus.portion X r Ω q ((fare i).cut q b) a =
    Lease.portion z r k i Ω q b a := by
  rw [car_wage]
  rw [Lease.portion_eq]
  exact portion_cut (x := X) (Lease.salary z r k i) ..

lemma carrier_cover :
    Carrier z r k ↔ ∀ i,
      Coverage X r (fare i) (fare (!i)) (fun Ω q b d => z.cross i q b d Ω) := by
  simp only [Carrier,Coverage,Insured,portion_term]
  exact ⟨fun h i Ω q b d => @h i q b d Ω, fun h i q b d Ω => @h i Ω q b d⟩


lemma carrier_transport {c}
    (f : Train (plan z) (car t r k) (car t v e) c) :
    Carrier z r k ↔ Carrier z v e := by
  rw [carrier_cover,carrier_cover]
  apply forall_congr' fun i => ?_
  exact f.covers i (!i) _

variable [Coast] (law : Whistle)
include law

lemma PairRoom.carrier (a : PairRoom z p s r k) (tests : Samples z r k) :
    Carrier z r k := by
  rw [carrier_cover]
  intro i
  have g := a.stop law
  apply coverage_of_sparse g.purse _ (g.circulates i) (g.circulates (!i))
  intro Ω q b d
  exact tests i q b d Ω

lemma PairRoom.uniform (a : PairRoom z p s r k) (i) :
    (Lease.salary z r k i).Uniform (m.station U t.face) := by
  rw [← car_wage]
  intro w b A _ _ _ B _ _ pose u v Ω
  have g := a.stop law
  exact Bank.uniform_share g.purse (g.circulates i) Ω pose u v

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
