module

public import OAI.NumberTheory.ShaFiniteness.Ops.BasicTheory
public import OAI.NumberTheory.ShaFiniteness.Ops.Space
public import OAI.NumberTheory.ShaFiniteness.Fee.Nonneg
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Operations on folded squares

Interface projecting actual models to abstract sites. `PriceTheory`
packages single-square results; `OpsTheory` adds compactness and twists.
As elsewhere these classes bundle theorems for light imports.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology

namespace Script
variable (D : Script)

lemma exists_active_ne (p : Nat.Primes) :
    ∃ q, Unram D.K q ∧ q ≠ p :=
  ((cofinite_unram D.K).and (eventually_cofinite_ne p)).exists

def otherPrime (p : Nat.Primes) := (D.exists_active_ne p).choose

lemma unram_otherPrime (p) : Unram D.K (D.otherPrime p) :=
  (D.exists_active_ne p).choose_spec.1

lemma otherPrime_ne (p) : D.otherPrime p ≠ p :=
  (D.exists_active_ne p).choose_spec.2

end Script

variable [TapeTheory] [FlagTheory.{1}]

class PriceTheory : Prop extends BasicPriceTheory where
  diag {D : Script} (S : FS D) {p} (hp : Unram D.K p)
      {x : S.State} (hx : Lives S.cheapLattice x) :
    S.price (p := p) (fun _ => x) = x
  asymptote {D : Script} (S : FS D) {p} (hp : Unram D.K p) (x : S.State) :
    Tendsto (fun t : ℝ => dil t⁻¹ (S.price (p := p) (fun _ => dil t x))) atTop (𝓝 x)
  inc {D : Script} (S : Model D) {p} (hp : Unram D.K p)
      {I J : Set ℕ} (h : Disjoint I J) (c d : VPlace D.K p → Chamber)
      (hc : ∀ v, (c v).On I) (hd : ∀ v, (d v).On J) :
    size (S.price (S.meter.eval ∘ c)) ^ 2 ≤
      pair (S.price (fun v => cadd (S.meter.eval (c v)) (S.meter.eval (d v))))
        (S.price (S.meter.eval ∘ c))

namespace Model
variable {D : Script} (S : Model D)

open Classical in
/-- Budget at a menu, charging only the valid fees for that menu. -/
def budget (M : Menu) (b : Fee D) : ℝ :=
  if b.Valid M then S.fee b else 0

lemma budget_valid {M} {b : Fee D} (h : b.Valid M) : S.budget M b = S.fee b :=
  ite_eq_left h

lemma budget_invalid {M} {b : Fee D} (h : ¬ b.Valid M) : S.budget M b = 0 :=
  ite_eq_right h

lemma budget_nonneg (M b) : 0 ≤ S.budget M b := by
  rw [budget]
  split
  · exact S.fee_nonneg b
  · exact le_rfl

variable [PriceTheory] {p : Nat.Primes}

lemma price_law (hp : Unram D.K p) :
    Ops.PriceLaw VPlace.weight S.meter (S.price (p := p)) where
  zero := S.price_zero hp
  lip := S.dist_price_le hp
  mono := S.price_mono hp
  cash := S.price_shift hp
  trace := S.len_price hp
  act Q g := by
    unfold Meter.act
    rw [S.action]
    exact S.price_act hp Q g
  diag z := PriceTheory.diag S.toFS hp (S.cheap_eval z)

/-- Abstract operations site associated to the model. -/
def site (hp : Unram D.K p) (M : Menu) :
    Ops.Site (V := VPlace D.K p) VPlace.weight (Fee D) where
  w_pos := VPlace.weight_pos
  w_sum := VPlace.sum_weight
  budget := S.budget M
  budget_nonneg := S.budget_nonneg M
  L := S.states
  total_one := S.total_states
  meter := S.meter
  price := S.price
  law := S.price_law hp
  price_inc := PriceTheory.inc S hp
  aux x := S.price (p := D.otherPrime p) fun _ => x
  aux_act x g := (S.price_law (D.unram_otherPrime p)).act (fun _ => x) g
  aux_size := S.size_price_const_le (D.unram_otherPrime p)
  aux_asymptote := PriceTheory.asymptote S.toFS (D.unram_otherPrime p)

end Model

class OpsTheory : Prop extends PriceTheory where
  space {D : Script} {p} (hp : Unram D.K p) {M : Menu} (hc : Countable M) :
    Ops.Space (fun w : Requested D M => w.val.site hp M)

end OAI.NumberTheory.ShaFiniteness
