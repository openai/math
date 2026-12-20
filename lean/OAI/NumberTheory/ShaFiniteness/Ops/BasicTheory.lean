module

public import OAI.NumberTheory.ShaFiniteness.Ops.Price

/-!
# Basic vertical price API

Includes the grid formula identifying the price (defined by extension)
with the HN optimizer for charges on any particular supporting grid.
The class bundles theorems to allow light imports.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable [TapeTheory] [FlagTheory.{1}]

namespace FS

/-- Single-square price assertions at an active prime. -/
structure Pricing {D : Script} (S : FS D) (p : Nat.Primes) : Prop where
  grid {g : Levels} {Q : VPlace D.K p → S.State} (h : ∀ v, g.Supports (Q v)) :
    S.price Q = S.gridPrice g Q
  gain {g : Levels} {Q : VPlace D.K p → S.State} (h : ∀ v, g.Supports (Q v))
      (B : S.tape.Hist) (X : S.states) :
    S.tape.deg B X + ∑ v, v.weight * pair (Q v) (indic X) ≤
      S.tape.deg (S.charges g Q ++ B) X + g.hi * len X
  law : Ops.CashLaw VPlace.weight Set.univ (S.price (p := p))
  act (Q : VPlace D.K p → S.State) (k : Gate) :
    S.price (fun v => gateAct S.motion k (Q v)) = gateAct S.motion k (S.price Q)
  zero : S.price (p := p) 0 = 0

end FS

class BasicPriceTheory : Prop where
  has {D : Script} (S : FS D) {p} (hp : Unram D.K p) : S.Pricing p

namespace FS

variable [BasicPriceTheory] {D : Script} (S : FS D) {p : Nat.Primes}
variable (hp : Unram D.K p)
include hp

lemma pricing : S.Pricing p := BasicPriceTheory.has S hp

lemma price_zero : S.price (p := p) 0 = 0 := (S.pricing hp).zero

lemma price_mono : Monotone (S.price (p := p)) :=
  fun _ _ => (S.pricing hp).law.mono (fun _ => trivial) (fun _ => trivial)

variable (Q R : VPlace D.K p → S.State)

lemma price_act (k) : S.price (fun v => gateAct S.motion k (Q v)) =
    gateAct S.motion k (S.price Q) :=
  (S.pricing hp).act Q k

lemma len_price : len (S.price Q) = ∑ v, v.weight * len (Q v) :=
  (S.pricing hp).law.trace (fun _ => trivial)

lemma price_shift (r : VPlace D.K p → ℝ) :
    S.price (fun v => shift (Q v) (r v)) = shift (S.price Q) (∑ v, v.weight * r v) :=
  (S.pricing hp).law.cash (fun _ => trivial) r

lemma dist_price_le : dist (S.price Q) (S.price R) ≤ ∑ v, v.weight * dist (Q v) (R v) :=
  (S.pricing hp).law.dist_le (fun _ => trivial) (fun _ => trivial)

lemma size_price_le : size (S.price Q) ≤ ∑ v, v.weight * size (Q v) := by
  simpa [S.price_zero hp, dist_origin] using S.dist_price_le hp Q 0

lemma size_price_const_le (x : S.State) : size (S.price (p := p) fun _ => x) ≤ size x :=
  (S.size_price_le hp _).trans_eq (by rw [← Finset.sum_mul, VPlace.sum_weight, one_mul])

lemma lipschitz_price : LipschitzWith 1 (S.price (p := p)) :=
  fun _ _ => (S.pricing hp).law.lipschitzOn (fun _ => trivial) (fun _ => trivial)

lemma continuous_price : Continuous (S.price (p := p)) :=
  (S.lipschitz_price hp).continuous

variable {Q} {g : Levels} (h : ∀ v, g.Supports (Q v))
include h

lemma price_grid : S.price Q = S.gridPrice g Q := (S.pricing hp).grid h

lemma raw_price :
    S.rawFlag (S.price Q) = shift (S.tape.price (S.charges g Q)) g.hi := by
  rw [S.price_grid hp h]
  exact S.raw_gridPrice _ _ hp

lemma cut_price' (t) :
    (cut (S.price Q) t : S.states).val = S.tape.hn (S.charges g Q) (g.hi - t) := by
  rw [← S.cut_rawFlag, S.raw_price hp h, cut_shift, S.tape.cut_price, neg_sub]

lemma nice_cut_price (t) : S.Nice (cut (S.price Q) t : S.states).val := by
  rw [S.cut_price' hp h]
  exact (S.stored_charges g Q hp).nice_hn _

lemma deg_charges_top' :
    S.tape.deg (S.charges g Q) ⊤ + g.hi = len (S.price Q) := by
  rw [← S.len_rawFlag, S.raw_price hp h, len_shift, S.tape.len_price, S.rate_raw, one_mul]

lemma le_deg_charges (X : S.states) :
    (∑ v, v.weight * pair (Q v) (indic X)) - S.tape.ht X ≤
      S.tape.deg (S.charges g Q) X + g.hi * len X := by
  simpa only [S.tape.deg_nil, neg_add_eq_sub, List.append_nil] using
    (S.pricing hp).gain h [] X

variable (hz : g.hi = 0)
include hz

lemma cut_price (t) :
    (cut (S.price Q) t : S.states).val = S.tape.hn (S.charges g Q) (-t) := by
  rw [S.cut_price' hp h, hz, zero_sub]

lemma deg_charges_top :
    S.tape.deg (S.charges g Q) ⊤ = len (S.price Q) := by
  simpa only [hz, add_zero] using S.deg_charges_top' hp h

lemma pair_le_deg_charge {X : S.states} (hX : S.Cheap X) :
    ∑ v, v.weight * pair (Q v) (indic X) ≤ S.tape.deg (S.charges g Q) X := by
  simpa only [hz, zero_mul, add_zero, hX.raw.ht, sub_zero] using S.le_deg_charges hp h X

end FS
end OAI.NumberTheory.ShaFiniteness
