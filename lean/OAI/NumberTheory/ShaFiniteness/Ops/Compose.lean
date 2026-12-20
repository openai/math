module

public import OAI.NumberTheory.ShaFiniteness.Ops.Gains

/-!
# Composing simple charges

For cheap charges at the same prime, local heater composition gives
the bid of the sum by charging the second after the first. For charges
at different primes, the gain of the second is simply independent of
the first.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR

private lemma idx_both {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (K L : T.Lat) (s) :
    U.idx (K.down s) (L.down s) = U.idx K L := by
  have a := U.idx_add K (K.down s) (L.down s)
  have b := U.idx_add K L (L.down s)
  rw [U.idx_down] at a b
  linarith

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : FS D)

lemma heat_cadd (u) {x y : S.State} (hx : SimpleOn S.cheapLattice x)
    (hy : SimpleOn S.cheapLattice y) :
    (S.heater u).heat (cadd x y) 0 =
      (S.heater u).heat y ((S.heater u).heat x 0) :=
  (S.heater u).heat_cadd hx hy S.basis_cheap.1
    (fun _ ha _ hb => S.tape.red_cheap u ha hb)

variable {p : Nat.Primes}
variable {Q R : VPlace D.K p → S.State} {g : Levels}

lemma bid_cadd (h : ∀ v, g.Supports (Q v))
    (hQ : ∀ v, SimpleOn S.cheapLattice (Q v))
    (hR : ∀ v, SimpleOn S.cheapLattice (R v)) (X) :
    S.bid (fun v => cadd (Q v) (R v)) X =
      S.bid Q X + S.gain R (S.charges g Q) X := by
  rw [bid, bid, add_assoc]
  congr 1
  rw [gain, gain, gain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add]
  congr 1
  rw [rise, rise, rise, ← List.append_nil (S.charges g Q), S.lat_charges h,
    S.tape.lat_nil, S.heat_cadd _ (hQ _) (hR _),
    Heater.heat_down _ (hR _).simple, idx_both, add_comm,
    Tower.Sub.idx_add]

lemma le_bid_cadd (hQ : ∀ v, SimpleOn S.cheapLattice (Q v))
    (hR : ∀ v, SimpleOn S.cheapLattice (R v)) (X : S.states) :
    S.bid Q X + ∑ v, v.weight * pair (R v) (indic X) ≤
      S.bid (fun v => cadd (Q v) (R v)) X := by
  obtain ⟨g,h⟩ := exists_common_levels (fun v => (hQ v).simple)
  rw [S.bid_cadd h hQ hR]
  exact add_le_add le_rfl (S.le_gain (fun v => (hR v).simple) _ X)

lemma gain_le_rev (h : ∀ v, g.Supports (Q v))
    (hQ : ∀ v, SimpleOn S.cheapLattice (Q v))
    (hR : ∀ v, SimpleOn S.cheapLattice (R v))
    {T : VPlace D.K p → S.State}
    (hT : ∀ v, SimpleOn S.cheapLattice (T v))
    (hr : ∀ v, cadd (cadd (Q v) (R v)) (T v) = Q v)
    (X : S.states) :
    S.gain R (S.charges g Q) X ≤ -∑ v, v.weight * pair (T v) (indic X) := by
  have k := S.le_bid_cadd (fun v => (hQ v).cadd (hR v) S.basis_cheap.1) hT X
  rw [S.bid_cadd h hQ hR, funext hr] at k
  linarith

lemma gain_far {q : Nat.Primes} (hpq : p ≠ q)
    (R : VPlace D.K p → S.State) (g : Levels) (T : VPlace D.K q → S.State) (X) :
    S.gain R (S.charges g T) X = S.gain R [] X := by
  unfold gain
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [rise, rise, ← List.append_nil (S.charges g T),
    S.lat_charges_else _ _ _ (v := ⟨p,v⟩) hpq]

lemma gain_nil_le_rev (hQ : ∀ v, SimpleOn S.cheapLattice (Q v))
    (hR : ∀ v, SimpleOn S.cheapLattice (R v))
    (hr : ∀ v, cadd (Q v) (R v) = 0) (X : S.states) :
    S.gain Q [] X ≤ -∑ v, v.weight * pair (R v) (indic X) := by
  have k := S.le_bid_cadd hQ hR X
  have e : (fun v => cadd (Q v) (R v)) = 0 := funext hr
  rw [e, S.bid_zero, bid] at k
  linarith

end OAI.NumberTheory.ShaFiniteness.FS
