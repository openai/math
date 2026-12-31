module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Calendar.PriceYear
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Budget

/-!
# Amounts in the year's coin, from era prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

open Budget

abbrev read (q : Calendar s h O H S T J) (t : T) (d : I → ℝ) : J → ℝ :=
  d ∘ q.when_ t

abbrev purse (q : Calendar s h O H S T J) (A : I → Tokens) (t : T) :=
  (q.reg A t).money

namespace Bid
variable (D : q.Bid k A) (z : q.Setup) {d : I → ℝ} {r : ℝ}

include D z

lemma min_annual (l : ∀ᶠ t in q.u.f, (q.purse A t).min (r * q.area t) (q.read t d)) :
    (q.coin A).min r d := by
  intro ε he
  apply z.year.mpr
  filter_upwards [l, D.tune, z.area] with t lt e ht
  filter_upwards [e, lt _ (mul_pos he ht)] with i hi li
  rw [hi, div_mul_eq_div_div, ← sub_le_iff_le_add, le_div_iff₀ ht, sub_mul]
  exact sub_le_iff_le_add.mpr li

lemma max_annual (l : ∀ᶠ t in q.u.f, (q.purse A t).max (r * q.area t) (q.read t d)) :
    (q.coin A).max r d := by
  intro ε he
  apply z.year.mpr
  filter_upwards [l, D.tune, z.area] with t lt e ht
  filter_upwards [e, lt _ (mul_pos he ht)] with i hi li
  rw [hi, div_mul_eq_div_div, div_le_iff₀ ht, add_mul]
  exact li


lemma pays_limit {f : T → ℝ} (lim : Tendsto (fun t => f t / q.area t) q.u.f (𝓝 r))
    (l : ∀ᶠ t in q.u.f, (q.purse A t).pays (q.read t d) (f t)) : (q.coin A).pays d r := by
  refine both (allMin fun x hx => D.min_annual z ?_) (allMax fun x hx => D.max_annual z ?_)
  · filter_upwards [l, z.area, lim.eventually (le_mem_nhds hx)] with t lt ht hi
    exact lowerMin (toMin lt) ((le_div_iff₀ ht).mp hi)
  · filter_upwards [l, z.area, lim.eventually (ge_mem_nhds hx)] with t lt ht hi
    exact raiseMax (toMax lt) ((div_le_iff₀ ht).mp hi)

lemma tiny (l : ∀ᶠ t in q.u.f, (q.purse A t).pays (q.read t d) 0) : (q.coin A).pays d 0 :=
  D.pays_limit z (f := fun _ => 0) (by simp only [zero_div]; exact tendsto_const_nhds) l

lemma max_era (k : (q.coin A).max r d) {x} (lt : r < x) :
    ∀ᶠ t in q.u.f, (q.purse A t).max (x * q.area t) (q.read t d) := by
  filter_upwards [z.year.mp (k _ (sub_pos.mpr lt)), D.tune, z.area] with t kt e ht
  intro ε he
  filter_upwards [kt, e] with i ki hi
  rw [hi, div_mul_eq_div_div, div_le_iff₀ ht, add_sub_cancel] at ki
  exact ki.trans (le_add_of_nonneg_right he.le)

lemma par_era (R : q.Bid j C) (e : Par (q.coin A) (q.coin C)) :
    ∀ᶠ t in q.u.f, Par (q.purse A t) (q.purse C t) := by
  filter_upwards [z.year.mp e, D.tune, R.tune, z.area] with t et a c ht
  filter_upwards [et, a, c] with i ei ai ci
  exact mul_right_cancel₀ ht.ne' (ai.symm.trans (ei.trans ci))

end Bid
end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
