module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotStage
import Mathlib.Algebra.Polynomial.Div

/-!
# Neville tree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


namespace Knot

open Polynomial Surf Finset

variable {n k : ℕ}

def bud (a : Fin n) (m : ℕ) : Tape n k :=
  fun b u => if b=a then (if u.val < m then bill n m * gap a ^ u.val else 0) else 0

lemma bud_read (a : Fin n) (m i : ℕ) :
    readout (bud (k := k) a m) i =
      ∑ u : Fin k, if u.val < m then
        gap a ^ u.val * C (lag n ^ m * θ (node a) i u.val) else 0 := by
  rw [readout, sum_eq_single a]
  · refine sum_congr rfl fun u _ => ?_
    rw [bud, ite_eq_left rfl]
    split
    · rw [map_mul, mul_comm (bill ..), mul_assoc]; rfl
    · exact zero_mul _
  · intro b _ ne
    simp [bud,ne]
  · simp


lemma bud_coeff (a : Fin n) {m : ℕ} (hm : m ≤ k) (i j : ℕ) :
    (taylor (node a) (readout (bud (k := k) a m) i)).coeff j =
      if j < m then lag n ^ m * θ (node a) i j else 0 := by
  rw [bud_read, Fin.sum_univ_eq_sum_range (fun u => if u < m then
    gap a ^ u * C (lag n ^ m * θ (node a) i u) else 0), map_sum, finsetSum_coeff]
  trans ∑ u ∈ range k, if j = u then
    (if u < m then lag n ^ m * θ (node a) i u else 0) else 0
  · refine sum_congr rfl fun u _ => ?_
    by_cases hu : u < m <;> simp [hu, gap, coeff_X_pow, -map_mul]
  · by_cases hj : j < m
    · simp [hj,hj.trans_le hm]
    · simp [hj]

lemma stage_leaf (g : Jig n) (a : Fin n) {m} (hm : m ≤ k) :
    Stage g k (.replicate m a) m := by
  refine ⟨bud a m, fun b u => ?_, fun i => ?_⟩
  · unfold bud
    split
    · split
      · rename_i hu
        refine ((Pack.jet (g.node_ok a) _).scale (g.lag_ok.pow _)).mono ?_
        rw [Jig.rate, add_mul _ g.e]
        gcongr; omega
      · exact Pack.zero
    · exact Pack.zero
  constructor
  · rw [← degree_taylor _ (node a), degree_lt_iff_coeff_zero]
    intro j hj
    rw [bud_coeff a hm, ite_eq_right (not_lt.mpr hj)]
  rw [tooth, Multiset.map_replicate, Multiset.prod_replicate, gap,
    X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]

  intro j hj
  rw [map_sub, coeff_sub, bud_coeff a hm, ite_eq_left hj, bill, taylor_mul, taylor_C,
    coeff_C_mul, theta, sub_self]


lemma stage_tree (g : Jig n) {s : Slots n} (hb : ∀ a, s.count a ≤ k)
    {m} (hm : s.card = m) : Stage g k s m := by
  induction m generalizing s with
  | zero =>
    rw [Multiset.card_eq_zero.mp hm]
    exact stage_empty
  | succ m ih =>
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
    by_cases pure : ∀ b ∈ s, b = a
    · have e := Multiset.eq_replicate_of_mem pure
      rw [hm] at e
      have h := hb a
      rw [e, Multiset.count_replicate, ite_eq_left rfl] at h
      exact e.symm ▸ stage_leaf g a h
    push Not at pure
    obtain ⟨b,hb',ne⟩ := pure
    have child {c} (hc : c ∈ s) : Stage g k (s.erase c) m :=
      ih (fun u => (Multiset.count_le_of_le u (Multiset.erase_le c s)).trans (hb u))
        (by rw [Multiset.card_erase_of_mem hc, hm]; rfl)
    exact stage_step ne.symm ha hb' (child ha) (child hb')

lemma Jig.weave (g : Jig n) (k : ℕ) :
    ∃ t : Tape n k, (∀ a u, Pack (g.rate*(n*k)) (t a u)) ∧
      ∀ i, i < n*k → readout t i = bill n (n*k) * X^i := by
  let s : Slots n := k • univ.val
  have hm : s.card = n*k := by simp [s, mul_comm]
  exact (stage_tree g (by simp [s]) hm).finish hm


def Jig.meter (g : Jig n) := g.rate + (g.e+1) + 1 + n

lemma Jig.lace (g : Jig n) (k : ℕ) : ∃ p : Lace n k, Good g.meter p := by
  obtain ⟨t,ht,read⟩ := g.weave k
  refine ⟨fun a u j => (t a u).coeff j, ?_, ?_⟩
  · intro i hi j
    have eq : (readout t i).coeff j = if i=j then lag n ^ (n*k) else 0 := by
      rw [read i hi, bill, coeff_C_mul, coeff_X_pow]
      simp [eq_comm]
    simpa only [readout, finsetSum_coeff, coeff_mul_C, part] using eq
  · intro i hi a j
    have tight := Bulk.sum _ (fun u => (ht a u j).mul ((g.node_ok a).theta i u.val))
    have pad : g.rate*(n*k) + (g.e+1)*i + k ≤ g.meter*(n*k) := by
      simp only [meter, add_mul, one_mul]
      refine (add_le_add (add_le_add le_rfl ?_) ?_).trans (Nat.le_add_right ..)
      · gcongr
      · exact Nat.le_mul_of_pos_left _ (Fin.pos a)
    exact ⟨(tight.mono pad).deg, (tight.mono pad).height⟩

lemma Jig.knots (g : Jig n) : Nonempty (Kit n) := by
  choose p hp using g.lace
  exact ⟨⟨g.meter, by unfold meter; omega, p, hp⟩⟩

end Knot
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
