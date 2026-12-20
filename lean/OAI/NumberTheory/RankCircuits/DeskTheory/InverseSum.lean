module

public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Real Filter PNT
open scoped Topology

namespace Reciprocal

def window (x y t : ℝ) := ∑ p ∈ primesOC (t+x) (t+y), logp p / p.val

variable {x y z : ℝ}

lemma add (xy : x ≤ y) (yz : y ≤ z) (t : ℝ) :
    window x z t = window x y t + window y z t := by
  have join : primesOC (t+x) (t+z) =
      primesOC (t+x) (t+y) ∪ primesOC (t+y) (t+z) := by
    ext p
    simp only [Finset.mem_union,mem_primesOC]
    constructor
    · intro h
      rcases le_or_gt (logp p) (t+y) with le|gt
      · exact .inl ⟨h.1,le⟩
      · exact .inr ⟨gt,h.2⟩
    · rintro (h|h) <;> constructor <;> linarith
  unfold window
  rw [join, Finset.sum_union (Finset.disjoint_left.mpr ?_)]
  exact fun _ a b => (mem_primesOC.mp a).2.not_gt (mem_primesOC.mp b).1

lemma empty (yx : y ≤ x) (t : ℝ) : window x y t = 0 :=
  Finset.sum_eq_zero fun _ h => by rw [mem_primesOC] at h; linarith

/-- Eventual relative estimate on short windows. -/
def Bandwidth (C x y : ℝ) :=
  ∀ᶠ t in atTop, (y-x)/C ≤ window x y t ∧ window x y t ≤ (y-x)*C

lemma short (pnt : Basic) (xy : x < y) {C : ℝ} (h : exp (y-x) < C) :
    Bandwidth C x y := by
  have u := exp_pos x
  have v := exp_pos y
  have d := sub_pos.mpr xy
  have cp := (exp_pos _).trans h
  have e : (y-x) * exp x ≤ exp y - exp x := by
    have q := add_one_le_exp (y-x)
    rw [exp_sub,le_div_iff₀ u] at q
    linarith
  have e' : exp y - exp x ≤ (y-x) * exp y := by
    have q := add_one_le_exp (x-y)
    rw [exp_sub,le_div_iff₀ v] at q
    linarith
  rw [exp_sub,div_lt_iff₀ u] at h
  have low : (y-x)/C < (exp y - exp x)/exp y :=
    (div_lt_div_iff₀ cp v).mpr ((mul_lt_mul_of_pos_left h d).trans_le
      (by linarith [mul_le_mul_of_nonneg_right e cp.le]))
  have high : (exp y - exp x)/exp x < (y-x)*C :=
    (div_lt_iff₀ u).mpr (e'.trans_lt (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left h d))
  have lim := pnt.tendsto_add_sum xy.le
  filter_upwards [(lim.div_const _).eventually (le_mem_nhds low),
    (lim.div_const _).eventually (ge_mem_nhds high)] with t lo hi
  refine ⟨lo.trans ?_, le_trans ?_ hi⟩
  · rw [← div_mul_eq_div_div,← exp_add,Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    exact div_le_div_of_nonneg_left (logp_pos p).le pos
      ((log_le_iff_le_exp pos).mp (mem_primesOC.mp hp).2)
  · rw [← div_mul_eq_div_div,← exp_add,Finset.sum_div]
    apply Finset.sum_le_sum
    intro p hp
    have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    exact div_le_div_of_nonneg_left (logp_pos p).le (exp_pos _)
      ((le_log_iff_exp_le pos).mp (mem_primesOC.mp hp).1.le)

lemma full (pnt : Basic) (xy : x < y) {C : ℝ} (h : 1 < C) : Bandwidth C x y := by
  obtain ⟨δ,d,e⟩ := exists_between (log_pos h)
  rw [lt_log_iff_exp_lt (zero_lt_one.trans h)] at e
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/δ)
  rw [div_lt_iff₀ d] at hn
  induction n generalizing x with
  | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith
  | succ n ih =>
    rcases le_or_gt (y-x) δ with le|gt
    · exact short pnt xy ((exp_le_exp.mpr le).trans_lt e)
    have gt' : x+δ < y := by linarith
    have mid := lt_add_of_pos_right x d
    filter_upwards [short pnt mid (by simpa using e : exp ((x+δ)-x) < C),
      ih gt' (by push_cast at hn; linarith)] with t l r
    rw [add mid.le gt'.le,
      show y-x = ((x+δ)-x)+(y-(x+δ)) by ring,add_div,add_mul]
    exact ⟨add_le_add l.1 r.1, add_le_add l.2 r.2⟩

theorem tendsto_window (pnt : Basic) (x y : ℝ) :
    Tendsto (window x y) atTop (𝓝 (max 0 (y-x))) := by
  rcases le_or_gt y x with le|gt
  · rw [max_eq_left (sub_nonpos.mpr le),show window x y = fun _ => 0 from funext (empty le)]
    exact tendsto_const_nhds
  rw [max_eq_right (sub_nonneg.mpr gt.le)]
  have lim : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply tendsto_order.2
  constructor
  · intro b hb
    have l := (tendsto_const_nhds (x := y-x)).div lim one_ne_zero
    rw [div_one] at l
    obtain ⟨C,h,lt⟩ := (eventually_mem_nhdsWithin.and (l.eventually (lt_mem_nhds hb))).exists
    exact (full pnt gt h).mono fun _ a => lt.trans_le a.1
  · intro b hb
    have l := lim.const_mul (y-x)
    rw [mul_one] at l
    obtain ⟨C,h,lt⟩ := (eventually_mem_nhdsWithin.and (l.eventually (gt_mem_nhds hb))).exists
    exact (full pnt gt h).mono fun _ a => a.2.trans_lt lt

end Reciprocal

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
