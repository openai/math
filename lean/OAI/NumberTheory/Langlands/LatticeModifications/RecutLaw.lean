module

public import OAI.NumberTheory.Langlands.LatticeModifications.Recuts
public import OAI.NumberTheory.Langlands.LatticeModifications.BigMicro.Trunc

/-!
# Exponential grid law

The width fractions on recuts satisfy:
* `BigMicro.recutTail`: mass on [t,∞) tends to exp(-t/2).
* `BigMicro.lost`: the fraction failing to match a prescribed
  translation tends to zero (not counting shifts below zero).

Grid construction and proof. First work modulo ℤ. Fix an enumeration of the
desired shift group. With truncation parameter k, we take all sums over the
first k generators, coefficients 0 to k−1 independently for each.
Use no multiplicity. For any one generator d, if x is in this set
and x+d is not, all x−id (0≤i<k) must be in the set; these k-tuples
are all disjoint, indeed from x−id one can recover x and i by stepping
forward to the first exit. Thus the fraction lost under translation by d
is at most 1/k. On lifting to [0,k) and weighting exponentially, we
likewise obtain near-closure under fixed translations. The tail asymptotic
now follows by comparing the grid to its own translates.
-/

public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Speed
open Int (fract)
open Filter Finset
open scoped Topology

namespace Micro

variable {m : Micro}

private theorem mem_recuts (x : ℝ) :
    x ∈ m.recuts ↔ x ∈ Set.Ico 0 (m.trunc : ℝ) ∧
      ∃ u : Fin m.trunc → Fin m.trunc, fract x = fract (recutCombo u) := by
  constructor
  · intro h
    refine ⟨m.recut_bounds h, ?_⟩
    obtain ⟨⟨i,u⟩, -, rfl⟩ := mem_image.mp h
    exact ⟨u, by simp⟩
  · rintro ⟨⟨hx,h⟩,u,e⟩
    refine mem_image.mpr ⟨(⟨⌊x⌋₊,(Nat.floor_lt hx).mpr h⟩,u), mem_univ _, ?_⟩
    dsimp
    rw [← e, ← Int.cast_natCast, Int.natCast_floor_eq_floor hx, Int.fract_add_floor]

private theorem band (x : ℝ) :
    x ∈ Set.Ico 0 (m.trunc : ℝ) ↔ 0 ≤ ⌊x⌋ ∧ ⌊x⌋ < m.trunc := by
  rw [Int.floor_nonneg, Int.floor_lt, Int.cast_natCast]
  rfl

private def spin (d x : ℝ) := fract (x+d) + ⌊x⌋

private lemma floor_spin (d x : ℝ) : ⌊spin d x⌋ = ⌊x⌋ := by simp [spin]

private lemma fract_spin (d x : ℝ) : fract (spin d x) = fract (x+d) := by simp [spin]

private lemma spin_spin (d e x : ℝ) : spin e (spin d x) = spin (d+e) x := by
  rw [spin, floor_spin, spin, spin]
  congr 1
  rw [Int.fract_eq_fract]
  exact ⟨⌊x⌋ - ⌊x+d⌋, by unfold fract; push_cast; ring⟩

private lemma spin_zero (x : ℝ) : spin 0 x = x := by simp [spin]

private lemma prob_spin (d x : ℝ) : m.prob x ≤ exp 1 * m.prob (spin d x) := by
  rw [prob, prob, ← mul_div_assoc, ← exp_add]
  apply div_le_div_of_nonneg_right _ m.probZ_pos.le
  apply exp_le_exp.mpr
  unfold spin
  linarith [Int.floor_le x, Int.fract_lt_one (x+d)]

private lemma back {x d : ℝ} (i : Fin m.trunc) (hi : d = recutEnum i.val)
    (hx : x ∈ m.recuts) (hn : spin d x ∉ m.recuts)
    (k : ℕ) (hk : k < m.trunc) :
    spin (-(k:ℝ)*d) x ∈ m.recuts := by
  obtain ⟨hx0,u,hu⟩ := (mem_recuts x).mp hx
  have step (j : Fin m.trunc) :
      spin (((j.val : ℝ) - (u i).val) * d) x ∈ m.recuts := by
    refine (mem_recuts _).mpr ⟨by rwa [band, floor_spin, ← band], Function.update u i j, ?_⟩
    rw [fract_spin, Int.fract_eq_fract]
    obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp hu
    refine ⟨z, ?_⟩
    rw [← hz, hi]
    unfold recutCombo
    rw [← add_sum_erase _ _ (mem_univ i), Function.update_self,
        ← add_sum_erase univ _ (mem_univ i)]
    have eq : ∑ a ∈ univ.erase i,
              ((Function.update u i j a).val : ℝ) * recutEnum a =
            ∑ a ∈ univ.erase i, ((u a).val : ℝ) * recutEnum a :=
      sum_congr rfl fun _ ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]
    rw [eq]
    ring
  have hki : k ≤ (u i).val := by
    by_contra! hn'
    have := step ⟨(u i).val + 1, by omega⟩
    apply hn
    simpa using this
  have := step ⟨(u i).val-k, by omega⟩
  simpa [Nat.cast_sub hki] using this

private lemma spin_loss {d : ℝ} (i : Fin m.trunc) (hi : d = recutEnum i.val) :
    ∑ x ∈ m.recuts with spin d x ∉ m.recuts, m.prob x ≤ exp 1 / m.trunc := by
  let s := m.recuts.filter fun x => spin d x ∉ m.recuts
  let p := (range m.trunc) ×ˢ s
  let f (a : ℕ × ℝ) := spin (-(a.1:ℝ)*d) a.2
  have aux {a b} (ha : a ∈ p) (hb : b ∈ p) (e : f a = f b) : b.1 ≤ a.1 := by
    obtain ⟨_,ha⟩ := mem_product.mp ha
    obtain ⟨hb1,hb⟩ := mem_product.mp hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hb1 := mem_range.mp hb1
    by_contra! h
    apply (mem_filter.mp ha).2
    have eq := congrArg (spin (((a.1:ℝ)+1)*d)) e
    dsimp [f] at eq
    rw [spin_spin, spin_spin, show -(a.1:ℝ)*d+_ = d by ring,
        show -(b.1:ℝ)*d+_ = -((b.1-(a.1+1) : ℕ):ℝ)*d by
          rw [Nat.cast_sub h]; push_cast; ring] at eq
    rw [eq]
    exact back i hi hb hb' _ (by omega)
  have inj : Set.InjOn f p := by
    intro a ha b hb e
    have e₁ := le_antisymm (aux hb ha e.symm) (aux ha hb e)
    refine Prod.ext e₁ ?_
    have eq := congrArg (spin ((b.1:ℝ)*d)) e
    dsimp [f] at eq
    simpa only [spin_spin, e₁, neg_mul, neg_add_cancel, spin_zero] using eq
  apply (le_div_iff₀' (by positivity)).mpr
  calc
    _ = ∑ a ∈ p, m.prob a.2 := by simp [p, s, sum_product]
    _ ≤ ∑ a ∈ p, exp 1 * m.prob (f a) :=
      sum_le_sum fun _ _ => prob_spin ..
    _ = exp 1 * ∑ x ∈ p.image f, m.prob x := by rw [sum_image inj, mul_sum]
    _ ≤ exp 1 := by
      apply mul_le_of_le_one_right (exp_pos _).le
      rw [← m.sum_prob]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨ha1,ha⟩ := mem_product.mp ha
      obtain ⟨ha,ha'⟩ := mem_filter.mp ha
      exact back i hi ha ha' _ (mem_range.mp ha1)

lemma recutTail_anti (m : Micro) : Antitone m.recutTail := by
  intro t u h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  exact monotone_filter_right _ (fun _ _ => h.trans)

lemma lost_nonneg (m : Micro) (d) : 0 ≤ m.lost d :=
  sum_nonneg fun _ _ => (m.prob_pos _).le

lemma tail_eq (m : Micro) {t : ℝ} (ht : 0 ≤ t) :
    m.recutTail t =
      (1 - m.lost t) * exp (-t/2) + m.lost (-t) := by
  have e : ∑ x ∈ m.recuts with x+t ∈ m.recuts, m.prob x = 1 - m.lost t := by
    rw [eq_sub_iff_add_eq, ← m.sum_prob, lost]
    convert sum_filter_add_sum_filter_not _ (fun x => x+t ∈ m.recuts) m.prob using 2
    refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
    intro x hx
    simp [add_nonneg (m.recut_bounds hx).1 ht]
  rw [recutTail, ← sum_filter_add_sum_filter_not _ (fun y => y + -t ∈ m.recuts),
      filter_filter, filter_filter, ← e, sum_mul]
  congr 1
  · symm
    refine sum_nbij' (· + t) (· + -t) ?_ ?_ ?_ ?_ (fun _ _ => (m.prob_add ..).symm)
    · intro x hx
      obtain ⟨h,h'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h', le_add_of_nonneg_left (m.recut_bounds h).1, by simpa⟩
    · intro y hy
      obtain ⟨h,_,h'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h', by simpa⟩
    · simp
    · simp
  · unfold lost
    simp only [← sub_eq_add_neg, sub_nonneg]

lemma lost_neg_nat (m : Micro) (n : ℕ) : m.lost (-n) = 0 := by
  apply sum_eq_zero
  intro x hx
  obtain ⟨h,h',hn⟩ := mem_filter.mp hx
  obtain ⟨hb,u,hu⟩ := (mem_recuts x).mp h
  refine (hn ((mem_recuts _).mpr ⟨⟨h', ?_⟩,u,?_⟩)).elim
  · exact (add_le_of_nonpos_right (neg_nonpos.mpr (by positivity))).trans_lt hb.2
  · rwa [← sub_eq_add_neg, Int.fract_sub_natCast]

lemma tail_nat (m : Micro) (n : ℕ) : m.recutTail n ≤ exp (-n/2) := by
  rw [tail_eq _ (by positivity), lost_neg_nat, add_zero]
  exact mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ (m.lost_nonneg _))

private lemma lost_le {d : ℝ} (i : Fin m.trunc) (hi : d = recutEnum i.val) :
    m.lost d ≤ exp 1 / m.trunc + m.recutTail (m.trunc-d) := by
  apply le_trans _ (add_le_add (spin_loss i hi) le_rfl)
  simp only [lost, recutTail, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have aux : 0 ≤ x+d → x+d ∉ m.recuts → spin d x ∈ m.recuts →
      m.trunc-d ≤ x := by
    intro hx hn hm
    by_contra! h
    obtain ⟨_,u,hu⟩ := (mem_recuts _).mp hm
    exact hn ((mem_recuts _).mpr ⟨⟨hx, by linarith⟩,u, by rwa [← fract_spin]⟩)
  have := (m.prob_pos x).le
  split_ifs <;> grind

end Micro

variable {I : Type*} {U : UFrame I} {m : I → Micro}

lemma BigMicro.lost (h : BigMicro U m) {d : ℝ} (hd : d ∈ recutShift) :
    Tendsto (fun i => (m i).lost d) U.f (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_recutEnum hd
  have ht : Tendsto (fun i => ((m i).trunc:ℝ)) U.f atTop :=
    tendsto_natCast_atTop_atTop.comp h.trunc
  let f i : ℝ := (m i).trunc-d
  have hf : Tendsto f U.f atTop := tendsto_atTop_add_const_right _ _ ht
  have hg : Tendsto (fun i => -(⌊f i⌋₊:ℝ)/2) U.f atBot :=
    (tendsto_neg_atTop_atBot.comp <| tendsto_natCast_atTop_atTop.comp <|
      tendsto_nat_floor_atTop.comp hf).atBot_div_const (by norm_num)
  have hh : Tendsto (fun i => exp 1/(m i).trunc + exp (-(⌊f i⌋₊:ℝ)/2)) U.f (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds.div_atTop (a := exp 1) ht).add (tendsto_exp_atBot.comp hg)
  refine squeeze_zero' (Eventually.of_forall fun i => (m i).lost_nonneg d) ?_ hh
  filter_upwards [h.trunc.eventually (eventually_gt_atTop n),
                  hf.eventually (eventually_ge_atTop 0)] with i hni hi
  exact (Micro.lost_le ⟨n,hni⟩ hn.symm).trans (add_le_add le_rfl
    (((m i).recutTail_anti (Nat.floor_le hi)).trans ((m i).tail_nat _)))

lemma BigMicro.recutTail (h : BigMicro U m) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i => (m i).recutTail t) U.f (𝓝 (exp (-t/2))) := by
  have aux (s : ℝ) (hs : 0 ≤ s) (hr : s ∈ recutShift) :
      Tendsto (fun i => (m i).recutTail s) U.f (𝓝 (exp (-s/2))) := by
    simp_rw [Micro.tail_eq _ hs]
    simpa using (((h.lost hr).const_sub 1).mul_const (exp (-s/2))).add
      (h.lost (recutShift.neg_mem hr))
  rcases ht.eq_or_lt with e | hpos
  · exact aux t ht (e ▸ recutShift.zero_mem)
  have c : ContinuousAt (fun x : ℝ => exp (-x/2)) t := by fun_prop
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨u,v,⟨hut,htv⟩,hg⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (c (lt_mem_nhds hb))
    obtain ⟨r,htr,hrv⟩ := exists_rat_btwn htv
    have hbr : b < exp (-(r:ℝ)/2) := hg ⟨hut.trans htr,hrv⟩
    filter_upwards [(aux _ (ht.trans htr.le) (rat_mem_recutShift r)).eventually
      (lt_mem_nhds hbr)] with i hi
    exact hi.trans_le ((m i).recutTail_anti htr.le)
  · intro b hb
    obtain ⟨u,v,⟨hut,htv⟩,hg⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (c (gt_mem_nhds hb))
    obtain ⟨r,hur,hrt⟩ := exists_rat_btwn (max_lt hut hpos)
    obtain ⟨hur,hr⟩ := max_lt_iff.mp hur
    have hrb : exp (-(r:ℝ)/2) < b := hg ⟨hur, hrt.trans htv⟩
    filter_upwards [(aux _ hr.le (rat_mem_recutShift r)).eventually
      (gt_mem_nhds hrb)] with i hi
    exact lt_of_le_of_lt ((m i).recutTail_anti hrt.le) hi

end OAI.NumberTheory.Langlands.LatticeModifications
