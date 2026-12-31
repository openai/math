module

public import OAI.NumberTheory.Langlands.BLine.BoxBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalCore

/-!
Cutting a hole to target mean contact.

A rational-level water-fill gives for each pole a cutting disc around it.
Fresh at its vertex, the pole-group potential equals the target level exactly.
The depth is at least the target level.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

open BLine

namespace Cut

open ArithmeticGeometry.Langlands

private theorem level_rat {J : Type} [Fintype J] (f : J → ℝ)
    (rat : ∀ j, RatDepth (f j)) {u : ℝ}
    (h : RatDepth (∑ j, min (f j) u)) (i : J) (hi : u ≤ f i) :
    RatDepth u := by
  let s := univ.filter (fun j => u ≤ f j)
  have hs : (s.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_pos.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)).ne'
  have a : (∑ j ∈ s, min (f j) u) = s.card * u := by
    calc
      _ = ∑ _ ∈ s, u := sum_congr rfl fun _ hj => min_eq_right (mem_filter.mp hj).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have b : RatDepth (∑ j ∈ sᶜ, min (f j) u) := by
    refine RatDepth.sum fun j hj => ?_
    have lt : f j < u := lt_of_not_ge fun e =>
      mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, e⟩)
    rw [min_eq_left lt.le]
    exact rat j
  have := (h.sub b).div (RatDepth.natCast s.card)
  rwa [← sum_add_sum_compl s, add_sub_cancel_right, a, mul_div_cancel_left₀ _ hs] at this

private theorem level {n : ℕ} (f : Fin n → ℝ) (nn : ∀ j, 0 ≤ f j)
    (rat : ∀ j, RatDepth (f j)) (D : ℝ) (hd : 0 ≤ D) (dr : RatDepth D)
    (i : Fin n) (hi : f i = n * D) :
    ∃ u : ℝ, D ≤ u ∧ u ≤ n * D ∧ RatDepth u ∧ ∑ j, min (f j) u = n * D := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast i.pos
  have lo : ∑ j, min (f j) D ≤ n * D :=
    (sum_le_sum fun _ _ => min_le_right _ _).trans (by simp)
  have high : n * D ≤ ∑ j, min (f j) (n * D) := by
    rw [← hi]
    exact (min_self _).ge.trans
      (single_le_sum (fun j _ => le_min (nn j) (nn i)) (mem_univ i))
  have c : Continuous (fun x => ∑ j, min (f j) x) := by fun_prop
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (le_mul_of_one_le_left hd hn)
    c.continuousOn ⟨lo, high⟩
  beta_reduce at e
  exact ⟨u, hu.1, hu.2, level_rat f rat (e.symm ▸ (RatDepth.natCast n).mul dr) i
    (hu.2.trans hi.ge), e⟩

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  {x y z : K} {v w : ℝ}

lemma fresh (h : Depth p (x - z) v)
    (hy : dist y z = max (dist x z) (pRad p w)) :
    Depth p (y - z) (min w v) := by
  rw [dist_eq_norm, dist_eq_norm, h.norm_eq] at hy
  rcases le_total w v with a | a
  · rw [min_eq_left a]
    exact hy.trans (max_eq_right (pRad_le_pRad.mpr a))
  rw [min_eq_right a]
  exact hy.trans (max_eq_left (pRad_le_pRad.mpr a))

lemma potential (q : Poles K) (f : Fin q.count → ℝ) (D : ℝ)
    (e : ∑ j, f j = q.count * D)
    (h : ∀ j, Depth p (y - q.center j) (f j)) : q.potential p y = D := by
  rw [Poles.potential, div_eq_iff (Nat.cast_pos.mpr q.pos).ne', mul_comm D, ← e]
  refine sum_congr rfl fun j _ => ?_
  have hp : 0 < Real.log p := Real.log_pos
    (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
  rw [dist_eq_norm, (h j).norm_eq, log_pRad, mul_div_cancel_right₀ _ hp.ne', neg_neg]

private lemma offset (val : RatValue p K) (hx : Deep p (x - z) 0)
    (N : ℝ) (hn : 0 ≤ N) (hr : RatDepth N) :
    ∃ a : ℝ, 0 ≤ a ∧ RatDepth a ∧ (x = z → a = N) ∧
      ∀ u ≤ N, ∀ y : K, dist y z = max (dist x z) (pRad p u) →
        Depth p (y - z) (min a u) := by
  rcases eq_or_ne x z with rfl | h
  · refine ⟨N, hn, hr, fun _ => rfl, fun u hu y hy => ?_⟩
    rw [min_eq_right hu]
    rw [dist_self, max_eq_right (pRad_nonneg p u), dist_eq_norm] at hy
    exact hy
  obtain ⟨a, ha⟩ := exists_depth p (sub_ne_zero.mpr h)
  exact ⟨a, ha.deep_iff.mp hx, val.rat _ _ ha, fun f => (h f).elim,
    fun _ _ _ hy => by rw [min_comm]; exact fresh ha hy⟩

variable [IsUltrametricDist K]

lemma move (h : Depth p (x - z) v) (hy : Deep p (y - x) w) (lt : v < w) :
    Depth p (y - z) v :=
  h.of_sub (by rw [sub_sub_sub_cancel_right]; exact hy) lt

lemma fixed (q : Poles K) (hq : ∀ j, Deep p (x - q.center j) 1)
    (h : Depth p (y - x) v) (hv : v < 1) : q.potential p y = v :=
  potential q (fun _ => v) v (by simp) fun j => (move h.symm (hq j).symm hv).symm

variable [IsAlgClosed K]

lemma branch (d : Disk K) (s : Finset K) :
    ∃ e : Disk K, d.g = e.g ∧ ∀ y, pt y ∈ e.opened →
      dist y d.c = d.r ∧ ∀ z ∈ s, dist y z = max (dist d.c z) d.r := by
  obtain ⟨a, ha, hb⟩ := d.free_center s
  refine ⟨{ d with c := a }, (gauss_congr ha.le).symm, ?_⟩
  intro y hy
  change pt y a < d.r at hy
  exact ⟨(BLine.eval_of_lt_dist (hy.trans_eq ha.symm)).trans ha, fun z hz =>
    (BLine.eval_of_lt_dist (hy.trans_le ((le_max_right _ _).trans (hb z hz).ge))).trans
      (hb z hz)⟩

structure Nice (p : ℕ) (q : Poles K) (D : ℝ) (i : Fin q.count) (d : Disk K) : Prop where
  center : d.c = q.center i
  radius : d.r ≤ pRad p D
  boundary : ∃ e : Disk K, d.g = e.g ∧ ∀ y, pt y ∈ e.opened →
    Deep p (y - q.center i) D ∧ (∀ j, y ≠ q.center j) ∧ q.potential p y = D

lemma nice (val : RatValue p K) (q : Poles K) (hq : ∀ j, Deep p (x - q.center j) 1)
    (D : ℝ) (hd : 0 ≤ D) (dr : RatDepth D) (i : Fin q.count) :
    ∃ d, Nice p q D i d := by
  choose a nn rat diag spec using fun j => offset val
    (((hq i).symm.trans (hq j)).mono zero_le_one) (q.count * D)
    (mul_nonneg (Nat.cast_nonneg _) hd) ((RatDepth.natCast _).mul dr)
  obtain ⟨u, hu, hN, ur, sum⟩ := level a nn rat D hd dr i (diag i rfl)
  let d : Disk K := ⟨q.center i, pRad p u, pRad_pos p u, val.full _ ur⟩
  obtain ⟨e, he, se⟩ := branch d (univ.image q.center)
  have rd := pRad_le_pRad (p := p) |>.mpr hu
  refine ⟨d, rfl, rd, e, he, fun y hy => ?_⟩
  obtain ⟨c, h⟩ := se y hy
  have dep := fun j => spec j u hN y (h _ (mem_image_of_mem _ (mem_univ j)))
  rw [dist_eq_norm] at c
  exact ⟨c.le.trans rd, fun j => sub_ne_zero.mp (dep j).ne_zero, potential q _ D sum dep⟩

end Cut

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
