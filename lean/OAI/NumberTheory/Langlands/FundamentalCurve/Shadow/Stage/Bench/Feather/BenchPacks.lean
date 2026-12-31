module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Bench

/-!
# Packing by partial sums
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open Forms Filter Topology

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {d : M → Model k P}

namespace Bench.Feather

variable {B : Stage d} {X : Type} {t : B.Bench X} {m : Mask B.Chart}
  {i : P.I} (h : t.Feather m i) {I : Finset P.I} {b : X → ℝ}

theorem series (hb : t.Affordable b) (a : ℕ → B.Chart) (w : ℕ → ℝ)
    (ha : ∀ n, a n ∈ B.word I) (hr : ∀ n x, t.rank x (a n) ≤ w n)
    (hh : ∀ n x, t.height x (a n) ≤ b x * w n) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable w) :
    ∃ z ∈ B.word I, ∀ x,
      Tendsto (fun n => t.rank x ((∑ j ∈ Finset.range n, a j)-z)) atTop (𝓝 0) := by
  let f n := ∑ j ∈ Finset.range n, a j
  let g n := ∑ j ∈ Finset.range n, w j
  have fstep n : f (n+1) = f n + a n := Finset.sum_range_succ _ _
  have gstep n : g (n+1) = g n + w n := Finset.sum_range_succ _ _
  have gle n : g n ≤ ∑' j, w j := hs.sum_le_tsum _ (fun _ _ => hw _)
  apply hb.2 I f _ (tsum_nonneg hw)
  · intro n; exact sum_mem (fun j _ => ha j)
  · intro n x
    refine le_trans (b := b x * g n) ?_ (mul_le_mul_of_nonneg_left (gle _) (hb.1 _))
    induction n with
    | zero => simp [f,g,t.height_zero]
    | succ n ih =>
      rw [fstep, gstep, mul_add]
      exact (t.add ..).trans (add_le_add ih (hh ..))
  · have span x n j (hj : n ≤ j) : t.rank x (f j-f n) ≤ g j-g n := by
      induction j, hj using Nat.le_induction with
      | base => simp [t.rank_zero]
      | succ j _ ih =>
        rw [fstep, gstep, add_sub_right_comm, add_sub_right_comm (g j)]
        exact (t.rank_add ..).trans (add_le_add ih (hr ..))
    intro ε hε
    have hc : CauchySeq g := hs.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.1 hc ε hε
    have hle i (hi : i ≥ N) j (hj : j ≥ N) : g i-g j ≤ ε := by
      have := hN i hi j hj
      rw [Real.dist_eq, abs_lt] at this
      exact this.2.le
    refine ⟨N, fun i hi j hj x => ?_⟩
    rcases le_total i j with hij|hji
    · rw [← neg_sub, t.rank_neg]
      exact (span x i j hij).trans (hle j hj i hi)
    · exact (span x j i hji).trans (hle i hi j hj)

open scoped Classical
include h

/-- Mixing on the enlarged word whenever a single affordable cap works. -/
theorem mix (hi : i ∉ I) (hb : t.Affordable b)
    (e : ℕ → Event) (he : Pairwise fun n j => Disjoint (e n) (e j))
    (a : ℕ → B.Chart) (c : ℕ → ℝ)
    (ha : ∀ n, a n ∈ B.word I) (hc : ∀ n, 1 ≤ c n)
    (hh : ∀ n x, t.height x (a n) ≤ b x*c n)
    (hs : Summable (fun n => mass (e n)*c n)) :
    ∃ z ∈ B.word (insert i I), ∀ n, m (e n)*z = m (e n)*a n := by
  let f n := m (e n)*a n
  have mem n : f n ∈ B.word (insert i I) :=
    mul_mem (B.word_mono (by simp [Finset.singleton_subset_iff]) (h.mem _))
      (B.word_mono (Finset.subset_insert ..) (ha n))
  have rank n x : t.rank x (f n) ≤ mass (e n)*c n :=
    (t.rank_mul ..).trans ((h.rank ..).trans
      (le_mul_of_one_le_right (mass_nonneg _) (hc _)))
  have ht n x : t.height x (f n) ≤ b x * (mass (e n)*c n) := by
    rw [mul_left_comm]
    exact (h.height hi _ (ha n) x _).trans
      (mul_le_mul_of_nonneg_left (hh ..) (mass_nonneg _))
  obtain ⟨z,hz,hl⟩ := series hb f _ mem rank ht
    (fun n => mul_nonneg (mass_nonneg _) (zero_le_one.trans (hc n))) hs
  refine ⟨z,hz,fun n => (sub_eq_zero.mp (t.sep (m (e n)*a n - m (e n)*z) ?_)).symm⟩
  intro x
  refine ge_of_tendsto (hl x) ?_
  filter_upwards [eventually_gt_atTop n] with j hj
  have agree : m (e n) * ∑ k ∈ Finset.range j, f k = m (e n) * a n := by
    refine (Finset.mul_sum ..).trans ?_
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hj)]
    · unfold f
      rw [← mul_assoc, (m.idempotent _).eq]
    · intro k _ hkn
      unfold f
      rw [← mul_assoc, ← m.inf, (he hkn.symm).eq_bot, m.bot, zero_mul]
  rw [← agree, ← mul_sub, mul_comm]
  exact t.rank_mul ..

theorem packs (hi : i ∉ I) (hb : t.Affordable b)
    {ι : Type} (a : ι → B.Chart) (c : ι → ℝ)
    (ha : ∀ n, a n ∈ B.word I) (hc : ∀ n, 1 ≤ c n)
    (hh : ∀ n x, t.height x (a n) ≤ b x*c n) :
    m.Packs a c := by
  refine ⟨hc, fun e l he hs => ?_⟩
  have ha' n : (l n).elim 0 a ∈ B.word I := by
    cases l n
    · exact zero_mem _
    · exact ha _
  have hc' n : 1 ≤ (l n).elim 1 c := by cases l n; exact le_rfl; exact hc _
  have hh' n x : t.height x ((l n).elim 0 a) ≤ b x*(l n).elim 1 c := by
    cases l n
    · simpa [t.height_zero] using hb.1 x
    · exact hh ..
  obtain ⟨z,_,hz⟩ := h.mix hi hb e he _ _ ha' hc' hh' hs
  exact ⟨z,hz⟩

end Bench.Feather
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
