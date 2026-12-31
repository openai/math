module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Tangent
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Approaching the tangent

A quantitative vertical exhaustion from the exact subtraction identity
(`IsContour.lowering`). Used in `Glimmer`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Observance

open Combinatorics.Langlands
open Filter Set _root_.Topology Filigree
open scoped Ac

set_option autoImplicit false

/-! ## Scalar estimate, locally uniform -/

/-- Recent rent averaged over a chosen backward step. -/
def recent (b : ℝ) (R : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, R (b - h * t)

def stair (s : ℝ) (n : ℕ+) : ℝ := n.val * s

private lemma stair_mono {s : ℝ} (hs : 0 < s) : Monotone (stair s) := by
  intro m n h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m.val ≤ n.val from h)) hs.le

private lemma high {s : ℝ} (hs : 0 < s) : Tendsto (stair s) atTop atTop := by
  have t : Tendsto (fun n : ℕ+ => (n.val : ℝ)) atTop atTop :=
    PNat.tendsto_comp_val_iff.mpr tendsto_natCast_atTop_atTop
  exact t.atTop_mul_const hs

lemma exists_stair {s : ℝ} (hs : 0 < s) {ι : Type*} [Finite ι] (x : ι → ℝ) :
    ∃ n, ∀ i, x i ≤ stair s n :=
  (eventually_all.mpr fun i => (high hs).eventually (eventually_ge_atTop (x i))).exists

private lemma backward {s : ℝ} (hs : 0 < s) (d : ℝ) :
    Tendsto (fun n => d / stair s n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (high hs)

private lemma continuous_recent {C : Type*} [TopologicalSpace C] {R : C → ℝ → ℝ}
    (hc : Continuous (Function.uncurry R)) (b : ℝ) :
    Continuous (fun p : C × ℝ => recent b (R p.1) p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hc.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_const.sub ((continuous_snd.comp continuous_fst).mul continuous_snd)))

private lemma tendsto_recent {R : ℝ → ℝ} (hc : Continuous R) {s : ℝ}
    (hs : 0 < s) (d b : ℝ) :
    Tendsto (fun n => recent b R (d / stair s n)) atTop (𝓝 (R b)) := by
  have t : Continuous (recent b R) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hc.comp (continuous_const.sub (continuous_fst.mul continuous_snd))
  have z : recent b R 0 = R b := by simp [recent]
  rw [← z]
  exact (t.tendsto _).comp (backward hs d)

variable {ι : Type*} [Fintype ι]

/-- A scalar condition ensuring at most ε can be missed at depth n. -/
structure Recent (s : ι → ℝ) (R : ι → ℝ → ℝ) (d b ε : ℝ) (n : ℕ+) : Prop where
  fits i : d / stair (s i) n ≤ b
  good : d * (∑ i, R i b) - ∑ i, d * recent b (R i) (d / stair (s i) n) ≤ ε

private lemma freq_fit {s : ι → ℝ} (hs : ∀ i, 0 < s i) {b : ℝ} (hb : 0 < b) (d : ℝ) :
    ∀ᶠ n in atTop, ∀ i, d / stair (s i) n ≤ b :=
  eventually_all.mpr fun i => (backward (hs i) d).eventually (ge_mem_nhds hb)

private lemma tendsto_fare {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    {R : ι → ℝ → ℝ} (hc : ∀ i, Continuous (R i)) (d b : ℝ) :
    Tendsto (fun n => ∑ i, d * recent b (R i) (d / stair (s i) n))
      atTop (𝓝 (d * ∑ i, R i b)) := by
  rw [Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => (tendsto_recent (hc i) (hs i) d b).const_mul d

lemma eventually_recent {C : Type*} [TopologicalSpace C]
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) {b ε : ℝ} (hb : 0 < b)
    {R : ι → C → ℝ → ℝ} (hc : ∀ i, Continuous (Function.uncurry (R i)))
    (d : ℝ) (he : 0 < ε) {K : Set C} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ c ∈ K, Recent s (fun i => R i c) d b ε n := by
  let error (p : (ι → ℝ) × C) :=
    d * (∑ i, R i p.2 b) - ∑ i, d * recent b (R i p.2) (p.1 i)
  have ct : Continuous error := by
    refine ((continuous_finsetSum _ ?_).const_mul d).sub (continuous_finsetSum _ ?_)
    · exact fun i _ => (hc i).comp (continuous_snd.prodMk continuous_const)
    · exact fun i _ => ((continuous_recent (hc i) b).comp
        (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))).const_mul d
  have good : ∀ᶠ x in 𝓝 0, ∀ c ∈ K, error (x, c) ≤ ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro c _
    have z : error (0, c) = 0 := by simp [error, recent, Finset.mul_sum]
    exact (ct.tendsto (0, c)).eventually (ge_mem_nhds (z.trans_lt he))
  have t : Tendsto (fun n i => d / stair (s i) n) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i => backward (hs i) d
  filter_upwards [freq_fit hs hb d, t.eventually good] with n hf hg
  exact fun c hc => ⟨hf, hg c hc⟩

/-! ## Limit criterion -/

private lemma reach {A : Type*} [Lattice A] [Ranked A] [MetricSpace A]
    [RankMetric A] [CompleteSpace A]
    {f : ℕ+ → A} (m : Monotone f) {v : ℝ}
    (p : Tendsto (fun n => rk (f n)) atTop (𝓝 v)) :
    ∃ T, Tendsto f atTop (𝓝 T) ∧ rk T = v ∧ ∀ n, f n ≤ T := by
  have q : CauchySeq f := by
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff'.mp p.cauchySeq ε he
    refine ⟨n, fun k hk => ?_⟩
    rw [dist_comm, dist_eq_rdist, rdist_of_le (m hk)]
    apply lt_of_le_of_lt _ (hn k hk)
    rw [Real.dist_eq]
    exact le_abs_self _
  obtain ⟨T, t⟩ := cauchySeq_tendsto_of_complete q
  let := RankMetric.orderClosedTopology A
  exact ⟨T, t, tendsto_nhds_unique ((continuous_rk.tendsto T).comp t) p,
    fun n => ge_of_tendsto t ((eventually_ge_atTop n).mono fun _ h => m h)⟩

/-! ## Rank arithmetic -/

variable {C : Ac} [Abel C] [EMeasured C] {X : C} {a : Shutter X}

private lemma fee {s : ℝ} {R : ℝ → ℝ} {b d : ℝ}
    {Δ : ℕ+ → ℝ → Snapshot a}
    (h : IsContour (stair s) R b Δ) (hb : 0 < b) (hd : 0 ≤ d) (n : ℕ+)
    (fit : d / stair s n ≤ b) :
    clip (Δ n b) ⊥ d = d * recent b R (d / stair s n) := by
  have p := h.pos n
  let x := d / stair s n
  have px : 0 ≤ x := div_nonneg hd p.le
  have eq : x * stair s n = d := div_mul_cancel₀ _ p.ne'
  have low := h.lowering n b ⟨hb.le, le_rfl⟩ x ⟨px, fit⟩
  rw [eq] at low
  rw [clip, low, gap_eq, gap_eq, sup_bot_eq, sup_bot_eq,
      sub_sub_sub_cancel_right, h.price n b ⟨hb.le, le_rfl⟩,
      h.price n _ ⟨sub_nonneg.mpr fit, sub_le_self _ px⟩, ← mul_sub,
      intervalIntegral.integral_interval_sub_left
        (h.cont.intervalIntegrable ..) (h.cont.intervalIntegrable ..)]
  have sub : x * recent b R x = ∫ t in b - x..b, R t := by
    simpa only [recent, smul_eq_mul, mul_one, mul_zero, sub_zero] using
      (intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1) R x b)
  rw [← sub, ← mul_assoc, mul_comm _ x, eq]

private lemma clip_diff (x : Snapshot a) (d : ℝ) :
    clip x ⊥ d = rk x - rk (lower d x) := by
  rw [clip, gap_eq, gap_eq, sup_bot_eq, sup_bot_eq, sub_sub_sub_cancel_right]

def Separate (x : ι → Snapshot a) : Prop :=
  rk (Finset.univ.sup x) = ∑ i, rk (x i)

/-- Independence inherited from an upper bound. -/
lemma Separate.of_le {x y : ι → Snapshot a}
    (h : Separate y) (le : ∀ i, x i ≤ y i) :
    Separate x := by
  unfold Separate at *
  have h1 := gap_redundancy_mono Finset.univ x y ⊥ (fun i _ => (le i).trans le_sup_left)
  have h2 := gap_sup_left Finset.univ x ⊥
  simp only [gap_eq, sup_bot_eq, Snapshot.rk_bot, sub_zero] at h1 h2
  rw [h, sub_self] at h1
  exact h2.antisymm (sub_nonpos.mp h1)

private lemma clip_sum {x : ι → Snapshot a} (h : Separate x) (d : ℝ) :
    clip (Finset.univ.sup x) ⊥ d = ∑ i, clip (x i) ⊥ d := by
  have h' : Separate (fun i => lower d (x i)) := h.of_le fun i => lower_le ..
  unfold Separate at h h'
  simp only [clip_diff, Finset.sum_sub_distrib, ← h, ← h']
  congr 2
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty, Finset.sup_empty, lower_bot]
  | cons _ _ _ ih => rw [Finset.sup_cons, Finset.sup_cons, lower_sup, ih]

/-- If the charge at each depth is the sum of independent charges, the films
converge monotonically with length accounting for the full sum rent.
Moreover already at any selected
depth passing the recent rent estimate, the missing norm is small. -/
lemma Recent.earns [ELengthComplete C] {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    {R : ι → ℝ → ℝ} {d b ε : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    {N : ℕ+} (e : Recent s R d b ε N)
    {Δ : ι → ℕ+ → ℝ → Snapshot a} {x : ℕ+ → Snapshot a}
    (pieces : ∀ i, IsContour (stair (s i)) (R i) b (Δ i))
    (join : ∀ n, x n = Finset.univ.sup (fun i => Δ i n b))
    (ind : ∀ n, Separate (fun i => Δ i n b)) :
    ∃ T, Monotone (fun n => (x n).film d) ∧
      Tendsto (fun n => (x n).film d) atTop (𝓝 T) ∧
      rk T = d * ∑ i, R i b ∧
      rdist T ((x N).film d) ≤ ε := by
  have m : Monotone (fun n => (x n).film d) := by
    intro n k h
    dsimp only
    rw [join, join, ← Snapshot.val_le, Snapshot.val_film, Snapshot.val_film]
    apply inf_le_inf _ le_rfl
    rw [Snapshot.val_le]
    exact Finset.sup_mono_fun fun i _ =>
      (pieces i).mono (stair_mono (hs i) h) b ⟨hb.le, le_rfl⟩
  have exact_fee (n) (fit : ∀ i, d / stair (s i) n ≤ b) :
      rk ((x n).film d) = ∑ i, d * recent b (R i) (d / stair (s i) n) := by
    rw [join, Snapshot.rk_film, clip_sum (ind n)]
    exact Finset.sum_congr rfl fun i _ => fee (pieces i) hb hd n (fit i)
  have t := (tendsto_fare hs (fun i => (pieces i).cont) d b).congr'
    ((freq_fit hs hb d).mono fun n h => (exact_fee n h).symm)
  obtain ⟨T, t', p, u⟩ := reach m t
  refine ⟨T, m, t', p, ?_⟩
  rw [rdist_comm, rdist_of_le (u N), p, exact_fee N e.fits]
  exact e.good

end OAI.NumberTheory.Langlands.LatticeModifications.Observance
