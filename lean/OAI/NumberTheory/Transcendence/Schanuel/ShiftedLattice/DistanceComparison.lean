module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Metric
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Comparing distances on shifted lattices

Joint upper bounds on the call functions in both directions give an upper bound
on the distance. For families of lattice elements, we pass from pointwise eventual
bounds to a uniform bound on a compact interval. A uniform strip for the first pair
then suffices to compare the distances with arbitrarily small error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open Filter Set

private lemma tail_bound {X Y : Type*} [Lattice X] [Book X] [Light X]
    [Lattice Y] [Book Y] [Light Y]
    {x y : X} {z w : Y} {M ε : ℝ} (hm : 0 < M) (hs : Strip x y M)
    (h : ∀ t ∈ Icc 0 M, call x y t ≤ call z w t + ε / (2*M)) :
    tail x y 0 ^ 2 ≤ tail z w 0 ^ 2 + ε := by
  let A t := tail x y t ^ 2 - tail z w t ^ 2
  let B t := call x y t - call z w t
  have der t : HasDerivAt A (-2 * B t) t := by
    unfold B
    rw [mul_sub,neg_mul,neg_mul]
    exact (tail_sq_hasDerivAt ..).sub (tail_sq_hasDerivAt ..)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope A (fun t => -2 * B t) hm
    (fun t _ => (der t).continuousAt.continuousWithinAt)
    (fun t _ => der t)
  rw [sub_zero, eq_div_iff hm.ne'] at e
  have hb : B t * (2*M) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp
      (sub_le_iff_le_add'.mpr (h _ (Ioo_subset_Icc_self ht)))
  have van : tail x y M = 0 := by
    simpa only [tail_shift_left, zero_add] using tail_zero_of_le hs.2
  have ha : A M ≤ 0 := by simpa [A,van] using sq_nonneg (tail z w M)
  suffices A 0 ≤ ε from sub_le_iff_le_add'.mp this
  linarith only [e,hb,ha]

variable {ι : Type*} {X Y : ι → Type*}
  [∀ i, Lattice (X i)] [∀ i, Book (X i)]
  [∀ i, Lattice (Y i)] [∀ i, Book (Y i)]

/-- Eventual comparison of the call functions, up to arbitrary positive error. -/
def EventuallyCallLE (l : Filter ι) (x y : ∀ i, X i) (z w : ∀ i, Y i) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∀ᶠ i in l, call (x i) (y i) t ≤ call (z i) (w i) t + ε

variable {l : Filter ι} {x y : ∀ i, X i} {z w : ∀ i, Y i}

private lemma call_error {S : Type*} [Lattice S] [Book S] (a b : S) {s t d : ℝ}
    (h : dist s t < d) : call a b s ≤ call a b t + d := by
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  rw [← Real.dist_eq]
  exact ((lipschitz_call a b).dist_le_mul s t).trans (by simpa using h.le)

lemma EventuallyCallLE.eventually_uniform_le_on (h : EventuallyCallLE l x y z w) {K : Set ℝ} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ K, call (x i) (y i) t ≤ call (z i) (w i) t + ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨T,_,fin,cov⟩ := hk.finite_cover_balls hp
  filter_upwards [fin.eventually_all.mpr (fun t _ => h t _ hp)] with i hi t ht
  obtain ⟨s,hs,d⟩ := mem_iUnion₂.mp (cov ht)
  rw [Metric.mem_ball] at d
  linarith only [hi s hs, call_error (x i) (y i) d,
    call_error (z i) (w i) ((dist_comm s t).trans_lt d)]

private lemma tail_LE [∀ i, Light (X i)] [∀ i, Light (Y i)]
    (h : EventuallyCallLE l x y z w) {M : ℝ}
    (hs : ∀ᶠ i in l, Strip (x i) (y i) M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, tail (x i) (y i) 0 ^ 2 ≤ tail (z i) (w i) 0 ^ 2 + ε := by
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  filter_upwards [hs, h.eventually_uniform_le_on (K := Icc 0 (max M 1)) isCompact_Icc
    (show 0 < ε / (2 * max M 1) by positivity)] with i hi ki
  exact tail_bound hm (hi.mono (le_max_left ..)) ki

variable [∀ i, MetricSpace (X i)] [∀ i, Priced (X i)]
  [∀ i, MetricSpace (Y i)] [∀ i, Priced (Y i)]

lemma EventuallyCallLE.eventually_dist_le_add (h : EventuallyCallLE l x y z w) (k : EventuallyCallLE l y x w z) {M : ℝ}
    (hs : ∀ᶠ i in l, Strip (x i) (y i) M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, dist (x i) (y i) ≤ dist (z i) (w i) + ε := by
  have hp : 0 < ε^2/2 := by positivity
  filter_upwards [tail_LE h hs hp, tail_LE k (hs.mono fun _ hi => hi.symm) hp] with i hi ki
  apply le_of_sq_le_sq _ (add_nonneg dist_nonneg hε.le)
  rw [dist_sq_tail, add_sq, dist_sq_tail]
  linarith only [hi,ki,mul_nonneg (dist_nonneg (x := z i) (y := w i)) hε.le]

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
