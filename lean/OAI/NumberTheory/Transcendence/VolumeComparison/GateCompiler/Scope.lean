module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuadraticTails
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Signal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Recovery from finitely many strikes

*p-adic Schanuel* §8 and *Arithmetic estimates* applications. Comparing calls both ways on a fine finite grid
of strikes suffices, up to ε slack, to compare **all** calls and also distances,
uniformly for pairs in priced books with a given `Rapid` budget.

Adapts code from `OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.Distant`, using rapid tails instead of strips
and getting a scale-invariant quantitative version.
See that file and `Syntax` for references and credits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Set OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT PeriodBounds
attribute [local instance] clipTail

universe u v
variable {X : Type u} [Lattice X] [Book X] [MetricSpace X]

variable {ε T R : ℝ} [Priced X]

private lemma units_le {a b : ℝ} (hR : 0 < R) :
    a / R ≤ b / R + ε ↔ a ≤ b + ε * R := by
  rw [div_le_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']

lemma signalOf_perturb (hR : 0 < R)
    (x y z w : X) (h : dist x z + dist y w ≤ ε * R) :
    (signalOf x y R).Below (signalOf z w R) ε where
  d := by
    refine (units_le hR).mpr ?_
    linarith only [h, dist_triangle x z y, dist_triangle z w y, dist_comm w y]
  calls b t := by
    refine (units_le hR).mpr (sub_le_iff_le_add'.mp ((le_abs_self _).trans ?_))
    rw [← Real.dist_eq]
    refine (dist_call_le ..).trans ?_
    rw [dist_self, add_zero]
    cases b
    · exact h
    · rwa [add_comm]

variable {Y : Type v} [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y]
variable {x y : X} {z w : Y}

/-- From Spectra.Distant. -/
private lemma integrated (hT : 0 < T)
    (h : ∀ t ∈ Icc 0 T, call x y t ≤ call z w t + ε) :
    tail x y 0 ^ 2 ≤ tail z w 0 ^ 2 + tail x y T ^ 2 + 2 * ε * T := by
  let A t := tail x y t ^ 2 - tail z w t ^ 2
  let B t := call x y t - call z w t
  have der t : HasDerivAt A (-2 * B t) t := by
    unfold B
    rw [mul_sub, neg_mul, neg_mul]
    exact (tail_sq_hasDerivAt ..).sub (tail_sq_hasDerivAt ..)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope A (fun t => -2 * B t) hT
    (fun t _ => (der t).continuousAt.continuousWithinAt)
    (fun t _ => der t)
  rw [sub_zero, eq_div_iff hT.ne'] at e
  unfold A B at e
  linear_combination 2 * T * h _ (Ioo_subset_Icc_self ht) + e + sq_nonneg (tail z w T)

/-- Given comparisons on the interval, truncate both half-lines. -/
private lemma calls_outside {d : ℝ}
    (hT : 0 < T) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (h : ∀ t ∈ Icc (-T) T, call x y t ≤ call z w t + ε)
    (l : tail x y T ≤ d) (r : tail w z T ≤ d) (t : ℝ) :
    call x y t ≤ call z w t + (ε + d) := by
  rcases le_total T t with lt | hi
  · refine (call_anti _ _ lt).trans ((call_le_tail ..).trans (l.trans ?_))
    linarith only [call_nonneg z w t, he]
  rcases le_total (-T) t with lo | lo
  · exact (h _ ⟨lo, hi⟩).trans (by gcongr; linarith)
  have k := call_reflect z w (-T)
  have m := call_reflect z w t
  rw [neg_neg, vol_shift] at k
  rw [vol_shift] at m
  linarith only [call_sub_le x y lo, k, m, call_nonneg w z (-t),
    (call_le_tail ..).trans r, h _ ⟨le_rfl, by linarith⟩]

private lemma recover_d {δ : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hd : 8 * δ * T ≤ ε^2)
    (h : ∀ t ∈ Icc (-T) T, call x y t ≤ call z w t + δ)
    (h' : ∀ t ∈ Icc (-T) T, call y x t ≤ call w z t + δ)
    (l : tail x y T ≤ ε / 2) (r : tail y x T ≤ ε / 2) :
    dist x y ≤ dist z w + ε := by
  apply le_of_sq_le_sq _ (by positivity)
  have nz := mul_nonneg (dist_nonneg (x := z) (y := w)) hε.le
  rw [add_sq, dist_sq_tail, dist_sq_tail]
  have sub : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) le_rfl
  linear_combination
    integrated hT (fun t ht => h t (sub ht)) +
    integrated hT (fun t ht => h' t (sub ht)) +
    pow_le_pow_left₀ (tail_nonneg ..) l 2 + pow_le_pow_left₀ (tail_nonneg ..) r 2 +
    hd / 2 + 2 * nz

omit [MetricSpace X] [Priced X] in
private lemma call_close {s t : ℝ} (hR : 0 < R)
    (h : dist s t < ε) :
    call x y (s * R) ≤ call x y (t * R) + ε * R := by
  refine sub_le_iff_le_add'.mp ((le_abs_self _).trans ?_)
  rw [← Real.dist_eq]
  refine ((lipschitz_call x y).dist_le_mul ..).trans ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_mul, abs_mul, abs_of_pos hR, ← Real.dist_eq]
  gcongr

omit [MetricSpace X] [Priced X] [MetricSpace Y] [Priced Y] in
private lemma on_grid {S : Finset ℝ} {δ : ℝ} (hR : 0 < R)
    (cov : ∀ t ∈ Icc (-T) T, ∃ s ∈ S, dist t s < δ)
    (h : ∀ s ∈ S, call x y (s * R) / R ≤ call z w (s * R) / R + δ)
    (t : ℝ) (ht : t ∈ Icc (-(T*R)) (T*R)) :
    call x y t ≤ call z w t + 3 * δ * R := by
  obtain ⟨s,hs,d⟩ := cov (t / R)
    ⟨(le_div_iff₀ hR).mpr (by rw [neg_mul]; exact ht.1), (div_le_iff₀ hR).mpr ht.2⟩
  rw [← div_mul_cancel₀ t hR.ne']
  linarith only [call_close (x := x) (y := y) hR d, (units_le hR).mp (h s hs),
    call_close (x := z) (y := w) hR (by rwa [dist_comm] : dist s (t / R) < δ)]

/-- Normalized rapid-tail cutoff. -/
def toll (N ε : ℝ) : ℝ := 1 + N / ε * N

variable {N : ℝ}

lemma toll_one (hn : 0 ≤ N) (he : 0 < ε) : 1 ≤ toll N ε := by
  unfold toll
  simp only [le_add_iff_nonneg_right]
  positivity

variable [Space X] [Space Y]

lemma toll_bound (hn : 0 ≤ N) (he : 0 < ε) (hR : 0 < R)
    (h : Rapid x y (N * R) 0) {t : ℝ} (ht : toll N ε * R ≤ t) :
    @tailNorm X _ inferInstance _ x y t ≤ ε * R := by
  refine (h.strike (N / ε) (by positivity) ?_).trans ?_
  · refine le_trans ?_ ht
    unfold toll
    linarith only [hR]
  rw [add_zero, div_le_iff₀ (by positivity)]
  field_simp
  linarith

lemma toll_tail (hn : 0 ≤ N) (he : 0 < ε) (hR : 0 < R)
    (h : Rapid x y (N * R) 0) :
    tail x y (toll N ε * R) ≤ ε * R := by
  refine le_trans ?_ (toll_bound hn he hR h le_rfl)
  apply le_of_sq_le_sq _ (tailNorm_nonneg ..)
  have := toll_one hn he
  rw [tail_fee_sq _ _ (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- A choice of finitely many strikes and a tolerance on them. -/
structure Strike (N ε : ℝ) where
  grid : Finset ℝ
  δ : ℝ
  pos : 0 < δ
  budget_nonneg : 0 ≤ N
  fine : 3 * δ ≤ ε / 2
  extra : 8 * (3 * δ) * toll N (ε / 2) ≤ ε ^ 2
  cover (t) (ht : t ∈ Icc (-toll N (ε/2)) (toll N (ε/2))) :
    ∃ s ∈ grid, dist t s < δ

theorem Strike.exists (hn : 0 ≤ N) (he : 0 < ε) : Nonempty (Strike N ε) := by
  let T := toll N (ε / 2)
  have hT : 0 < T := zero_lt_one.trans_le (toll_one hn (by positivity))
  let δ := min (ε / 6) (ε ^ 2 / (24 * T))
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨S, _, fin, cov⟩ :=
    (isCompact_Icc (a := -T) (b := T)).finite_cover_balls hp
  refine ⟨fin.toFinset, δ, hp, hn, ?_, ?_, ?_⟩
  · linarith only [show δ ≤ ε / 6 from min_le_left ..]
  · have h : δ ≤ ε ^ 2 / (24 * T) := min_le_right ..
    linear_combination (le_div_iff₀ (by positivity)).mp h
  intro t ht
  obtain ⟨s,hs,d⟩ := mem_iUnion₂.mp (cov ht)
  exact ⟨s, fin.mem_toFinset.mpr hs, d⟩

/-- Recovery from finitely many strikes. -/
theorem Strike.recover (s : Strike N ε) (hR : 0 < R)
    (l : Rapid x y (N*R) 0) (r : Rapid z w (N*R) 0)
    (h : ∀ b, ∀ t ∈ s.grid, (signalOf x y R).calls b t ≤ (signalOf z w R).calls b t + s.δ) :
    (signalOf x y R).Below (signalOf z w R) ε := by
  have lr := on_grid (x := x) (y := y) (z := z) (w := w) hR s.cover (h false)
  have rl := on_grid (x := y) (y := x) (z := w) (w := z) hR s.cover (h true)
  have hp := s.pos
  have he : 0 < ε := by linarith only [hp, s.fine]
  have ht := toll_one s.budget_nonneg (half_pos he)
  have hT : 0 < toll N (ε/2) * R := by positivity
  have l1 := toll_tail s.budget_nonneg (half_pos he) hR l
  have l2 := toll_tail s.budget_nonneg (half_pos he) hR l.symm
  constructor
  · refine (units_le hR).mpr (recover_d hT (by positivity) ?_ lr rl
      (by linarith only [l1]) (by linarith only [l2]))
    linear_combination R ^ 2 * s.extra
  intro b t
  refine (units_le hR).mpr (le_trans ?_ (add_le_add le_rfl
    (show 3 * s.δ * R + ε/2 * R ≤ ε * R by linear_combination R * s.fine)))
  cases b
  · exact calls_outside hT (by positivity) (by positivity) lr l1
      (toll_tail s.budget_nonneg (half_pos he) hR r.symm) _
  · exact calls_outside hT (by positivity) (by positivity) rl l2
      (toll_tail s.budget_nonneg (half_pos he) hR r) _

end OAI.NumberTheory.Transcendence.VolumeComparison
