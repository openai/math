module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Course.Residual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finishing exchange estimates

Pass from finite trial bounds to a coarse-bin bound, then to the limit
of quadrature with shrinking collars.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Filter Topology Finset

variable {W J : Type*} [AddCommGroup W] [Module ℝ W] {m : ℕ}
  (D : Course W J) (c : Collar W)

private lemma tendsto_fee (m : ℕ) (c : ℝ) :
    Tendsto (fun n : ℝ => (n + c)^m / n^m) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℝ => 1 + c / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id)
  have q := h.pow m
  rw [one_pow] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [← div_pow]
  congr 1
  field_simp

/-- Cost bound for a cell trial. `r` is a bound for the gate kernel
on that cell. -/
def Bound (m : ℕ) (a v n area paired r : ℝ) : Prop :=
  |(n + c.shift)^m * paired - a * (D.κ * area * (n^m * v))| ≤
    |a| * (D.T / n^m * (area * D.residual c n + 4 * r))

variable {D c} {a v n area paired : ℝ} {M : Type*}

theorem Bound.mono {r r' : ℝ} (h : Bound D c m a v n area paired r)
    (ht : 0 ≤ D.T) (hn : 0 < n) (rr' : r ≤ r') :
    Bound D c m a v n area paired r' :=
  h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by gcongr) (div_nonneg ht (pow_nonneg hn.le _))) (abs_nonneg _))

theorem Bound.sum {s : Finset M} {area paired r : M → ℝ}
    (h : ∀ i ∈ s, Bound D c m a v n (area i) (paired i) (r i)) :
    Bound D c m a v n (∑ i ∈ s, area i) (∑ i ∈ s, paired i) (∑ i ∈ s, r i) := by
  unfold Bound
  simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private theorem Bound.rearrange {ε : ℝ} (hn : 0 < n)
    (h : Bound D c m a v n area paired (ε * n^(m+m))) :
    |((n + c.shift)^m / n^m) * paired - a * (D.κ * area * v)| ≤
      |a| * (D.T * (area * (D.residual c n / n^(m+m)) + 4 * ε)) := by
  apply (mul_le_mul_iff_right₀ (pow_pos hn m)).mp
  rw [← abs_of_pos (pow_pos hn m), ← abs_mul, abs_of_pos (pow_pos hn m)]
  refine le_trans ?_ (le_trans h ?_)
  · apply le_of_eq
    congr 1
    field_simp
  · apply le_of_eq
    rw [pow_add]
    field_simp

private lemma limit_small {x : ℝ} (f : ℝ → ℝ) (cf : Continuous f)
    (h : ∀ ε, 0 < ε → x ≤ f ε) : x ≤ f 0 :=
  ge_of_tendsto ((cf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi _)))
    (eventually_mem_nhdsWithin.mono h)

theorem bound_limit [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (hD : D.Valid m) (hc : ExcLead (m + m) m D.κ c.R c.G)
    {w : ℝ → ℝ} (hw : Tendsto w atTop (𝓝 v))
    (h : ∀ ε, 0 < ε → ∃ᶠ n in atTop, Bound D c m a (w n) n area paired (ε * n^(m+m))) :
    |paired - a * (D.κ * area * v)| ≤ |a| * D.T * D.κ * area * D.error c := by
  let f (ε : ℝ) := |a| * (D.T * (area * (D.κ * D.error c) + 4 * ε))
  have : |a| * D.T * D.κ * area * D.error c = f 0 := by unfold f; ring
  rw [this]
  apply limit_small f (by unfold f; fun_prop)
  intro ε hε
  rw [← one_mul paired]
  refine le_of_tendsto_of_tendsto_of_frequently
    (((tendsto_fee m c.shift).mul_const paired).sub
      ((hw.const_mul (D.κ * area)).const_mul a)).abs
    ((((Tendsto.const_mul area (D.residual_growth c hD hc)).add_const (4 * ε)).const_mul D.T
      ).const_mul |a|) ?_
  exact ((h ε hε).and_eventually (eventually_gt_atTop (0 : ℝ))).mono
    fun _ hn => hn.1.rearrange hn.2

theorem finish {M : Type*} {area pair : M → ℝ} {Ω : M}
    {T κ reading : ℝ}
    (h : ∀ ε, 0 < ε → ∃ (s : Finset M) (v : M → ℝ),
      |reading - ∑ i ∈ s, area i * v i| ≤ ε ∧
      ∑ i ∈ s, area i = area Ω ∧ ∑ i ∈ s, pair i = pair Ω ∧
      ∀ i ∈ s, |pair i - a * (κ * area i * v i)| ≤ |a| * T * κ * area i * ε) :
    pair Ω = a * (κ * reading) := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  let f (ε : ℝ) := |a| * T * κ * area Ω * ε + |a * κ| * ε
  rw [show 0 = f 0 by simp [f]]
  apply limit_small f (by unfold f; fun_prop)
  intro ε hε
  obtain ⟨s,v,hv,ha,hp,he⟩ := h ε hε
  rw [← mul_assoc]
  refine (abs_sub_le _ (a * κ * ∑ i ∈ s, area i * v i) _).trans (add_le_add ?_ ?_)
  · rw [← hp, ← ha, mul_sum, ← sum_sub_distrib, mul_sum, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i hi => by
      simpa only [mul_assoc] using he i hi
  · rw [abs_sub_comm, ← mul_sub, abs_mul]
    gcongr

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
