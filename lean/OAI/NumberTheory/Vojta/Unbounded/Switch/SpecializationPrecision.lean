module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation
public import OAI.NumberTheory.Vojta.Unbounded.Switch.ProjectiveLineSpecialization
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Vojta.Unbounded.Switch.PlaceSums
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# Precision estimates for specializations

As in Main proof of `lem:switch`, the local precision needed for a
specialization of a rational function costs at most the total step cost
plus heights and a constant (all at scale `O(H)`). A single specialization
condition thus produces an affordable precision. We can then dominate any
finite number of these precisions by a common one.

All that is needed of the specializations is a local comparison on
representatives, for cocountably many parameters.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Real Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding Good height

variable {s : Stage}

/-- Affordable precision: cost `O(H)` when summed over `S`. -/
public structure Precision (S : ∀ i, Finset (Place (s.F i)))
    (q : ∀ i, Place (s.F i) → ℝ) : Prop where
  nonneg : ∀ i v, 0 ≤ q i v
  small : ∃ C : ℝ, ∀ᶠ i in s.u, ∑ v ∈ S i, v.weight * q i v ≤ C * s.H i

variable {S : ∀ i, Finset (Place (s.F i))} {q r : ∀ i, Place (s.F i) → ℝ}
variable {I : Type} {x : I → s.K}

private lemma Precision.add (hq : Precision S q) (hr : Precision S r) :
    Precision S (fun i v => q i v + r i v) := by
  obtain ⟨A, hA⟩ := hq.small
  obtain ⟨B, hB⟩ := hr.small
  refine ⟨fun i v => add_nonneg (hq.nonneg i v) (hr.nonneg i v), A + B, ?_⟩
  filter_upwards [hA, hB] with i ha hb
  simpa only [mul_add, add_mul, Finset.sum_add_distrib] using add_le_add ha hb

public lemma precision_upper [Finite I] {p : I → ∀ i, Place (s.F i) → ℝ}
    (h : ∀ j, Precision S (p j)) :
    ∃ q, Precision S q ∧ ∀ j, p j ≤ q := by
  let P := Subtype (Precision S)
  have : Nonempty P := ⟨⟨fun _ _ => 0, fun _ _ => le_rfl, 0, by simp⟩⟩
  have : IsDirectedOrder P := by
    constructor
    intro a b
    exact ⟨⟨_, a.2.add b.2⟩, fun i v => le_add_of_nonneg_right (b.2.nonneg i v),
      fun i v => le_add_of_nonneg_left (a.2.nonneg i v)⟩
  obtain ⟨q, hq⟩ := Finite.exists_le (fun j => (⟨_, h j⟩ : P))
  exact ⟨q.1, q.2, hq⟩

private lemma Admissible.precision_step (h : Admissible x S) :
    Precision S (fun _ v => ArithmeticJacobian.step v) :=
  ⟨fun _ _ => ArithmeticJacobian.step_nonneg _, h.small⟩

private lemma precision_arch {C : ℝ} (hC : 0 ≤ C) :
    Precision S (fun _ v => arch v C) := by
  refine ⟨fun _ v => arch_nonneg v hC, 1, ?_⟩
  filter_upwards [s.tends.eventually (eventually_ge_atTop C)] with i hi
  rw [one_mul]
  exact (sum_le_hasMean (hasMean_arch _) (fun v => arch_nonneg v hC) _).trans hi

public lemma precision_log_one (z : s.K) :
    Precision S (fun i v => log (max (v.abv (s.ev z i)) 1)) := by
  obtain ⟨C, hC⟩ := s.ev_height z
  refine ⟨fun _ _ => log_nonneg (le_max_right _ _), C, ?_⟩
  filter_upwards [hC] with i hi
  exact (sum_le_hasMean (hasMean_log_one _) (fun _ => log_nonneg (le_max_right _ _)) _).trans hi

open Polynomial

/-- A bound on polynomial values in the unit box, at the level
of representatives. -/
private lemma precision_polynomial (S : ∀ i, Finset (Place (s.F i))) (p : Polynomial s.K) :
    ∃ q, Precision S q ∧
      ∀ u : s.K, ∀ᶠ i in s.u, ∀ v : Place (s.F i), v.abv (s.ev u i) ≤ 1 →
        v.abv (s.ev (p.eval u) i) ≤ exp (q i v) := by
  obtain ⟨q, hq, bound⟩ := precision_upper (S := S) fun j : p.support =>
    precision_log_one (p.coeff j)
  refine ⟨_, (precision_arch (show 0 ≤ log p.support.card from log_natCast_nonneg _)).add hq, ?_⟩
  intro u
  rw [eval_eq_sum, sum_def]
  let t (j : ℕ) := p.coeff j * u ^ j
  have hm : ∀ᶠ i in s.u, ∀ j ∈ p.support,
      s.ev (t j) i = s.ev (p.coeff j) i * s.ev u i ^ j := by
    rw [eventually_all_finset]
    intro j _
    filter_upwards [s.ev_mul (p.coeff j) (u ^ j), s.ev_pow u j] with _ hm hp
    rwa [← hp]
  filter_upwards [hm, s.ev_sum p.support t] with i hm hs v hu
  rw [hs, exp_add]
  refine (isSeminorm_abv v).sum_bound (exp_pos _).le (fun j hj => ?_)
  rw [abv_place, hm j hj, map_mul, map_pow]
  apply (mul_le_of_le_one_right (v.abv.nonneg _)
    (pow_le_one₀ (v.abv.nonneg _) hu)).trans
  exact (le_max_left _ 1).trans ((le_exp_log _).trans
    (exp_le_exp.mpr (bound ⟨j, hj⟩ i v)))

private lemma add_one_estimate {F : Type} [Field F] [NumberField F]
    (v : Place F) (a : F) (ha : v.abv a ≤ exp (-(ArithmeticJacobian.step v + arch v (log 2)))) :
    1 ≤ exp (arch v (log 2)) * v.abv (a + 1) ∧
    v.abv (a + 1) ≤ exp (arch v (log 2)) := by
  by_cases hv : v.IsInf
  · rw [arch_eq hv]
    rw [arch_eq hv] at ha
    replace ha := ha.trans (exp_le_exp.mpr (neg_le_neg
      (le_add_of_nonneg_left (ArithmeticJacobian.step_nonneg _))))
    rw [exp_neg, exp_log (by norm_num)] at ha
    rw [exp_log (by norm_num)]
    have h₁ := v.abv.add_le (-a) (a + 1)
    have h₂ := v.abv.add_le a 1
    rw [neg_add_cancel_left, map_one, v.abv.map_neg] at h₁
    rw [map_one] at h₂
    constructor <;> linarith
  · rw [arch_eq_zero hv, add_zero] at ha
    have hpos : 0 < ArithmeticJacobian.step v := by
      cases v with
      | inf => exact (hv rfl).elim
      | fin v => exact ArithmeticJacobian.step_fin_pos v
    have hlt : v.abv a < v.abv 1 := by
      rw [map_one]
      exact ha.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hpos))
    rw [arch_eq_zero hv, exp_zero, one_mul, (v.isNonarchimedean hv).add_eq_max_of_ne v.abv.map_neg hlt.ne,
      max_eq_right hlt.le, map_one]
    exact ⟨le_rfl, le_rfl⟩

private lemma precision_normalized (hS : Admissible x S)
    (p : Polynomial s.K) (hp : p.eval 0 = 1) :
    ∃ q, Precision S q ∧
      ∀ u : s.K, ∀ᶠ i in s.u, ∀ v : Place (s.F i), v.abv (s.ev u i) ≤ exp (-q i v) →
        1 ≤ exp (arch v (log 2)) * v.abv (s.ev (p.eval u) i) ∧
        v.abv (s.ev (p.eval u) i) ≤ exp (arch v (log 2)) := by
  have hd : X ∣ p - 1 := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero, eval_sub,
    eval_one, hp, sub_self])
  obtain ⟨f, hf⟩ := hd
  obtain ⟨r, hr, hbound⟩ := precision_polynomial S f
  have hq := (hS.precision_step.add (precision_arch (show 0 ≤ log 2 from
    log_nonneg (by norm_num)))).add hr
  refine ⟨_, hq, fun u => ?_⟩
  rw [sub_eq_iff_eq_add.mp hf, eval_add, eval_mul, eval_X, eval_one]
  filter_upwards [s.ev_add (u * f.eval u) 1, s.ev_one,
    s.ev_mul u (f.eval u), hbound u] with i ha h1 hm hb v hv
  rw [ha, h1, hm]
  apply add_one_estimate
  rw [map_mul]
  specialize hb v (hv.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (hq.nonneg i v))))
  have := mul_le_mul hv hb (v.abv.nonneg _) (exp_pos _).le
  rwa [← exp_add, neg_add', sub_add_cancel] at this

/-- Precision sufficient to compare a function with its specialization.
For a generic `t`, at places satisfying that precision, eventually the
local norm of the function is no smaller than that of the specialization,
up to a factor of 4 at infinity. -/
public theorem precision_specializes (hS : Admissible x S)
    {g : s.K → s.K} {j : s.K} {z : Option s.K}
    (h : Specializes z g j) (hj : j ≠ 0) :
    ∃ q, Precision S q ∧
      ∀ᶠ t in cocountable, ∀ᶠ i in s.u, ∀ v : Place (s.F i),
        v.abv (s.ev (coord z t) i) ≤ exp (-q i v) →
        v.abv (s.ev j i) ≤ v.abv (s.ev (g t) i) * exp (arch v (log 4)) := by
  obtain ⟨f, d, hf, hd, hfd⟩ := h
  let n := C j⁻¹ * f
  obtain ⟨qn, hn, bn⟩ := precision_normalized hS n
    (by dsimp [n]; rw [eval_mul, eval_C, hf, inv_mul_cancel₀ hj])
  obtain ⟨qd, hd', bd⟩ := precision_normalized hS d hd
  refine ⟨_, hn.add hd', ?_⟩
  filter_upwards [hfd] with t ht
  let u := coord z t
  have he : j * n.eval u = g t * d.eval u := by
    dsimp [n, u]
    rw [eval_mul, eval_C, mul_inv_cancel_left₀ hj, ht]
  filter_upwards [s.ev_mul j (n.eval u), s.ev_mul (g t) (d.eval u),
    bn u, bd u] with i en ed bn bd v hv
  have h₁ := (bn v (hv.trans (exp_le_exp.mpr (neg_le_neg
    (le_add_of_nonneg_right (hd'.nonneg i v)))))).1
  have h₂ := (bd v (hv.trans (exp_le_exp.mpr (neg_le_neg
    (le_add_of_nonneg_left (hn.nonneg i v)))))).2
  rw [mul_comm] at h₁
  refine (le_mul_of_one_le_right (v.abv.nonneg _) h₁).trans ?_
  rw [← mul_assoc, ← map_mul, ← en, he, ed, map_mul, mul_assoc,
    show log 4 = log 2 + log 2 by rw [← log_mul]; all_goals norm_num,
    arch_add, exp_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) (v.abv.nonneg _)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
