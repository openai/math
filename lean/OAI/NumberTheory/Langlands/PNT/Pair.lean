module
public import OAI.NumberTheory.Langlands.PNT.PNTEuler

/-!
Pole-pair and cost bookkeeping.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

variable {K : Type} [Field K] [NumberField K]

namespace EulerEst

variable (D : EulerData K)

/-- Joint hypotheses used in the PNT and the zero-free region. -/
structure Pair (b : ℕ) (p q : ℂ) : Prop where
  tempered : D.Tempered
  continuation : D.HasContinuation
  fe : ∃ ε, D.HasFE ε
  order : D.completed.QuotOrderOne
  p_re : p.re = 1
  q_re : q.re = 0
  poles : ∀ z, D.completed.ord z < 0 → z = p ∨ z = q
  at_p : max (-D.completed.ord p) 0 = b
  at_q : max (-D.completed.ord q) 0 = b

/-- Positive multiplicity. -/
def mult (z : ℂ) : ℝ := max (D.completed.ord z : ℝ) 0

lemma mult_nonneg (z : ℂ) : 0 ≤ mult D z := le_max_right ..

lemma mult_pos {z : ℂ} : 0 < mult D z ↔ 0 < D.completed.ord z := by simp [mult]

lemma one_le_mult {z : ℂ} (hz : 0 < D.completed.ord z) : 1 ≤ mult D z :=
  le_trans (by exact_mod_cast (show 1 ≤ D.completed.ord z by omega)) (le_max_left ..)

variable {D} {b : ℕ} {p q : ℂ}

lemma Pair.ne (h : Pair D b p q) : p ≠ q :=
  fun e => one_ne_zero (h.p_re.symm.trans ((congrArg _ e).trans h.q_re))

lemma Pair.split (h : Pair D b p q) (z : ℂ) :
    mult D z = D.completed.ord z +
      (if z = p then (b : ℝ) else 0) + (if z = q then (b : ℝ) else 0) := by
  unfold mult
  by_cases hp : z = p
  · subst z; rw [ite_eq_left rfl, ite_eq_right h.ne, add_zero]
    exact_mod_cast (show max (D.completed.ord p) 0 = D.completed.ord p + b by
      rw [← h.at_p]; omega)
  rw [ite_eq_right hp, add_zero]
  by_cases hq : z = q
  · subst z; rw [ite_eq_left rfl]
    exact_mod_cast (show max (D.completed.ord q) 0 = D.completed.ord q + b by
      rw [← h.at_q]; omega)
  have : 0 ≤ D.completed.ord z := le_of_not_gt (fun a => (h.poles z a).elim hp hq)
  rw [ite_eq_right hq, add_zero, max_eq_left (by exact_mod_cast this)]

lemma Pair.hasSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Pair D b p q) {f : ℂ → E} {a : E}
    (hs : HasSum (fun z => (D.completed.ord z : ℝ) • f z) a) :
    HasSum (fun z => mult D z • f z) (a + (b : ℝ) • f p + (b : ℝ) • f q) := by
  have pole (c : ℂ) :
      HasSum (fun z => (if z = c then (b : ℝ) else 0) • f z) ((b : ℝ) • f c) := by
    simpa using hasSum_single c (f := fun z => (if z = c then (b : ℝ) else 0) • f z)
      (fun z hz => by simp [hz])
  simp_rw [h.split, add_smul]
  exact (hs.add (pole p)).add (pole q)

end EulerEst

open Real

variable (D : EulerData K) (b R : ℕ)

lemma max_le_logCost : max (log D.conductor) 0 ≤ logCost D :=
  le_add_of_nonneg_right
    (Multiset.sum_nonneg (by
      intro x hx; obtain ⟨μ,_,rfl⟩ := Multiset.mem_map.mp hx
      exact log_nonneg (by linarith [norm_nonneg μ])))

lemma conductor_le_logCost : log D.conductor ≤ logCost D :=
  (le_max_left ..).trans (max_le_logCost D)

lemma logCost_nonneg : 0 ≤ logCost D := (le_max_right ..).trans (max_le_logCost D)

lemma one_le_sizeCost : 1 ≤ sizeCost D b R := by
  unfold sizeCost; rw [add_assoc, add_assoc]; exact le_add_of_nonneg_right (by positivity)

lemma sizeCost_pos : 0 < sizeCost D b R := zero_lt_one.trans_le (one_le_sizeCost ..)

lemma pole_le_sizeCost : (b : ℝ) ≤ sizeCost D b R := by
  unfold sizeCost; rw [add_comm 1, add_assoc, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

lemma shifts_le_sizeCost : (D.shifts.card : ℝ) ≤ sizeCost D b R :=
  le_add_of_nonneg_left (by positivity)

lemma degree_le_sizeCost : (Module.finrank ℚ K : ℝ) * R ≤ sizeCost D b R :=
  (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 + b)).trans
    (le_add_of_nonneg_right (by positivity))

namespace EulerEst

def cost (x : ℝ) := logCost D + sizeCost D b R * x

lemma cost_mono : Monotone (cost D b R) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sizeCost_pos ..).le)

variable {x y c : ℝ}

lemma cost_log (hx : 0 ≤ x) : logCost D ≤ cost D b R x :=
  le_add_of_nonneg_right (mul_nonneg (sizeCost_pos ..).le hx)

lemma cost_size (hx : 1 ≤ x) : sizeCost D b R ≤ cost D b R x :=
  le_add_of_nonneg_of_le (logCost_nonneg D)
    (le_mul_of_one_le_right (sizeCost_pos ..).le hx)

lemma cost_pos (hx : 1 ≤ x) : 0 < cost D b R x :=
  (sizeCost_pos ..).trans_le (cost_size D b R hx)

lemma cost_le (hc : 1 ≤ c) (h : x ≤ c * y) : cost D b R x ≤ c * cost D b R y := by
  refine (cost_mono D b R h).trans ?_
  unfold cost
  rw [mul_add, mul_left_comm]
  exact add_le_add (le_mul_of_one_le_left (logCost_nonneg D) hc) le_rfl

end EulerEst
end OAI.NumberTheory.Langlands.PNT
