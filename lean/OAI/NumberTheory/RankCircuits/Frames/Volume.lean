module

public import Mathlib.MeasureTheory.Measure.Real
public import OAI.NumberTheory.RankCircuits.Frames.Expand
public import OAI.NumberTheory.RankCircuits.Frames.Size

/-!
# Volume of thick frames; covolume finiteness as a consequence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory Filter

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Borel ENNReal Matrix.Norms.Frobenius

private theorem fatou_count {X : Type*} [MeasurableSpace X] (m : Measure X)
    {I : ℕ → Type*} [∀ t, Fintype (I t)] [∀ t, Nonempty (I t)]
    (S : (t : ℕ) → I t → Set X) (hS : ∀ t i, MeasurableSet (S t i))
    (v : ℝ≥0∞) (h : ∀ t i, m (S t i) = v)
    (e : ℝ) (b : ∀ᵐ x ∂m, ∀ᶠ t in atTop,
      (Nat.card {i : I t // x ∉ S t i} : ℝ) ≤ Fintype.card (I t)*e) :
    ENNReal.ofReal (1-e) * m Set.univ ≤ v := by
  classical
  let w t := ENNReal.ofReal (Fintype.card (I t) : ℝ)⁻¹
  let g t i := (S t i).indicator (fun _ => w t)
  let f t x := ∑ i, g t i x
  have mg t i : Measurable (g t i) := measurable_const.indicator (hS ..)
  have mf t : Measurable (f t) := Finset.measurable_fun_sum _ (fun i _ => mg t i)
  have pos t : (0 : ℝ) < Fintype.card (I t) := Nat.cast_pos.mpr Fintype.card_pos
  have int t : ∫⁻ x, f t x ∂m = v := by
    unfold f
    rw [lintegral_finsetSum _ (fun i _ => mg t i)]
    simp_rw [g,lintegral_indicator_const (hS ..), h]
    rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (pos t).le,
      mul_inv_cancel₀ (pos t).ne', ENNReal.ofReal_one, one_mul]
  rw [← lintegral_const]
  have lim := lintegral_liminf_le (μ := m) (u := atTop) mf
  simp_rw [int,liminf_const] at lim
  refine le_trans (lintegral_mono_ae ?_) lim
  filter_upwards [b] with x bx
  refine le_liminf_of_le (h := ?_)
  filter_upwards [bx] with t ht
  rw [Nat.card_eq_fintype_card] at ht
  let p i := x ∈ S t i
  change ENNReal.ofReal (1-e) ≤ ∑ i, g t i x
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  apply le_add_right
  have eqw (i : Subtype p) : g t i.1 x = w t := by unfold g; rw [Set.indicator_of_mem i.2]
  simp_rw [eqw]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, le_div_iff₀ (pos t)]
  have eq := Fintype.sum_subtype_add_sum_subtype p (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at eq
  unfold p at *
  linarith

def twist : Bool → GL n ℝ → GL n ℝ
  | false => id
  | true => dual

def zone (b : Bool) : Set (GL n ℝ) :=
  {g | threshold (Fintype.card n)^2 ≤ thick (twist b g)}

theorem measurable_zone (b) : MeasurableSet (zone (n := n) b) :=
  measurableSet_le measurable_const (measurable_thick.comp
    (by cases b; exact measurable_id; exact measurable_dual))

variable [Nonempty n]

theorem zone_bound (b : Bool) :
    ENNReal.ofReal (1-error (Fintype.card n)) * μ (n := n) Set.univ ≤ μ (zone (n := n) b) := by
  let i : n := Classical.arbitrary _
  let S t (r : Blow.Sample n t) :=
    {g | threshold (Fintype.card n)^2 ≤ thick (Blow.A i r * twist b g)}
  have act t (r : Blow.Sample n t) :=
    preserving (a := twist b (Blow.A i r)) (by cases b <;> simp [twist,Blow.abdet_A])
  have eq t (r : Blow.Sample n t) :
      S t r = (fun g => returnTo (twist b (Blow.A i r) * g)) ⁻¹' zone b := by
    ext g
    cases b
    · simp [S,zone,return_eq,twist,thick_zg]
    · simp only [S,zone,return_eq,twist,Set.mem_ofPred_eq,Set.mem_preimage,thick_dual_zg]
      rw [dual_mul,dual_dual]
  apply fatou_count μ S
  · intro t r
    rw [eq]
    exact (measurable_zone _).preimage (act ..).measurable
  · intro t r
    rw [eq]
    exact (act ..).measure_preimage (measurable_zone _).nullMeasurableSet
  · filter_upwards [μ_supported] with g hg
    have h : twist b g ∈ band := by
      cases b
      · exact hg.2
      · simpa [band,twist] using band_inv hg.2
    simp only [S,Set.mem_ofPred_eq,not_le]
    exact Blow.rarely h i

theorem radius_eq (d) : (radius d : ℝ) = basisFactor d / threshold d := by
  rw [threshold,div_inv_eq_mul]; simp [radius,basisFactor]

private theorem via_radius {d} (hd : 0 < d) {t x : ℝ}
    (lo : threshold d ^ 2 ≤ t) (hi : t * x ^ 2 ≤ basisFactor d) : x ≤ radius d := by
  rw [radius_eq,le_div_iff₀ (threshold_pos d),mul_comm]
  have b := one_le_basisFactor hd
  apply le_of_sq_le_sq _ (by linarith)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right lo (sq_nonneg x)).trans (hi.trans (by nlinarith))

theorem norm_bound {g : GL n ℝ} (h : g ∈ zone true) (h' : g ∈ body) :
    ‖g.val‖ ≤ radius (Fintype.card n) :=
  via_radius Fintype.card_pos h (isRegion.sub h'.1).1

theorem norm_inv_bound {g : GL n ℝ} (h : g ∈ zone false) (h' : g ∈ body) :
    ‖g⁻¹.val‖ ≤ radius (Fintype.card n) :=
  via_radius Fintype.card_pos h (isRegion.sub h'.1).2

instance : IsFiniteMeasure (μ (n := n)) := by
  constructor
  have h := zone_bound (n := n) true
  rw [μ_apply (zone _)] at h
  have lt := h.trans_lt ((measure_mono (fun g hg => norm_bound hg.1 hg.2)).trans_lt
    (vol_norm_le_lt_top _))
  have p : 0 < 1-error (Fintype.card n) := by
    linarith [error_le (Fintype.card_pos (α := n))]
  by_contra! ge
  rw [top_le_iff.mp ge, ENNReal.mul_top (ENNReal.ofReal_pos.mpr p).ne'] at lt
  exact lt.false

/-- The high-probability core, to be discretized. -/
def core : Set (GL n ℝ) := zone false ∩ zone true ∩ body

theorem measurable_core : MeasurableSet (core (n := n)) :=
  ((measurable_zone _).inter (measurable_zone _)).inter measurable_body

theorem μ_real_pos : 0 < (μ (n := n)).real Set.univ :=
  ENNReal.toReal_pos μ_pos.ne' (measure_ne_top _ _)

theorem inter_high {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
    {s t : Set X} {e : ℝ} (hs : MeasurableSet s)
    (h : (1-e) * m.real Set.univ ≤ m.real s)
    (h' : (1-e) * m.real Set.univ ≤ m.real t) :
    (1-2*e) * m.real Set.univ ≤ m.real (s ∩ t) := by
  linarith [measureReal_union_add_inter' (μ := m) (t := t) hs,
    measureReal_mono (μ := m) (Set.subset_univ (s ∪ t))]

theorem core_bound :
    (1-2*error (Fintype.card n)) * (μ (n := n)).real Set.univ ≤
      (μ (n := n)).real core := by
  have hi b : (1-error (Fintype.card n)) * (μ (n := n)).real Set.univ ≤
      (μ (n := n)).real (zone b) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (zone_bound (n := n) b)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (by linarith [error_le (Fintype.card_pos (α := n))])] at h
    exact h
  apply (inter_high (measurable_zone false) (hi false) (hi true)).trans_eq
  simp [Measure.real, μ_apply, core, Set.inter_assoc]

end OAI.NumberTheory.RankCircuits.Frames
