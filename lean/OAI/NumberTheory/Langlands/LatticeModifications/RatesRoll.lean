module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune
import OAI.NumberTheory.Langlands.LatticeModifications.Frac
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.Langlands.LatticeModifications.LeafJob

/-!
# Turn a word into a collection of leaf jobs

`Roll` doesn't involve geometry. The scanner on each chip runs at
that chip's score. The worker runs are always at score zero. For
combining these jobs in the geometry one has to further specify which
slots belong to the same point (pose), as well as routes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

structure Roll where
  A : Badges
  x : Badge → Chip
  m : Badge → Micro
  score : Badge → ℝ
  P : Reserve

namespace Roll

open Real

variable (r : Roll) {Leg : Type} {c : ClockData Leg} (h : Chassis c)

abbrev leaves (b : Badge) := (r.P.bits b).leaves (r.m b)

/-- Flat index for leaf jobs. -/
abbrev Index := Σ b : r.A, ↥(r.leaves b)

/-- Per-leaf score. -/
def ask (b : Badge) : (r.m b).Leaf → ℝ
  | none => r.score b
  | some _ => 0

abbrev leaf (b : Badge) (l : (r.m b).Leaf) : LeafJob h :=
  ⟨r.x b, r.m b, l, r.ask b l⟩

abbrev job (i : r.Index) : LeafJob h := r.leaf h i.1 i.2

lemma sum (f : ∀ b : Badge, (r.m b).Leaf → ℝ) :
    ∑ i : r.Index, f i.1 i.2 = ∑ b ∈ r.A, ∑ l ∈ r.leaves b, f b l := by
  rw [Fintype.sum_sigma, ← Finset.sum_attach r.A]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_attach (r.leaves b) (f b)

lemma prod (f : ∀ b : Badge, (r.m b).Leaf → ℝ) :
    ∏ i : r.Index, f i.1 i.2 = ∏ b ∈ r.A, ∏ l ∈ r.leaves b, f b l := by
  rw [Fintype.prod_sigma, ← Finset.prod_attach r.A]
  refine Finset.prod_congr rfl fun b _ => Finset.prod_attach (r.leaves b) (f b)

lemma sum_ask (b : Badge) : ∑ l ∈ r.leaves b, r.ask b l = r.score b := by
  rw [Finset.sum_eq_single_of_mem none _ _]
  · rfl
  · exact (TrimBits.scanner ..).mpr rfl
  · rintro (_|w) _ h
    · exact False.elim (h rfl)
    · rfl

lemma prod_mass :
    ∏ i, (r.job h i).mass =
      r.P.mass r.A r.m * exp (-∑ b ∈ r.A, r.score b) := by
  rw [r.prod (fun b l => (r.leaf h b l).mass)]
  change (∏ b ∈ r.A, ∏ l ∈ r.leaves b, (r.m b).tail * exp (-r.ask b l)) = _
  simp only [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.sum_neg_distrib,
    sum_ask]
  rfl

end Roll
end OAI.NumberTheory.Langlands.LatticeModifications.Rates

end
end

/-!
## Summing leaf apertures

The scanner aperture tends to zero. Workers' apertures give exactly
their shares in the polarization over variants and summands, up to a
single calibration factor close to one (incorporating rate roundoff).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Filter Topology

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable (h : Chassis c) (x : Chip) (m : Micro)

namespace ClockData

variable (c)

/-- Delivered variant width (rate roundoff included) on a worker leaf. -/
def variantPaid (w : m.Worker) : ℝ :=
  ∑ j : m.Recut, m.wt (c.workerW x m w j) * m.workerAmp * exp (-j.val)

lemma variantPaid_spec (w : m.Worker) :
    c.variantWidth x m w ≤ c.variantPaid x m w ∧
    c.variantPaid x m w ≤ c.variantWidth x m w * (1 + exp (-m.M)) := by
  have e : c.variantWidth x m w =
      ∑ j : m.Recut, c.workerW x m w j * m.workerAmp * exp (-j.val) := by
    simp only [workerW_width, ← Finset.mul_sum]
    rw [show (∑ j : m.Recut, m.prob j) = 1 from (Finset.sum_attach _ _).trans m.sum_prob]
    exact (mul_one _).symm
  rw [e, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun j _ => ?_
    gcongr
    exact m.le_wt (by positivity)
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_right_comm _ (exp _), mul_right_comm _ m.workerAmp (1+_)]
    gcongr
    exact m.wt_le (by positivity)

end ClockData

namespace Chassis

lemma sum_worker (w : m.Worker) (f : c.Variant → c.Summand → ℝ) :
    ∑ r, h.wt x m (some w) r * x.leafAmp m (some w) * exp (-h.shift m (some w) r) *
      f (h.variant m (some w) r) (h.summand m (some w) r) =
    c.variantPaid x m w * ∑ v, ∑ s, f v s := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ClockData.variantPaid, Finset.sum_mul]
  rfl

lemma aperture_worker (w : m.Worker) :
    h.aperture x m (some w) = c.variantPaid x m w *
      (Fintype.card c.Variant * (Fintype.card c.Summand : ℝ)) := by
  simpa only [aperture, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using h.sum_worker x m w (fun _ _ => 1)

lemma aperture_worker_le (w : m.Worker) :
    h.aperture x m (some w) ≤ m.frac w * (2 * x.width * Fintype.card c.Summand) := by
  rw [aperture_worker]
  have hV : 0 < (Fintype.card c.Variant : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := c.Variant))
  have hM : exp (-m.M) ≤ 1 := exp_le_one_iff.mpr (by linarith [m.M_pos])
  have le : c.variantPaid x m w ≤ c.variantWidth x m w * 2 :=
    (c.variantPaid_spec x m w).2.trans (by gcongr; linarith)
  refine le_trans (mul_le_mul_of_nonneg_right le (by positivity)) ?_
  rw [ClockData.variantWidth]
  apply le_of_eq
  field_simp


lemma aperture_scan_le :
    h.aperture x m none ≤ m.lg ^ (-1 : ℝ) * (2 * Fintype.card h.ScannerRow) := by
  rw [aperture]
  have e (r : h.ScannerRow) :
      h.target x m none r * x.leafAmp m none ≤ m.lg ^ (-1 : ℝ) := by
    change _ * x.amp m ≤ _
    have gl := m.lg_gt.le
    rcases r with i|_|i
    · rw [target, Chip.smoothW, div_mul_cancel₀ _ (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le gl (by norm_num)
    · rw [target, Chip.detW, div_mul_cancel₀ _ (by positivity)]
      have h : m.lg ≤ m.M := Real.log_le_self m.M_pos.le
      exact (Real.rpow_le_rpow_of_nonpos m.lg_pos h (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le gl (by norm_num))
    · rw [target, Chip.oscW, div_mul_cancel₀ _ (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le gl (by norm_num)
  apply le_trans (b := ∑ _ : h.ScannerRow, m.lg ^ (-1 : ℝ) * 2)
  · refine Finset.sum_le_sum fun r _ => ?_
    rw [shift, neg_zero, exp_zero, mul_one]
    refine (mul_le_mul_of_nonneg_right (m.wt_le (h.target_pos x m none r)) (by positivity)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (e r) (by
      linarith [exp_le_one_iff.mpr (neg_nonpos.mpr m.M_pos.le)]) (by positivity) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

def chipAperture : ℝ := 2 * Fintype.card h.ScannerRow + 2 * x.width * Fintype.card c.Summand

lemma sum_aperture_le : (∑ l, h.aperture x m l) ≤ h.chipAperture x := by
  rw [Fintype.sum_option, chipAperture]
  apply add_le_add
  · refine (h.aperture_scan_le x m).trans <| mul_le_of_le_one_left (by positivity) ?_
    simpa [Real.rpow_neg m.lg_pos.le] using one_div_le_one_div_of_le (by norm_num) m.lg_gt.le
  · refine (Finset.sum_le_sum fun w _ => h.aperture_worker_le x m w).trans ?_
    rw [← Finset.sum_mul, m.frac_sum, one_mul]

end Chassis

lemma BigMicro.aperture_scan {I : Type*} {U : UFrame I} {m : I → Micro} (hm : BigMicro U m) :
    Tendsto (fun i => h.aperture x (m i) none) U.f (𝓝 0) := by
  apply squeeze_zero (fun i => h.aperture_nonneg _ _ _) (fun i => h.aperture_scan_le _ _)
  simpa only [zero_mul, Function.comp_apply] using
    ((tendsto_rpow_neg_atTop one_pos).comp hm.lg).mul_const (2 * (Fintype.card h.ScannerRow : ℝ))

end OAI.NumberTheory.Langlands.LatticeModifications

end
end

/-!
## Roll speed estimates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Real Filter Topology

/-- A coarse nonasymptotic bound on the number of leaves on a chip. -/
public lemma Micro.card_leaf_bound (m : Micro) :
    (Fintype.card m.Leaf : ℝ) ≤ 5 * m.lg := by
  rw [card_leaf, trunc]
  push_cast
  suffices (⌊log (log m.lg)⌋₊ : ℝ) ≤ m.lg by linarith [m.lg_gt]
  rcases le_total (log (log m.lg)) 0 with h|h
  · rw [Nat.floor_of_nonpos h, Nat.cast_zero]
    exact m.lg_pos.le
  · exact (Nat.floor_le h).trans ((log_le_self (log_pos m.lg_gt).le).trans
      (log_le_self m.lg_pos.le))

namespace Rates

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c)

namespace Roll

variable (r : Roll)

private lemma chipCount (b : Badge) :
    ∑ _l ∈ r.leaves b, (((r.m b).lg) ^ 2)⁻¹ ≤ 5 * ((r.m b).lg)⁻¹ := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have h : ((r.leaves b).card : ℝ) ≤ 5 * (r.m b).lg :=
    le_trans (by exact_mod_cast Finset.card_le_univ (r.leaves b)) (r.m b).card_leaf_bound
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans
  apply le_of_eq
  field_simp

omit [Fintype Leg] in
private lemma count :
    ∑ i, ((r.job h i).m.lg ^ 2)⁻¹ ≤ ∑ b ∈ r.A, 5 * (r.m b).lg⁻¹ := by
  rw [r.sum (fun b _ => ((r.m b).lg ^ 2)⁻¹)]
  exact Finset.sum_le_sum fun b _ => r.chipCount b

private lemma aperture :
    ∑ i, (r.job h i).aperture ≤ ∑ b ∈ r.A, h.chipAperture (r.x b) := by
  rw [r.sum (fun b l => (r.leaf h b l).aperture)]
  refine Finset.sum_le_sum fun b _ => le_trans ?_ (h.sum_aperture_le _ (r.m b))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ =>
    h.aperture_nonneg _ _ _

end Roll

/-- For a fixed word it suffices that all individual chip speeds are
large, and their scores modestly bounded. The reserve may vary. -/
public lemma fast_roll {I : Type*} (U : UFrame I) (A : Badges) (x : Badge → Chip)
    (m : I → Badge → Micro) (s : I → Badge → ℝ) (P : I → Reserve)
    (big : ∀ b ∈ A, BigMicro U (fun i => m i b))
    (bound : ∀ b ∈ A, ∀ᶠ i in U.f, |s i b| ≤ (m i b).lg) :
    FastJobs U (fun i => (Roll.mk A x (m i) (s i) (P i)).job h) := by
  let r i : Roll := ⟨A, x, m i, s i, P i⟩
  constructor
  · have hi : Tendsto (fun i => ∑ b ∈ A, 5 * (m i b).lg⁻¹) U.f
        (𝓝 (∑ _ ∈ A, (5:ℝ) * 0)) :=
      tendsto_finsetSum A fun b hb => (big b hb).lg.inv_tendsto_atTop.const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at hi
    exact squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun i => (r i).count h) hi
  · exact ⟨∑ b ∈ A, h.chipAperture (x b), Eventually.of_forall fun i => (r i).aperture h⟩
  · intro t
    have ok : ∀ᶠ i in U.f, ∀ b : A,
        t (x b) ≤ (m i b).M ∧ |s i b| ≤ (m i b).lg :=
      eventually_all.mpr fun b =>
        ((big b b.2).eventually (eventually_ge_atTop (t (x b)))).and (bound b b.2)
    filter_upwards [ok] with i hi
    rintro ⟨b,l,_⟩
    refine ⟨(hi b).1, ?_⟩
    cases l with
    | none => exact (hi b).2
    | some _ => exact show |(0:ℝ)| ≤ (m i b).lg by rw [abs_zero]; positivity

end Rates
end OAI.NumberTheory.Langlands.LatticeModifications
