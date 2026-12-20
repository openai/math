module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Lattice

/-! Theta as an orbit sum on the Arakelov-divisor space. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real MeasureTheory NumberField
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

structure Point where
  J : FI K
  y : Y K

variable {K}

namespace Point

instance : MeasurableSpace (Point K) :=
  ⨅ J, MeasurableSpace.map (mk J) inferInstance

omit [NumberField K] in
lemma meas_mk (J : FI K) : Measurable (mk J) := by
  rw [measurable_iff_le_map]
  exact iInf_le (fun J ↦ MeasurableSpace.map (mk J) inferInstance) J

omit [NumberField K] in
lemma meas_of_mk {A : Type*} [MeasurableSpace A] {f : Point K → A}
    (h : ∀ J, Measurable (fun y ↦ f ⟨J,y⟩)) : Measurable f := by
  rw [measurable_iff_comap_le]
  refine le_iInf fun J s hs ↦ ?_
  obtain ⟨t,ht,rfl⟩ := hs
  exact h J ht

def vol : Measure (Point K) :=
  Measure.sum fun J ↦ volume.map (mk J)

lemma integrate {f : Point K → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂vol) = ∑' J, ∫⁻ y, f ⟨J,y⟩ := by
  rw [vol, lintegral_sum_measure]
  simp_rw [lintegral_map hf (meas_mk _)]

def D (p : Point K) : Point K := ⟨dual p.J, -p.y⟩

def shift (z : Y K) (p : Point K) : Point K := ⟨p.J, p.y + z⟩

def move (x : Kˣ) (p : Point K) : Point K := ⟨p.J / prin x, p.y + archLog x⟩

lemma meas_D : Measurable (@D K _ _) :=
  meas_of_mk fun J ↦ (meas_mk (dual J)).comp (by fun_prop)

omit [NumberField K] in
lemma meas_shift (z : Y K) : Measurable (shift z) :=
  meas_of_mk fun J ↦ (meas_mk J).comp (measurable_id'.add_const z)

lemma meas_move (x : Kˣ) : Measurable (move x) :=
  meas_of_mk fun J ↦ (meas_mk (J / prin x)).comp (measurable_id'.add_const (archLog x))

variable {f : Point K → ℝ≥0∞}

lemma integrate_D (hf : Measurable f) :
    (∫⁻ p, f (D p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp meas_D), integrate hf]
  unfold D
  refine Eq.trans (tsum_congr (fun J ↦ lintegral_neg_eq_self (fun y ↦ f ⟨dual J,y⟩))) ?_
  exact (Function.Involutive.toPerm dual dual_dual).tsum_eq (fun J ↦ ∫⁻ y, f ⟨J,y⟩)

lemma integrate_shift (hf : Measurable f) (z : Y K) :
    (∫⁻ p, f (shift z p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp (meas_shift z)), integrate hf]
  exact tsum_congr fun J ↦ lintegral_add_right_eq_self (fun y ↦ f ⟨J,y⟩) z

lemma integrate_move (hf : Measurable f) (x : Kˣ) :
    (∫⁻ p, f (move x p) ∂vol) = ∫⁻ p, f p ∂vol := by
  rw [integrate (hf.fun_comp (meas_move x)), integrate hf]
  refine Eq.trans (tsum_congr (fun J ↦
    lintegral_add_right_eq_self (fun y ↦ f ⟨J / prin x,y⟩) (archLog x))) ?_
  exact (Equiv.divRight (prin x)).tsum_eq (fun J ↦ ∫⁻ y, f ⟨J,y⟩)

lemma D_D (p : Point K) : D (D p) = p := by simp [D, dual_dual]

omit [NumberField K] in
lemma log_add (x y : Kˣ) : archLog (x*y) = archLog x + archLog y := by
  funext w
  rw [archLog, Units.val_mul, map_mul, log_mul (norm_place_pos w x).ne' (norm_place_pos w y).ne']
  rfl

lemma move_one (p : Point K) : move 1 p = p := by
  have e : archLog (1 : Kˣ) = 0 := by ext; simp [archLog]
  simp [move, e]

lemma move_move (x y : Kˣ) (p : Point K) :
    move y (move x p) = move (x*y) p := by
  simp [move, log_add, add_assoc, div_div]

lemma D_move (x : Kˣ) (p : Point K) :
    D (move x p) = move x⁻¹ (D p) := by
  have e : archLog x⁻¹ = -archLog x := by ext; simp [archLog]
  simp [D, move, e, div_eq_mul_inv, dual_mul, add_comm]

lemma shift_move (x : Kˣ) (z : Y K) (p : Point K) :
    shift z (move x p) = move x (shift z p) := by simp [shift, move, add_right_comm]

def b (p : Point K) := deg p.J p.y

lemma meas_b : Measurable (@b K _ _) := by
  refine meas_of_mk fun J ↦ ?_
  change Measurable (deg J)
  unfold deg sumArch; fun_prop

lemma b_D (p : Point K) : b (D p) = -b p := deg_dual ..

lemma sumArch_add (y z : Y K) : sumArch (y+z) = sumArch y + sumArch z := by
  simp [sumArch, mul_add, Finset.sum_add_distrib]

lemma b_shift (z : Y K) (p : Point K) : b (shift z p) = b p + sumArch z := by
  simp [b, deg, shift, sumArch_add, add_assoc]

lemma b_move (x : Kˣ) (p : Point K) : b (move x p) = b p := by
  have h : mass (prin x) = sumArch (archLog x) := mass_prin x
  simp [b, deg, move, div_eq_mul_inv, mass_mul, mass_inv, h, sumArch_add]
  ring

def weight (y : Y K) :=
  exp (-π * sumArch (fun w ↦ (exp (y w))^2))

open Classical in
/-- Single term x = 1 of theta, zero if not present. -/
def W (p : Point K) : ℝ≥0∞ :=
  if 1 ≤ p.J then ENNReal.ofReal (weight p.y) else 0

lemma meas_W : Measurable (@W K _ _) := by
  refine meas_of_mk fun J ↦ ?_
  by_cases h : 1 ≤ J
  · simp only [W, ite_eq_left h]
    unfold weight sumArch
    fun_prop
  · simp [W, h]

/-- Sum over orbits. -/
def sweep (g : Point K → ℝ≥0∞) (p : Point K) :=
  ∑' x : Kˣ, g (move x p)

lemma countable_units : Countable Kˣ := by
  have := countable_field K
  exact Units.val_injective.countable

lemma meas_sweep (hf : Measurable f) : Measurable (sweep f) := by
  have : Countable Kˣ := countable_units
  exact Measurable.tsum fun x ↦ hf.comp (meas_move x)

lemma sweep_move (x : Kˣ) (p : Point K) :
    sweep f (move x p) = sweep f p := by
  simp_rw [sweep, move_move]
  exact (Equiv.mulLeft x).tsum_eq (fun y ↦ f (move y p))

lemma W_support (p : Point K) (x : Kˣ) :
    0 < W (move x p) ↔ (x : K) ∈ p.J.val := by
  classical
  rw [W, ← prin_le, ← one_le_div p.J (prin x)]
  change ((0:ℝ≥0∞) < if 1 ≤ (move x p).J then _ else 0) ↔ 1 ≤ (move x p).J
  split <;> simp_all [weight, exp_pos]

lemma W_gau (p : Point K) (x : Kˣ) (hx : (x : K) ∈ p.J.val) :
    W (move x p) = ENNReal.ofReal (gau 1 (lat p.J p.y ⟨x,hx⟩)) := by
  have h : 1 ≤ (move x p).J := (one_le_div _ _).mpr ((prin_le _ _).mpr hx)
  rw [W, ite_eq_left h, weight, gau, qf_lat, mul_one]
  simp [move, exp_add, archLog, exp_log (norm_place_pos _ x)]

lemma theta_sweep (p : Point K) :
    ENNReal.ofReal (theta (lat p.J p.y)) = 1 + sweep W p := by
  classical
  rw [theta, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (gau_pos ..).le) (theta_conv ..),
    ENNReal.tsum_eq_add_tsum_ite (b := (0 : Node p.J))]
  rw [map_zero, show gau 1 (0 : Arch K → ℝ) = 1 by simp [gau, qf], ENNReal.ofReal_one]
  congr 1
  let i (x : Function.support (fun x ↦ W (move x p))) : Node p.J :=
    ⟨x.val,(W_support p x.val).mp (pos_iff_ne_zero.mpr x.property)⟩
  unfold sweep
  refine tsum_eq_tsum_of_ne_zero_bij i
    (fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))) ?_ ?_
  · intro g hg
    have hn : g.val ≠ 0 := by
      intro e
      obtain rfl : g = 0 := Subtype.ext e
      simp at hg
    exact ⟨⟨Units.mk0 g.val hn, ((W_support ..).mpr g.property).ne'⟩, rfl⟩
  · intro x
    have hx : i x ≠ 0 := fun h ↦ x.val.ne_zero (congrArg Subtype.val h)
    simpa only [ite_eq_right hx] using (W_gau p x.val (i x).property).symm

lemma poisson (p : Point K) :
    1 + sweep W p = ENNReal.ofReal (exp (-p.b)) * (1 + sweep W p.D) := by
  rw [← theta_sweep, ← theta_sweep, theta_eq, ENNReal.ofReal_mul (exp_pos _).le]
  rfl

lemma sweep_pos (p : Point K) : 0 < sweep W p := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Arch K))
  let x := latBasis p.J σ
  have hx : x.val ≠ 0 := fun h ↦ (latBasis p.J).ne_zero σ (Subtype.ext h)
  exact ((W_support p (Units.mk0 x.val hx)).mpr x.property).trans_le (show _ ≤ sweep W p from ENNReal.le_tsum (f := fun u => W (move u p)) (Units.mk0 x.val hx))

lemma sweep_lt_top (p : Point K) : sweep W p < ⊤ :=
  (le_add_self.trans_eq (theta_sweep p).symm).trans_lt ENNReal.ofReal_lt_top

def partition (p : Point K) := W p / sweep W p

lemma meas_partition : Measurable (@partition K _ _) := meas_W.div (meas_sweep meas_W)

lemma partition_mul (p : Point K) : partition p * sweep W p = W p :=
  ENNReal.div_mul_cancel (sweep_pos p).ne' (sweep_lt_top p).ne

lemma unity (p : Point K) : sweep partition p = 1 := by
  rw [sweep]
  simp_rw [partition, sweep_move, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.div_self (sweep_pos p).ne' (sweep_lt_top p).ne

lemma exchange {g : Point K → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f p * sweep g p ∂vol) = ∫⁻ p, sweep f p * g p ∂vol := by
  have : Countable Kˣ := countable_units
  simp_rw [sweep, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun x ↦ (hf.fun_mul (hg.fun_comp (meas_move x))).aemeasurable),
    lintegral_tsum (fun x ↦ ((hf.fun_comp (meas_move x)).fun_mul hg).aemeasurable)]
  refine Eq.trans ?_ ((Equiv.inv Kˣ).tsum_eq _)
  refine tsum_congr fun x ↦ ?_
  rw [← integrate_move (hf.fun_mul (hg.fun_comp (meas_move x))) x⁻¹]
  simp [move_move, move_one]

lemma swap {g : Point K → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p)
    (hg : Measurable g) (h : ∀ p, sweep g p = 1) :
    (∫⁻ p, f p * g p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  have sw (p : Point K) : sweep (fun p ↦ f p * g p) p = f p := by
    simp_rw [sweep, hp, ENNReal.tsum_mul_left]
    exact (congrArg (f p * ·) (h p)).trans (mul_one _)
  simpa only [unity, mul_one, sw] using exchange (hf.fun_mul hg) meas_partition

lemma invariant_shift (z : Y K) (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p) :
    (∫⁻ p, f (shift z p) * partition p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  rw [← integrate_shift ((hf.fun_comp (meas_shift z)).fun_mul meas_partition) (-z)]
  have h (p) : shift z (shift (-z) p) = p := by simp [shift]
  simp_rw [h]
  refine swap hf hp (meas_partition.fun_comp (meas_shift (-z))) (fun p ↦ ?_)
  simp_rw [sweep, shift_move]
  exact unity _

lemma invariant_D (hf : Measurable f)
    (hp : ∀ x p, f (move x p) = f p) :
    (∫⁻ p, f (D p) * partition p ∂vol) = ∫⁻ p, f p * partition p ∂vol := by
  rw [← integrate_D ((hf.fun_comp meas_D).fun_mul meas_partition)]
  simp_rw [D_D]
  refine swap hf hp (meas_partition.fun_comp meas_D) (fun p ↦ ?_)
  simp_rw [sweep, D_move]
  exact ((Equiv.inv Kˣ).tsum_eq (fun x ↦ partition (move x (D p)))).trans (unity (D p))

end Point

end OAI.NumberTheory.RankCircuits.Zeta
