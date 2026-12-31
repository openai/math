module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Normalizer
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Poly

/-!
# Detector archimedean audit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Offer

open Bose Tensor Real Polynomial

variable {b : Blade} (o : Offer b)

/-- Weight of variable inserted at clipping root. -/
def rho : Arm → ℝ
  | .primary => exp (o.L + 4*b.margin)
  | .guard _ => exp o.L

lemma rho_pos (i) : 0 < o.rho i := by cases i <;> exact exp_pos _

lemma rho_eq (i : Arm) (η) : o.rho i = exp (o.M * (o.drop - i.bonus (o.tilt η))) := by
  rw [mul_sub, mul_comm o.M o.drop, o.drop_M]
  cases i
  · simp [rho, Arm.bonus]
  · simp [rho, Arm.bonus, tilt, mul_comm o.M o.gift, o.gift_M]

def rocks (l : List Arm) := (l.map o.rho).sum

lemma rocks_all : o.rocks Arm.all = exp (o.L + 4*b.margin) + 5*exp o.L := by
  simp [rocks, rho, Arm.all]; ring

/-- Inlet geometric ratio. -/
def entry := (exp o.L + o.rocks Arm.all) * exp (o.M * (-o.tax - o.drop))

lemma entry_lt : o.entry < 1 := by
  have hw := b.w_pos
  rw [entry, rocks_all, show o.M * (-o.tax - o.drop) =
      -(o.L + 4*b.margin) + -(b.w^2) by
        rw [mul_sub, mul_neg, mul_comm o.M o.tax, o.tax_M,
          mul_comm o.M o.drop, o.drop_M]; ring,
    exp_add (-(o.L + 4*b.margin)), ← mul_assoc, exp_neg (b.w^2), ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  have h : exp (-(4*b.margin)) = (b.w/2)^4 := by
    rw [exp_neg, show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, exp_nat_mul, Blade.margin,
      exp_log (by positivity), ← inv_pow, inv_div]
  rw [add_mul, add_mul, mul_assoc, ← exp_add, ← exp_add, add_neg_cancel, exp_zero,
    show o.L + -(o.L + 4*b.margin) = -(4*b.margin) by ring, h]
  refine lt_of_lt_of_le ?_ (add_one_le_exp _)
  have hw' : b.w^2 ≤ 1 := pow_le_one₀ hw.le (by linarith [b.w_le])
  nlinarith [sq_pos_of_pos hw]

/-- Each buttress tap has this geometric ratio. -/
def side (η : ℝ) := exp (-(o.M*η))

lemma side_lt {η} (hη : 0 < η) : o.side η < 1 :=
  exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos o.pos hη))

def pairOver (η : ℝ) := (1-o.side η)⁻¹ * (1-o.side η)⁻¹

def audit (η : ℝ) (l : List Arm) :=
  (1 - o.entry)⁻¹ * (o.pairOver η) ^ l.length

variable {A : Type} [CommRing A]
variable (g : Aim b) (T : ℝ)
variable {d η : ℝ}

private lemma stamp_inlet (hd : 0 < d) (m : RingSeminorm A) (hm : m 1 ≤ 1)
    (y : A) (hy : m y ≤ exp o.L + o.rocks Arm.all) :
    Stamp (o.M*d) m
      ((Mask.base (g.start T 0)).sheet d y)
      ((Mask.base (g.start T (o.tilt η))).sheet d y)
      ((1 - o.entry)⁻¹) := by
  rw [Mask.sheet, Mask.sheet]
  simp only [Aim.start, Clause.endpoints, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  refine Stamp.tap hm hd (by rfl) _ o.entry_lt ?_
  simp only [Tilt.head, tilt, Tilt.tax_zero, Tilt.drop_zero, sub_zero]
  rw [show g.inlet.fee - o.tax - o.drop - g.inlet.fee = -o.tax - o.drop by ring]
  exact mul_le_mul_of_nonneg_right hy (exp_pos _).le

private def brace (T d : ℝ) (t : Tilt) (i : Arm) : Sheet Space A[X] :=
  ((g.add T t i).more.map fun e => tap d e X).prod

private lemma stamp_brace (hd : 0 < d) (hη : 0 < η) (m : RingSeminorm A) (hm : m 1 ≤ 1)
    (i : Arm) :
    Stamp (o.M*d) (filmNorm m (o.rho_pos i).le)
      (brace g T d 0 i)
      (brace g T d (o.tilt η) i)
      (o.pairOver η) := by
  have h : filmNorm m (o.rho_pos i).le 1 ≤ 1 := by rwa [filmNorm_one]
  have hx :
      filmNorm m (o.rho_pos i).le X *
        exp (o.M * ((o.tilt η).tap (i.bonus (o.tilt η)) g.stone -
          Tilt.tap 0 (i.bonus 0) g.stone)) ≤ o.side η := by
    refine (mul_le_mul_of_nonneg_right (filmNorm_X m (o.rho_pos i).le hm) (exp_pos _).le).trans
      (le_of_eq ?_)
    rw [o.rho_eq i η, ← exp_add, side, Arm.bonus_zero]
    simp only [Tilt.tap, Tilt.root, Tilt.drop_zero, Tilt.wear_zero, tilt]
    congr 1; ring
  simp only [brace, Aim.add, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  apply Stamp.mul
  · exact Stamp.tap h hd (by rfl) _ (o.side_lt hη) (by exact hx)
  · exact Stamp.tap h hd (by rfl) _ (o.side_lt hη) (by exact hx)

lemma stamp_stack (hd : 0 < d) (hη : 0 < η) (m : RingSeminorm A) (hm : m 1 ≤ 1)
    (l : List Arm) (y : A) (hy : m y + o.rocks l ≤ exp o.L + o.rocks Arm.all) :
    Stamp (o.M*d) m
      ((g.stack T 0 l).sheet d y)
      ((g.stack T (o.tilt η) l).sheet d y)
      (o.audit η l * exp (o.M*d *
        (normer d (g.stack T 0 l) - normer d (g.stack T (o.tilt η) l)))) := by
  induction l generalizing A with
  | nil =>
    simp only [rocks, List.map_nil, List.sum_nil, add_zero] at hy
    simpa [audit, Aim.stack, normer] using o.stamp_inlet g T (η := η) hd m hm y hy
  | cons i l ih =>
    have rr := (o.rho_pos i).le
    have hy' : filmNorm m rr (C y + X) + o.rocks l ≤ exp o.L + o.rocks Arm.all := by
      refine le_trans ?_ hy
      rw [rocks, rocks, List.map_cons, List.sum_cons, ← add_assoc]
      refine add_le_add ((map_add_le_add ..).trans ?_) le_rfl
      rw [filmNorm_C]
      exact add_le_add le_rfl (filmNorm_X _ _ hm)
    have hx := (ih (filmNorm m rr) (by rwa [filmNorm_one]) _ hy').mul
      (o.stamp_brace g T hd hη m hm i)
    have he : exp (o.M * ((g.add T 0 i).o.2 - (g.add T (o.tilt η) i).o.2)) =
        o.rho i := by
      rw [o.rho_eq i η]
      simp only [Aim.add, Tilt.root, Tilt.drop_zero, Arm.bonus_zero, tilt]
      congr 1; ring
    have hz := Stamp.extract (e := (g.add T 0 i).o)
      (e' := (g.add T (o.tilt η) i).o) hd rr he rfl hx
    rw [Aim.stack, Aim.stack, Mask.sheet, Mask.sheet]
    refine (hz.shift _ _).trans (le_of_eq ?_)
    rw [mul_right_comm (o.audit η l), mul_assoc (o.audit η l * _), ← exp_add, normer, normer]
    congr 1
    · rw [audit, audit, List.length_cons, pow_succ, mul_assoc]
    · congr 1; ring

lemma stamp_detector (hd : 0 < d) (hη : 0 < η)
    (m : RingSeminorm A) (hm : m 1 ≤ 1) (y : A) (hy : m y ≤ exp o.L) :
    Stamp (o.M*d) m
      ((g.detector T 0).sheet d y)
      ((g.detector T (o.tilt η)).sheet d y)
      (o.audit η Arm.all * exp (o.M*d *
        (normer d (g.detector T 0) - normer d (g.detector T (o.tilt η))))) :=
  o.stamp_stack g T hd hη m hm _ y (add_le_add hy le_rfl)

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Offer

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Filter Real Topology _root_.MeasureTheory

variable {b : Blade}

namespace Offer
variable (o : Offer b)

def offset (T : ℝ) := (o.toll + 2*o.slack) / T

end Offer

namespace Aim
variable (g : Aim b)

/-- Calibration testing a left strength k at sweep u. -/
def Calibration (T d ε u k : ℝ) : Prop :=
  (∫ p, g.gain u k (lens T p) ∂beta d) ≤
    g.anchor T d + k*b.fund + ((u/2 - k)*b.power + ε)/T

/-- Successful detector for a fixed experiment. -/
structure Clear (o : Offer b) (U l ε χ T d : ℝ) (t : Tilt) : Prop where
  span : U+2 ≤ g.m
  far : g.Calibration T d ε 0 l
  near : g.Calibration T d ε U l
  edge : g.Calibration T d ε (U+1) 0
  safe : t.Safe
  drop : 0 ≤ t.drop
  upgrade :
    (∫ p, g.upgrade t (lens T p) ∂beta d) ≤
      g.S * b.fund - (g.anchor T d + o.offset T) + (g.S/2*b.power + b.fee o.L / o.M)/T
  stamp {A : Type} [CommRing A] (m : RingSeminorm A) (hm : m 1 ≤ 1)
    (y : A) (hy : m y ≤ exp o.L) :
    Stamp (o.M*d) m
      (((g.detector T 0).sheet d y).shift (-g.anchor T d))
      (((g.detector T t).sheet d y).shift (-(g.anchor T d + o.offset T))) χ

end Aim

namespace Offer
variable (o : Offer b)
variable [BetaAPI]

private lemma stamp_bound (g : Aim b) {χ T} (ht : 0 < T) (hχ : 0 < χ) :
    ∃ η, 0 < η ∧ η ≤ o.tax ∧
      ∀ᶠ d in atTop,
        o.audit η Arm.all * exp (o.M*d *
          (normer d (g.detector T 0) - normer d (g.detector T (o.tilt η)))) *
          exp (o.M*d * (-(g.anchor T d + o.offset T) - -g.anchor T d)) ≤ χ := by
  obtain ⟨C,hC⟩ := g.normer_le ht
  let η := min o.tax (o.slack / (|C|+1))
  have hp : 0 < η := lt_min o.tax_pos (div_pos o.slack_pos (by positivity))
  have ht' : η ≤ o.tax := min_le_left ..
  have hc : η*C ≤ o.slack :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      hp.le).trans ((le_div_iff₀ (by positivity)).mp (min_le_right ..))
  refine ⟨η,hp,ht', ?_⟩
  have ha : 0 ≤ o.audit η Arm.all := by
    unfold audit pairOver
    have h1 := sub_pos.mpr o.entry_lt
    have h2 := sub_pos.mpr (o.side_lt hp)
    positivity
  let k := o.M*(o.slack/T)
  have hk : 0 < k := mul_pos o.pos (div_pos o.slack_pos ht)
  have hv : Tendsto (fun d => o.audit η Arm.all * exp (-(k*d))) atTop
      (𝓝 (o.audit η Arm.all * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hk)).const_mul _
  rw [mul_zero] at hv
  filter_upwards [eventually_gt_atTop 0, hv.eventually (gt_mem_nhds hχ)] with d hd hv
  rw [mul_assoc, ← exp_add, ← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ha) hv.le
  rw [show -(k*d) = o.M*d * -(o.slack/T) by unfold k; ring]
  apply mul_le_mul_of_nonneg_left _ (mul_pos o.pos hd).le
  have h : normer d (g.detector T 0) - normer d (g.detector T (o.tilt η)) ≤
      (o.toll+o.slack)/T :=
    (le_div_iff₀' ht).mpr ((hC hd (o.safe hp.le ht')).trans (add_le_add le_rfl hc))
  unfold offset
  linear_combination h

private lemma cal (g : Aim b) {u k ε} (hu : u < g.m) (hk : 0 ≤ k) (hk' : k ≤ g.m)
    (h : bill b.power u k g.m < (u/2-k)*b.power + ε) :
    ∀ᶠ T in atTop, ∀ᶠ d in atTop, g.Calibration T d ε u k := by
  filter_upwards [g.calibration hu hk hk' h] with T hT
  filter_upwards [hT] with d hd
  apply (mul_le_mul_iff_right₀ hd.pos).mp
  refine hd.le.trans (le_of_eq ?_)
  rw [mul_add T (_ + _), mul_div_cancel₀ _ hd.pos.ne']

/-- Detector theorem, depth innermost. At each terminal ratio we may choose
an aim, fixed as T (physical scale along connector) and depth grow. -/
theorem detector {U l ε χ} (hl : 0 < l) (hU : l ≤ U) (hε : 0 < ε) (hχ : 0 < χ) :
    ∀ᶠ S in atTop, ∃ g : Aim b, g.S = S ∧
      ∀ᶠ T in atTop, ∀ᶠ d in atTop, ∃ t, g.Clear o U l ε χ T d t := by
  have hR : Tendsto (fun R => R * b.θ) atTop atTop := tendsto_id.atTop_mul_const b.θ_pos
  have hv (u k) : ∀ᶠ R in atTop, bill b.power u k (R*b.θ) < (u/2-k)*b.power + ε :=
    hR.eventually ((tendsto_bill ..).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))
  obtain ⟨R,hp,hm,hf,hn,he⟩ := ((eventually_gt_atTop 0).and
    ((hR.eventually (eventually_ge_atTop (U+2))).and
      ((hv 0 l).and ((hv U l).and (hv (U+1) 0))))).exists
  filter_upwards [eventually_gt_atTop (R * 2), o.eventually_total R] with S hS hc
  let g : Aim b := ⟨R, S, hp, hS⟩
  refine ⟨g, rfl, ?_⟩
  change U+2 ≤ g.m at hm
  have hl' : l ≤ g.m := by linarith
  filter_upwards [eventually_gt_atTop 0, cal g g.m_pos hl.le hl' hf,
    cal g (by linarith) hl.le hl' hn, cal g (by linarith) le_rfl g.m_pos.le he]
    with T ht hf hn he
  obtain ⟨η,hη,ht',ha⟩ := o.stamp_bound g ht hχ
  filter_upwards [eventually_gt_atTop 0, hf, hn, he, ha] with d hd hf hn he ha
  have h := o.safe hη.le ht'
  refine ⟨o.tilt η, hm, hf, hn, he, h, o.drop_pos.le, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ ht).mp
    refine (g.upgrade_deck h o.cliff_pos.le le_rfl ht hd).le.trans ?_
    rw [mul_add T (_ - _), mul_div_cancel₀ _ ht.ne', ← sub_sub, mul_sub T (_ - _),
      offset, mul_div_cancel₀ _ ht.ne']
    linear_combination hc g rfl rfl + o.slack_pos.le
  · intro A _ m hm y hy
    exact ((o.stamp_detector g T hd hη m hm y hy).shift _ _).trans ha

end Offer
end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
