module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Station
import OAI.NumberTheory.Langlands.Profile.Mass

/-! Scalar budget of the initial gap/no-gap split. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory Tiles Angular Analysis.Langlands.Energy Set Real

variable {K : Sky} (r : Ribbon K) (s : Side) {b : Band}

theorem rate_eq (b : Band) :
    rate r s b = b.vol s * r.D.factor ^ 2 * b.w⁻¹ ^ 2 := by
  rw [rate, amp, b.vol_eq]
  ring

theorem vol_le_rate (hb : b.Good) : b.vol s ≤ rate r s b := by
  rw [rate_eq, mul_assoc]
  exact le_mul_of_one_le_right (hb.vol_pos s).le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ r.D.ge)
      (one_le_pow₀ ((one_le_inv₀ hb.wp).mpr (hb.ws.trans (by norm_num)))))

theorem spread_le (hb : b.Good) (p : Shutter K) :
    (r.slot s b).spread (p.shape (r.slot s b)) ≤ 2 * rate r s b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (vol_le_rate _ _ hb) (by norm_num))
  rw [Shape.spread, Band.vol, mul_left_comm, mul_comm b.m]
  refine mul_le_mul ((sub_le_self _ (Shape.otherMass_nonneg _)).trans (r.slot_other_le hb s))
    ?_ (Shape.mass_nonneg _) (mul_nonneg (by norm_num) (hb.other_pos s).le)
  rw [← r.slot_mass_eq hb s]
  exact (p.mask _).starts.mass rfl

/-! ### Resolution for P -/

def gran (b : Band) (P : ℝ) : ℝ := 8 * P / b.w

theorem gran_big {P : ℝ} (hb : b.Good) (hP : 1 ≤ P) : 4*P ≤ gran b P :=
  (le_div_iff₀ hb.wp).mpr (by nlinarith [hb.ws])

theorem gran_err {P : ℝ} (hb : b.Good) (hP : 1 ≤ P) :
    exp (-2 * gran b P) ≤ b.w/16 * exp (-P) := by
  have h : 16 / b.w ≤ 2 * gran b P - P + 1 := by
    rw [gran, ← mul_div_assoc, sub_add, le_sub_iff_add_le]
    rw [div_add' _ _ _ hb.wp.ne']
    apply div_le_div_of_nonneg_right _ hb.wp.le
    nlinarith [hb.ws]
  rw [← div_le_iff₀ (exp_pos _), ← exp_sub, show -2 * gran b P - -P = -(2 * gran b P - P) by ring,
    exp_neg]
  exact (inv_le_inv₀ (exp_pos _) (div_pos (by norm_num) hb.wp) |>.mpr
    (h.trans (add_one_le_exp _))).trans (by rw [inv_div])

/-! ### Gap mask -/

variable {α : Type*} {label : K.Z → α} {p q : Shutter K} {P H D C : ℝ}

/-- Small area in the unit band. -/
def Sparse (p : Shutter K) (t H : ℝ) : Prop :=
  K.κ.real (p.set ∩ band t 1) ≤ exp (-2*H)

theorem Sparse.low_mass (h : Sparse p b.t H) (hb : b.Good) :
    (p.shape (r.slot s b)).thick.mass ≤ amp r s b * exp (-2*H) := by
  let I := p.set ∩ band b.t 1
  have mi : MeasurableSet I := p.meas.inter (measurableSet_band ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (amp_pos _ _ hb).le)
  rw [mul_comm]
  change _ ≤ K.κ.real I • amp r s b
  rw [← setIntegral_const, ← integral_indicator mi]
  apply integral_mono (Profile.integrable _)
  · refine (integrable_indicator_iff mi).mpr (integrableOn_const ?_)
    exact ((measure_mono inter_subset_right).trans_lt (compact_band _ _).measure_lt_top).ne
  intro z
  simp only [Shutter.thick]
  by_cases hp : z ∈ p.set
  · rw [indicator_of_mem hp]
    by_cases hz : (r.slot s b).thick z = 0
    · rw [hz]; exact indicator_nonneg (fun _ _ => (amp_pos _ _ hb).le) _
    have hiz : z ∈ I := by
      obtain ⟨hl,hu⟩ := (slot_in r s hb).2 z hz
      exact ⟨hp,hl,hu.trans (add_le_add le_rfl (hb.ws.trans (by norm_num)))⟩
    rw [indicator_of_mem hiz]
    exact (slot_in r s hb).1 z
  · rw [indicator_of_notMem hp]
    exact indicator_nonneg (fun _ _ => (amp_pos _ _ hb).le) _

private theorem mass_both (hb : b.Good) (p : Shutter K) :
    b.basis s * (p.shape (r.slot s b)).mass ≤ 2 * (p.shape (r.slot s b)).thick.mass := by
  cases s with
  | low =>
    simp only [Band.basis, Band.coeff, zero_mul, exp_zero, one_mul]
    exact le_mul_of_one_le_left (Profile.mass_nonneg _) (by norm_num)
  | high =>
    have hs := (r.inBand .high b).mask (p.mask _)
    have hu := hb.high_le ((hs).mono fun _ h hz => (h hz).2)
    simp only [Band.basis, Band.coeff, neg_one_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact hu.trans (le_of_eq (by ring))

theorem Sparse.small (h : Sparse p b.t (gran b P)) (hb : b.Good) (hP : 1 ≤ P) :
    (p.shape (r.slot s b)).mass / (r.slot s b).mass ≤ exp (-P) / 4 := by
  rw [r.slot_mass_eq hb s, div_le_iff₀ hb.mp, ← mul_le_mul_iff_right₀ (b.basis_pos s)]
  refine (mass_both r s hb p).trans ?_
  refine (mul_le_mul_of_nonneg_left ((h.low_mass r s hb).trans (mul_le_mul_of_nonneg_left
    (gran_err hb hP) (amp_pos r s hb).le)) (by norm_num)).trans ?_
  have hb₁ := hb.wp
  have hb₂ := hb.mp
  have hb₃ := b.basis_pos s
  rw [amp]
  field_simp
  linarith only [r.D.le]

private theorem dist_out (hc : q.set = p.setᶜ) (X : Shape K) :
    dist (q.shape X).thick X.thick = (p.shape X).thick.mass := by
  rw [Profile.dist_eq]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change ‖(q.shape X).thick z - X.thick z‖ = (p.shape X).thick z
  by_cases h : z ∈ p.set <;> simp [hc,h,abs_of_nonneg (X.thick.nonneg z)]

def overhead (p q : Shutter K) (X : Shape K) :=
  (p.shape X).energy + (q.shape X).energy + X.spread (p.shape X) + X.spread (q.shape X) -
    X.energy

def first (D C : ℝ) := 2*C*(D+2) + 4

/-- Even though the overall energy of all pieces can grow with resolution,
splitting off just the gap has modest overhead. -/
theorem Sparse.overhead_le (h : Sparse p b.t H) (hc : q.set = p.setᶜ) (hb : b.Good)
    (hD : 1 ≤ D) (hH : 1 ≤ H)
    (hm : MeshBudget K.energy label (D*H+1) C)
    (hl : Reads label r)
    (hp : ∀ z w, label z = label w → (z ∈ p.set ↔ w ∈ p.set)) :
    overhead p q (r.slot s b) ≤ first D C * rate r s b := by
  have hw : b.w ≤ 1 := hb.ws.trans (by norm_num)
  have hx := slot_piece r s hb hl
  have h₁ : Piece label ∅ b.t b.w (amp r s b) (p.shape (r.slot s b)).thick :=
    veil_piece hx p.meas hp
  have h₂ : Piece label ∅ b.t b.w (amp r s b) (q.shape (r.slot s b)).thick :=
    veil_piece hx q.meas fun z w e => by simp [hc,hp z w e]
  have ha := (amp_pos r s hb).le
  have he := (h.low_mass r s hb).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -2 * H ≤ -H by linarith only [hH])) ha)
  have hh : C * (D*H+1+H) * exp b.t * amp r s b ^ 2 * exp (-H) ≤ C*(D+2)*rate r s b := by
    have hc := hm.C_nonneg
    rw [show _ * exp (-H) = C * ((D*H+1+H) * exp (-H)) * rate r s b by unfold rate; ring]
    have hr := rate_nonneg r s b
    gcongr
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp H) (show 0 ≤ D+2 by linarith), hH, hD]
  have ha₁ : (p.shape (r.slot s b)).energy ≤ C*(D+2)*rate r s b := by
    have H := hm.payVol (ι := Unit) ha (fun _ => h₁) (fun i j hn => (hn (by cases i; cases j; rfl)).elim)
      hw hH (by simpa using (exp_pos _).le) le_rfl (by simpa using he)
    exact le_trans (by simpa [Shape.energy] using H) hh
  have ha₂ : (q.shape (r.slot s b)).energy ≤ (r.slot s b).energy + C*(D+2)*rate r s b :=
    (hm.decrease ha h₂ hx.band (hm.finite hx hw) hw hH (by simpa using (exp_pos _).le) le_rfl
      ((dist_out hc _).trans_le he)).trans (add_le_add le_rfl hh)
  unfold overhead first
  linarith only [ha₁, ha₂, spread_le r s hb p, spread_le r s hb q]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
