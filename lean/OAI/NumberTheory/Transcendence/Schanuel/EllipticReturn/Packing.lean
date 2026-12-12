module

public import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.EntropyBounds
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Comparison
public import OAI.NumberTheory.Transcendence.Schanuel.PhaseTest.LatticeCode

/-!
# Packing in a modular chart

Low digits determine the elliptic coordinate at the selected scale.
The packing index records the exit displacement used to estimate the
phase and the step after the deck action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.Seed.ThetaScale

open Circuit EllipticTwist DiskExit PhaseTest
open scoped MatrixGroups UpperHalfPlane

/-! ### Splitting the label at the focus -/

variable {C₀ : ℝ} (F : ThetaScale C₀)

theorem focus_exists :
    ∃ p : ℕ, ((2:ℝ)^p)^2 ≤ F.k ∧ F.k ≤ 4 * ((2:ℝ)^p)^2 := by
  obtain ⟨p,x,y⟩ := exists_nat_pow_near F.k₁ (show (1:ℝ) < 2^2 by norm_num)
  rw [pow_succ, mul_comm, pow_right_comm] at y
  rw [pow_right_comm] at x
  exact ⟨p,x, by linarith⟩

def zoom : ℕ := F.focus_exists.choose
def alpha : ℂ := (2^F.zoom)⁻¹

theorem zoom_sq : ((2:ℝ)^F.zoom)^2 ≤ F.k ∧ F.k ≤ 4 * ((2:ℝ)^F.zoom)^2 :=
  F.focus_exists.choose_spec

lemma alpha_one : ‖F.alpha‖ ≤ 1 := by
  simp [alpha]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma alpha_sq : ‖F.alpha‖^2 * F.k ≤ 4 := by
  simp [alpha]
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).mpr F.zoom_sq.2

lemma zoom_lo : F.zoom ≤ F.lo :=
  (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    ((le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 2 ≠ 0)).trans
      (F.zoom_sq.1.trans F.lk))

lemma zoom_cost : 2 * F.zoom * Real.log 2 ≤ Real.log F.k := by
  simpa [Real.log_pow, mul_assoc] using Real.log_le_log (by positivity) F.zoom_sq.1

def focus := F.lo - F.zoom
def coarse := F.zoom + F.hi

lemma focus_add : F.focus + F.zoom = F.lo :=
  Nat.sub_add_cancel F.zoom_lo

lemma split_focus : F.n = F.focus + F.coarse := by
  rw [coarse, ← add_assoc, F.focus_add]; exact F.split

abbrev PackingIndex := Screen F.focus
abbrev Book := F.PackingIndex × Screen F.coarse

def bind : Line F.n ≃ F.Book :=
  (axis F.n).toEquiv.trans (Chip.chart _ _ F.split_focus _)

def view (γ : SL(2, ℤ)) : F.Book ≃ Line F.n :=
  F.bind.symm.trans (motion F.n γ)

/-! ### The midpoint offset
For the low glyph use physical coordinate in half-shifted units
to ensure off lattice. -/

def level := 2^(F.focus+1)

def spot (g : F.PackingIndex) : Row := fun i => ((g i).val + 1/2) / 2^F.focus

lemma level_pos : 0 < F.level := pow_pos (by decide) _

lemma spot_level (g) : Level F.level (F.spot g) := by
  refine ⟨fun i => 2 * ((g i).val : ℤ) + 1, ?_⟩
  ext i
  simp [inc, spot, level, pow_succ]
  field_simp

lemma spot_off (g) : Off (F.spot g) := by
  intro n h
  have h0 := congrFun h 0
  simp only [spot, inc] at h0
  have b : 2 * ((g 0).val : ℝ) + 1 = 2 * ((n 0 : ℝ) * 2^F.focus) := by
    field_simp at h0
    linarith
  have z : 2 * ((g 0).val : ℤ) + 1 = 2 * (n 0 * 2^F.focus) := by exact_mod_cast b
  omega

def location (γ : SL(2, ℤ)) (v : ℍ) (g : F.PackingIndex) : ℂ :=
  arg v (move γ (F.spot g))

def inspect (γ : SL(2, ℤ)) (v : ℂ) : F.Book → ℂ :=
  F.ask v ∘ F.view γ

def index (γ : SL(2, ℤ)) : F.Book → Line F.hi :=
  F.score ∘ F.view γ

/-! ### Lift calculus -/

private def reprInt {n} (x : Screen n) : IntRow := fun i => (x i).val

private lemma digit_repr {n} (x : Screen n) : digit n (reprInt x) = x := by
  ext; simp [digit, reprInt]

private lemma digit_sub (n) (x y : IntRow) :
    digit n (x - y) = digit n x - digit n y := by
  ext; simp [digit]

private lemma digit_zero_iff (n) (x : IntRow) :
    digit n x = 0 ↔ ∃ z, x = (2^n : ℕ) • z := by
  constructor
  · intro h
    have d (i) : ∃ z : ℤ, x i = ((2^n : ℕ) : ℤ) * z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h i)
    choose z hz using d
    exact ⟨z, by ext; rw [hz, Pi.smul_apply, nsmul_eq_mul]⟩
  · rintro ⟨z,rfl⟩
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ⟨z i, by rw [Pi.smul_apply, nsmul_eq_mul]⟩

private lemma digit_iff {n} (x : IntRow) (y : Screen n) :
    digit n x = y ↔ ∃ z, x = (2^n : ℕ) • z + reprInt y := by
  simp_rw [← sub_eq_iff_eq_add, ← digit_zero_iff, digit_sub, digit_repr, sub_eq_zero]

private lemma digit_joint {a b n} (h : n = a + b) (y : Screen a × Screen b)
    (w : IntRow) :
    digit n w = (Chip.chart _ _ h _).symm y ↔
      ∃ H, digit b H = y.2 ∧ w = reprInt y.1 + (2^a : ℕ) • H := by
  have s : reprInt ((Chip.chart _ _ h _).symm y) =
      reprInt y.1 + (2^a : ℕ) • reprInt y.2 := by
    ext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    simp only [reprInt]
    exact_mod_cast Bits.chart_symm_val _ _ h (y.1 i, y.2 i)
  rw [digit_iff, s]
  simp_rw [digit_iff]
  rw [h, pow_add]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨_, ⟨z,rfl⟩, ?_⟩
    rw [mul_smul, smul_add]; abel
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨z,?_⟩
    rw [mul_smul, smul_add]; abel

/-- Express query on a line in an arbitrary lift; the discarded part
is itself a lift of the high score. -/
private lemma lift_score (v : ℍ) (x : Line F.n)
    (w : IntRow) (hw : digit F.n w = axis F.n x) :
    ∃ H, digit F.hi H = axis F.hi (F.score x) ∧
      lat v w = 2^F.lo * (F.ask v x + lat v H) := by
  let s := Chip.chart _ _ F.split (Fin 2)
  let y := s (axis F.n x)
  obtain ⟨H, h, m⟩ := (digit_joint F.split y w).mp
    (hw.trans (s.symm_apply_apply _).symm)
  have hs : y.2 = axis F.hi (F.score x) := by
    ext i; fin_cases i <;> rfl
  refine ⟨H, h.trans hs, ?_⟩
  have a : F.ask v x = (y.1 1).frac + v * (y.1 0).frac := by
    rw [ask_eq, fractional, fractional,
      Bits.cut_zero_eq_low F.lo_le, Bits.cut_zero_eq_low F.lo_le]
    rfl
  have l : lat v (reprInt y.1) = 2^F.lo * F.ask v x := by
    simp [lat, arg, inc, reprInt, a, Bits.frac]
    field_simp; ring
  rw [m, lat_add, lat_nsmul, l]
  push_cast
  rw [mul_add]

private lemma lift_motion {n} (γ : SL(2, ℤ)) (x : Line n)
    (w : IntRow) (hw : digit n w = axis n x) :
    digit n (shift γ w) = axis n (motion n γ x) := by
  rw [axis_motion, ← hw]
  ext
  simp [shift, digit, Matrix.mulVec, dotProduct]

private lemma move_nsmul (γ : SL(2, ℤ)) (p : Row) (n : ℕ) :
    move γ (n • p) = n • move γ p := by
  simp only [move, Matrix.mulVec_smul]

private def half : Row := fun _ => 1/2

private lemma repr_lat (γ : SL(2, ℤ)) (v : ℍ) (g : F.PackingIndex) :
    arg v (move γ (inc (reprInt g))) =
      2^F.focus * F.location γ v g - arg v (move γ half) := by
  have e : inc (reprInt g) + half = (2^F.focus : ℕ) • F.spot g := by
    ext
    rw [Pi.add_apply, Pi.smul_apply]
    simp [inc, reprInt, half, spot]
    field_simp
  rw [eq_sub_iff_add_eq, ← arg_add, ← move_add, e, move_nsmul, arg_nsmul]
  push_cast
  rfl

private lemma lift_from_reticle (γ : SL(2, ℤ)) (v : ℍ) (y : F.Book)
    (j : F.PackingIndex → IntRow) (r : IntRow)
    (hr : digit F.coarse r = reticle F.coarse γ j y) :
    ∃ w, digit F.n w = axis F.n (F.view γ y) ∧
      lat v w =
        2^F.focus * (F.location γ v y.1 + lat v (shift γ r) - lat v (j y.1)) -
          arg v (move γ half) := by
  let b := r - shift γ⁻¹ (j y.1)
  have hb : digit F.coarse b = y.2 := by
    unfold b
    rw [digit_sub, hr, reticle, add_sub_cancel_right]
  let m := reprInt y.1 + (2^F.focus : ℕ) • b
  have hm : digit F.n m = axis F.n (F.bind.symm y) := by
    exact ((digit_joint F.split_focus y m).mpr ⟨b,hb,rfl⟩).trans
      ((axis F.n).apply_symm_apply _).symm
  refine ⟨shift γ m, lift_motion γ _ m hm, ?_⟩
  rw [lat, ← move_inc]
  unfold m b
  rw [inc_add, inc_nsmul, move_add, move_nsmul, arg_add, arg_nsmul, repr_lat,
    sub_eq_add_neg r, inc_add, inc_neg, move_add, move_neg, move_inc _ r, arg_add,
    arg_neg, ← move_inc γ⁻¹, ← move_mul, mul_inv_cancel, move_one]
  unfold lat
  push_cast
  ring

/-! ### DiskExit coding -/

private def landing (γ : SL(2, ℤ)) (v : ℍ) :=
  latticeCorrection v (F.location γ v) F.alpha Prod.fst (F.inspect γ v)

private def centered (γ : SL(2, ℤ)) (v : ℍ) (s : Screen F.coarse) : ℂ :=
  (2^F.focus * lat v (shift γ (reprInt s)) - arg v (move γ half)) / 2^F.lo

/-- A knot statistic determines the continued query up to lattice; the
lattice ambiguity, in turn, gives the step reading after moving the label.
No smallness of the actual moved coordinates is required. -/
private lemma landing_class (γ : SL(2, ℤ)) (v : ℍ)
    (j : F.PackingIndex → IntRow) (y : F.Book) :
    ∃ H, digit F.hi H = axis F.hi (F.index γ y) ∧
      F.landing γ v j y = F.centered γ v (reticle F.coarse γ j y) - lat v H := by
  obtain ⟨w, hw, a⟩ := F.lift_from_reticle γ v y j _ (digit_repr _)
  obtain ⟨H,h,b⟩ := F.lift_score v _ w hw
  refine ⟨H,h,?_⟩
  have e : 2^F.lo * F.alpha = (2:ℂ)^F.focus := by
    rw [alpha, ← F.focus_add, pow_add]
    field_simp
  simp only [landing, latticeCorrection, inspect, Function.comp_apply, centered]
  rw [eq_sub_iff_add_eq, eq_div_iff (pow_ne_zero F.lo (by norm_num : (2:ℂ) ≠ 0))]
  linear_combination a - b + (lat v (j y.1) - F.location γ v y.1) * e

lemma index_entropy (γ : SL(2, ℤ)) :
    shannon (F.index γ) = width (Line F.hi) :=
  (shannon_equiv (F.view γ) F.score).trans F.score_entropy

theorem code (γ : SL(2, ℤ)) {v : ℍ} (hv : 1/2 ≤ v.im) :
    LatticeCode v (F.location γ v) F.alpha Prod.fst
      (reticle F.coarse γ) (F.index γ) (F.inspect γ v) (Real.log F.k) where
  packed j := by
    change FiberSeparated _ (F.landing γ v j) _
    intro x y h
    obtain ⟨H,-,a⟩ := F.landing_class γ v j x
    obtain ⟨K,-,b⟩ := F.landing_class γ v j y
    rw [a,b,h,dist_sub_left]
    exact fun hn => lat_sep hv (by rintro rfl; exact hn rfl)
  refines j := by
    intro x y h
    obtain ⟨H,m,a⟩ := F.landing_class γ v j x
    obtain ⟨K,n,b⟩ := F.landing_class γ v j y
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply (axis F.hi).injective
    rw [← m, ← n]
    by_cases e : H = K
    · rw [e]
    · change F.landing γ v j x = F.landing γ v j y at h₂
      rw [a,b,h₁,sub_right_inj] at h₂
      have s := lat_sep hv e
      rw [h₂, dist_self] at s
      norm_num at s
  entropy j := by
    rw [F.index_entropy, Line.width_eq]
    refine (shannon_le_target _).trans ?_
    rw [Chip.width_eq, Nat.card_fin, coarse]
    push_cast
    linarith [F.zoom_cost]
