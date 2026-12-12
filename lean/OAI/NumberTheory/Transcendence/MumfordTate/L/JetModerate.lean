module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Stage
public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.Curves.Localization.ModerateSpec
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Dominance
public import OAI.NumberTheory.Transcendence.Curves.Localization.Poly

/-!
# Estimates in varying coordinates

Matrix norms may vary, defined by physical meters. Moderateness of
the meters lets us extend any value by a polynomial with controlled
cost in these norms. We use `Kernel.ModerateClaim`.

The main construction here (`License.obtain_match`) takes a matrix from
a stage to another, carries it around with the kernel, and gives a
polynomial in raw coordinates matched in flat coordinates to the resulting
path combination. Either stage may of course be trivial.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Jet

open Curves Curves.Kernel Metric
open Real (exp)

open Matrix
open scoped Matrix.Norms.Operator Kronecker
open Path.Homotopic.Quotient


variable {B : Base} {I : Type} [Fintype I] [DecidableEq I]

/-- Act by change of coordinates. -/
def twist (v u : GL I ℂ) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun A := v.val * A * u⁻¹.val
  map_add' A C := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem twist_apply (v u : GL I ℂ) (A) : twist v u A = v.val * A * u⁻¹.val := rfl

theorem twist_twist (v u w t : GL I ℂ) (A) :
    twist v u (twist w t A) = twist (v*w) (u*t) A := by
  rw [twist_apply, twist_apply, twist_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

theorem twist_one (A : Matrix I I ℂ) : twist 1 1 A = A := by
  rw [twist_apply, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

theorem twist_inv (v u : GL I ℂ) (A) :
    twist v⁻¹ u⁻¹ (twist v u A) = A := by rw [twist_twist, inv_mul_cancel, inv_mul_cancel, twist_one]

def scale (v u : GL I ℂ) : Seminorm ℂ (Matrix I I ℂ) :=
  (normSeminorm ℂ _).comp (twist v u)

theorem scale_apply (v u : GL I ℂ) (A) : scale v u A = ‖twist v u A‖ := rfl

theorem scale_sep {v u : GL I ℂ} {A} (h : scale v u A = 0) : A = 0 := by
  rw [scale_apply, norm_eq_zero] at h
  rw [← twist_inv v u A, h, map_zero]

theorem twist_norm {v u : GL I ℂ} {a b : ℝ} (hv : BothLE a v) (hu : BothLE b u) (A) :
    ‖twist v u A‖ ≤ a*b * ‖A‖ := by
  rw [twist_apply, mul_right_comm]
  exact (norm_mul_le ..).trans (mul_le_mul
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hv.1 (norm_nonneg _))) hu.2
    (norm_nonneg _) (mul_nonneg hv.nonneg (norm_nonneg _)))

theorem scale_reframe {v u v' u' : GL I ℂ}
    (hv : BothLE 1 (v' * v⁻¹)) (hu : BothLE 1 (u' * u⁻¹)) (A) :
    ‖twist v' u' A‖ ≤ scale v u A := by
  have h := twist_norm hv hu (twist v u A)
  rw [twist_twist, inv_mul_cancel_right, inv_mul_cancel_right, one_mul, one_mul] at h
  exact h

theorem twist_analytic {v u : ℂ → GL I ℂ} {f : ℂ → Matrix I I ℂ} {z}
    (hv : AnalyticAt ℂ (fun w => (v w).val) z)
    (hu : AnalyticAt ℂ (fun w => (u w).val) z)
    (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => twist (v w) (u w) (f w)) z :=
  (hv.op_mul hf).op_mul hu.op_unit_inv


private def den (B : Base) (z : ℂ) := B.line.d.eval₂ (algebraMap ℚ ℂ) z

private theorem den_ne (x : B.plane) : den B x ≠ 0 :=
  fun e => x.prop ((B.line.mem_poles _ _).mpr e)

private theorem den_pos (x : B.plane) : 0 < ‖den B x‖ := norm_pos_iff.mpr (den_ne _)

private abbrev boost (B : Base) (d : ℕ) : ℕ := max d B.line.d.natDegree

private theorem den_poly (B : Base) (d : ℕ) : Poly (boost B d) (den B) :=
  (Poly.eval (B.line.d.map (algebraMap ℚ ℂ)) (Polynomial.natDegree_map_le.trans
    (le_max_right d _))).congr (fun _ => Polynomial.eval_map ..)

/-- Admissible moderateness condition (always allow trivial gauges). -/
def Admissible (g : B.plane → GL I ℂ) (d : ℕ) : Prop :=
  g = 1 ∨ Moderate g d

namespace Admissible

variable {d : ℕ} {g : B.plane → GL I ℂ}

private theorem growth (h : Admissible g d) :
    ∃ C : ℝ, ∀ x : B.plane,
      BothLE (C * (1 + ‖(x:ℂ)‖) ^ boost B d / ‖den B x‖) (g x) := by
  rcases h with e|⟨⟨C,hC⟩,-⟩
  · obtain ⟨C,hC⟩ := (den_poly B d).growth
    exact ⟨C, fun x => by rw [e]; exact BothLE.one.mono ((one_le_div (den_pos x)).mpr (hC x))⟩
  · refine ⟨|C|, fun x => (hC x).mono <| div_le_div_of_nonneg_right
      (mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)) (norm_nonneg _)⟩
    have hlo : 1 ≤ 1 + ‖(x:ℂ)‖ := by simp
    exact (pow_le_pow_left₀ (by positivity) (max_le hlo (by simp)) d).trans
      (pow_le_pow_right₀ hlo (le_max_left ..))

/-- The calibration can be continued isometrically along paths. -/
private theorem continue_meter (h : Admissible g d) (x : B.plane) :
    ∃ v : ∀ y, πpath x y → GL I ℂ,
      (∀ y p, BothLE 1 (v y p * (g y)⁻¹)) ∧ Hol (fun y p => (v y p).val) := by
  rcases h with rfl|⟨-,v,hi,ha⟩
  · exact ⟨fun _ _ => 1, fun y _ => by rw [one_mul]; exact BothLE.one.inv,
      fun _ => analyticAt_const⟩
  let p := direct B.anchor x
  refine ⟨fun y q => v y (p.trans q), fun _ _ => hi .., ?_⟩
  intro y q
  simp only [← trans_assoc]
  exact analyticAt_op_iff.mpr (ha y (p.trans q))

end Admissible


variable {g k : B.plane → GL I ℂ} {d : ℕ}

private theorem carry (hg : Admissible g d) (hk : Admissible k d)
    (x : B.plane) (A : Matrix I I ℂ) :
    ∃ f : ∀ y, πpath x y → Matrix I I ℂ, Hol f ∧ f x (.refl x) = A ∧
      ∀ y p, scale (g y) (k y) (f y p) ≤ scale (g x) (k x) A := by
  obtain ⟨v,hv,av⟩ := hg.continue_meter x
  obtain ⟨u,hu,au⟩ := hk.continue_meter x
  let c := twist (v x (.refl x)) (u x (.refl x)) A
  have hc : ‖c‖ ≤ scale (g x) (k x) A := scale_reframe (hv ..) (hu ..) A
  refine ⟨fun y p => twist (v y p)⁻¹ (u y p)⁻¹ c, ?_, twist_inv .., fun y p => ?_⟩
  · intro y p
    exact twist_analytic (v := fun z => (v _ (p.trans (direct y (toU _ z))))⁻¹)
      (u := fun z => (u _ (p.trans (direct y (toU _ z))))⁻¹)
      (av p).op_unit_inv (au p).op_unit_inv analyticAt_const
  rw [scale_apply, twist_twist]
  have hl := twist_norm (hv y p).inv (hu y p).inv c
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv, one_mul, one_mul] at hl
  exact hl.trans hc


private theorem grow {x : B.plane} (hg : Admissible g d) (hk : Admissible k d)
    {f : ∀ y, πpath x y → Matrix I I ℂ} {a : ℝ}
    (hb : ∀ y p, scale (g y) (k y) (f y p) ≤ a) :
    ∃ C : ℝ, ∀ (y : B.plane) p,
      ‖den B y ^ 2‖ * ‖f y p‖ ≤ C * (1 + ‖(y:ℂ)‖) ^ (boost B d + boost B d) := by
  obtain ⟨u,hu⟩ := hg.growth
  obtain ⟨v,hv⟩ := hk.growth
  refine ⟨u*v*a, fun y p => ?_⟩
  rw [norm_pow, pow_add, ← twist_inv (g y) (k y) (f y p)]
  have hi := (twist_norm (hu y).inv (hv y).inv (twist (g y) (k y) (f y p))).trans
    (mul_le_mul_of_nonneg_left (hb y p) (mul_nonneg (hu y).nonneg (hv y).nonneg))
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans (le_of_eq ?_)
  have := den_pos y
  field_simp


/-- Availability of the kernel extension test, uniformly. -/
def CanExtend (B : Base) (d : ℕ) (r : ℝ) (h : ℕ) (cost : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    {g k : B.plane → GL I ℂ}, Admissible g d → Admissible k d →
    Extends (core B.poles r) (fun y => scale (g y) (k y)) h cost

theorem extension_threshold [ModerateClaim] {R : ℝ}
    (geom : Geometry B.poles R) (d : ℕ) :
    ∃ T : ℝ, ∀ {r : ℝ}, 0 < r → r ≤ R →
      ∀ {h : ℕ} {cost : ℝ}, T ≤ h → T ≤ cost →
      CanExtend B d r h cost := by
  let D := fun z => den B z ^ 2
  have ha (x : B.plane) : AnalyticAt ℂ D (x:ℂ) := ((den_poly B d).analyticAt _).pow _
  have hn (x : B.plane) : D x ≠ 0 := pow_ne_zero _ (den_ne _)
  obtain ⟨L,-,hL⟩ := exists_bound_moderate_multiplier (fun x => (ha x).continuousAt) hn geom.pos
  let n := boost B d + boost B d + extra B.poles
  refine ⟨max L n, ?_⟩
  intro r rp le h cost dh dc I _ _ g k hg hk
  refine ⟨fun _ _ => scale_sep, ?_⟩
  intro x hx A
  obtain ⟨f,hf,he,hb⟩ := carry hg hk x A
  have hx' := InCore.mono hx rp le
  obtain ⟨P,hP,e,hbound⟩ := ModerateClaim.with_multiplier ha (hn x) geom hx' hf (grow hg hk hb)

  refine ⟨_, hP.mono (Nat.cast_le.mp (max_le_iff.mp dh).2), e.trans he, fun y hy => ?_⟩
  have hy' := InCore.mono hy rp le
  exact (hbound y hy' _ _ (hb y)).trans (mul_le_mul_of_nonneg_right
    ((hL _ _ hx' hy').trans (max_le_iff.mp dc).1) (apply_nonneg ..))

/-! ## Bounds at one stage -/

/-- Short path test, and calibration, at one stage. -/
structure Tame (s : Stage B I) (g : B.plane → GL I ℂ) (d : ℕ) (L a : ℝ) : Prop
    extends s.Valid where
  adm : Admissible g d
  paid {x} {p : πpath B.anchor x} :
    Short L ⌈L⌉₊ p → BothLE (exp a) (g x * s.chart p)

variable {s s' : Stage B I} {L a : ℝ} {x : B.plane} {p : πpath B.anchor x}

private theorem cancel {G : Type*} [Group G] (x y z : G) :
    (x*y)⁻¹ * (x*z) = y⁻¹ * z := by rw [_root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel_left]

theorem Tame.loop (hs : Tame s g d L a) {p : B.Loop} (hp : Quick L p) :
    BothLE (exp (2*a)) (s.mon p) := by
  have he : Short L ⌈L⌉₊ (.refl B.anchor) :=
    (Short.refl (Short.source hp)).mono_length (Nat.zero_le _)
  have h := (hs.paid he).inv.mul (hs.paid hp)
  rw [cancel, hs.toValid.chart_ratio, ← Real.exp_add, ← two_mul] at h
  simpa using h

theorem Tame.long [CarrierClaim] {R : ℝ} (hs : Tame s g d L a)
    (geo : Geometry B.poles R) (le : R^30 + 2 ≤ L)
    {n} (hp : Short R n p) :
    BothLE (exp (a + n * (a+a))) (g x * s.chart p) := by
  have rL : R ≤ L := (le_self_pow₀ geo.one_le (by decide)).trans
    ((le_add_of_nonneg_right (by norm_num)).trans le)
  have nL : ⌈R^30⌉₊ + 1 ≤ ⌈L⌉₊ := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (pow_nonneg geo.pos.le 30), le, Nat.le_ceil L]
  induction hp with
  | refl hx =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact hs.paid ((Short.refl hx).mono geo.pos rL (Nat.zero_le _))
  | @step n y z p hp e ih =>
    obtain ⟨q,hq⟩ := exists_path_short geo hp.source hp.target
    have hl := (hs.paid ((hq.step e).mono geo.pos rL nL)).mul
      ((hs.paid (hq.mono geo.pos rL (by omega))).inv.mul ih)
    rw [cancel, hs.toValid.chart_ratio, _root_.mul_assoc,
      ← hs.trans, trans_assoc, πpath.symm_trans_trans, ← Real.exp_add, ← Real.exp_add] at hl
    rw [Nat.cast_add, Nat.cast_one,
      show a + (n + 1) * (a + a) = a + (a + (a + n * (a + a))) by ring]
    exact hl


variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {P : Payload B S M} {G : Meters B S} {q m : ℕ} {R : ℝ}

lemma tame (hp : P.Mild q m d R L G) {i} (hi : i ≤ q) :
    Tame (P.stage i) (G i) d L (m/L) :=
  ⟨hp.stage i hi, hp.regular.imp (fun e => by rw [e]; rfl) (fun h => (h i hi).1),
    fun h => hp.growth i hi _ _ h⟩

/-- The trivial stage. -/
def trivialStage (B : Base) (I : Type) [Fintype I] [DecidableEq I] : Stage B I :=
  ⟨fun _ => 1, fun _ => 1⟩

lemma tame_trivial (ha : 0 ≤ a) :
    Tame (trivialStage B I) 1 d L a := by
  refine ⟨⟨fun _ _ _ => (_root_.mul_one _).symm, fun _ _ _ => analyticAt_const⟩, Or.inl rfl, fun _ => ?_⟩
  rw [Pi.one_apply, one_mul]
  exact BothLE.one.mono (Real.one_le_exp ha)

/-! ## Packet mechanism -/

variable {r Y : ℝ} {h : ℕ} {W : GL I ℂ}

/-- Carry a matrix along a path. -/
private abbrev carryMat (s s' : Stage B I) (W : GL I ℂ) (x) (p : πpath B.anchor x) :=
  twist (s'.chart p) (s.chart p) W.val


structure License (B : Base) (d : ℕ) (L a r Y : ℝ) (h n : ℕ) : Prop where
  geom : JetGeometry B r
  oneY : 1 ≤ Y
  rle : r ≤ L
  nle : n + ⌈overhead r * Y^2⌉₊ ≤ ⌈L⌉₊
  small : a ≤ h / 1000
  rate : 4*a ≤ h / (overhead r * Y)
  test : (testRadius r Y)^30 + 2 ≤ L
  extend : CanExtend B d (testRadius r Y) h (exp (Y*h))

variable {n : ℕ}

private theorem test_carry [CarrierClaim] (l : License B d L a r Y h n)
    (hs : Tame s g d L a) (hs' : Tame s' k d L a) (hw : BothLE (exp a) W) :
    Test r Y h (fun y => scale (k y) (g y)) (carryMat s s' W) := by
  have geot := l.geom.toGeometry.mono (testRadius_ge l.geom.one_le l.oneY)
  refine ⟨l.extend hs'.adm hs.adm, ?_, ?_⟩
  · intro y p
    exact twist_analytic
      (v := fun z => s'.chart (p.trans (direct y (toU _ z))))
      (u := fun z => s.chart (p.trans (direct y (toU _ z))))
      (analyticAt_op_iff.mpr (hs'.analytic p)) (analyticAt_op_iff.mpr (hs.analytic p))
      analyticAt_const
  intro j y p hp
  rw [scale_apply, carryMat, twist_twist]
  refine (twist_norm (hs'.long geot l.test hp) (hs.long geot l.test hp) _).trans
    ((mul_le_mul_of_nonneg_left hw.1 (by positivity)).trans ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, mul_div_assoc]

  have hh := Nat.cast_nonneg (α := ℝ) h
  linarith only [hh, mul_le_mul_of_nonneg_right l.oneY hh, l.small,
    mul_le_mul_of_nonneg_left l.rate (Nat.cast_nonneg j)]

/-- Flat coordinates of a map s → s', further normalized by W
(so the direct term is the identity). -/
def flatten (s s' : Stage B I) (W : GL I ℂ) (p : πpath B.anchor x) :=
  twist (W⁻¹ * (s'.chart p)⁻¹) (s.chart p)⁻¹

/-- Expected expression, from a monodromy. -/
def ratio (s s' : Stage B I) (W : GL I ℂ) (q : B.Loop) : Matrix I I ℂ :=
  (W⁻¹ * s'.mon q * W * (s.mon q)⁻¹).val

private theorem flatten_carry (hs : s.Valid) (hs' : s'.Valid)
    (p q : πpath B.anchor x) (W : GL I ℂ) :
    flatten s s' W p (carryMat s s' W x q) = ratio s s' W (q.trans p.symm) := by
  rw [flatten, carryMat, twist_twist, _root_.mul_assoc, hs'.chart_ratio, hs.chart_ratio]
  rfl


private theorem flatten_norm
    (hs : Tame s g d L a) (hs' : Tame s' k d L a) (hw : BothLE (exp a) W)
    (hp : Short L ⌈L⌉₊ p) (A : Matrix I I ℂ) :
    ‖flatten s s' W p A‖ ≤ exp (3*a) * scale (k x) (g x) A := by
  have ht := twist_norm (hw.inv.mul (hs'.paid hp).inv) (hs.paid hp).inv
    (twist (k x) (g x) A)
  rw [twist_twist, _root_.mul_assoc, _root_.mul_inv_rev,
    inv_mul_cancel_right, _root_.mul_inv_rev, inv_mul_cancel_right,
    ← Real.exp_add, ← Real.exp_add, show a + a + a = 3*a by ring] at ht
  exact ht

theorem ratio_refl (hs : s.Valid) (hs' : s'.Valid) (W : GL I ℂ) :
    ratio s s' W (.refl _) = 1 := by
  rw [ratio, hs.mon_refl, hs'.mon_refl, inv_one, mul_one, mul_one, inv_mul_cancel, Units.val_one]

private theorem ratio_norm
    (hs : Tame s g d L a) (hs' : Tame s' k d L a) (hw : BothLE (exp a) W)
    {q : B.Loop} (hq : Quick L q) :
    ‖ratio s s' W q‖ ≤ exp (6*a) := by
  refine (((hw.inv.mul (hs'.loop hq)).mul hw).mul (hs.loop hq).inv).1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    show a + 2*a + a + 2*a = 6*a by ring]


open scoped Polynomial

/-- Evaluate a polynomial matrix. -/
abbrev ev {J J' : Type} (Q : Matrix J J' ℂ[X]) (z : ℂ) := Q.map (Polynomial.eval z)

/-- A polynomial matched in flat coordinates. -/
structure Matched (P : Packet B.poles r Y h) (n : ℕ)
    (s s' : Stage B I) (W : GL I ℂ) (Q : Matrix I I ℂ[X]) : Prop where
  deg (i j) : (Q i j).natDegree ≤ ⌈overhead r * h⌉₊
  match_ {x : B.plane} {p : πpath B.anchor x} :
    Short r n p → P.Matches
      (fun q => ratio s s' W (q.trans p.symm)) (flatten s s' W p (ev Q x))

theorem License.obtain_match [CarrierClaim] (l : License B d L a r Y h n)
    (P : Packet B.poles r Y h)
    (hs : Tame s g d L a) (hs' : Tame s' k d L a) (hw : BothLE (exp a) W) :
    ∃ Q, Matched P n s s' W Q := by
  have rp := l.geom.pos
  obtain ⟨f,poly,-,hf⟩ := P.localize l.geom.anchor (test_carry l hs hs' hw)
  choose q qd qe using fun i j => Poly.iff_eval.mp (Poly.matrix_iff.mp poly i j)
  have he z : ev (of q) z = f z := Matrix.ext fun i j => (qe i j z).symm
  refine ⟨of q, qd, ?_⟩
  intro x p hp
  rw [he]
  have hh := Nat.cast_nonneg (α := ℝ) h
  constructor
  · intro w hw'
    refine (ratio_norm hs hs' hw (((P.short hw').trans hp.symm).mono rp l.rle
      (by rw [add_comm]; exact l.nle))).trans ?_
    exact Real.exp_le_exp.mpr (by linarith only [l.small, hh])
  simp only [← flatten_carry hs.toValid hs'.toValid, ← map_smul (flatten ..), ← map_sum, ← map_sub]
  refine (flatten_norm hs hs' hw (hp.mono rp l.rle ((Nat.le_add_right ..).trans l.nle)) _).trans
    ((mul_le_mul_of_nonneg_left (hf _ hp.target) (Real.exp_nonneg _)).trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [l.small, hh, mul_le_mul_of_nonneg_right l.oneY hh]

end OAI.NumberTheory.Transcendence.MumfordTate.L.Jet
