module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Laws
import Mathlib.LinearAlgebra.FreeModule.PID
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectFinite

/-!
# Smith squeeze, and assembly for scalar rules

Proof per *Arithmetic estimates* §E8 / *p-adic Schanuel*. Includes elementary PID diagonalization reusing ideas from
Modularity.Volume.Growth.Length and OAI.LinearAlgebra.SmithCoordinates (modified); inherited credits.
Also uses the tick shift rule, with a forward shift as in `FullBand.Dial`.

Modified (economy): share the price comparison at pad level with
BandTables.Proof.Offset, moving its helper here (credits also as there).
Also sharing more with the Smith witness proof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric

open Filter LimitStates Matrix
open scoped Alphabet

variable {I : Type} [Fintype I] [DecidableEq I]

section

open Module

lemma diagonalization {m : Matrix I I ℤ} (inj : Function.Injective m.toLin') :
    ∃ (a b : Matrix I I ℤ) (r : I → ℤ), IsUnit a.det ∧ IsUnit b.det ∧
      m = a * diagonal r * b := by
  let b := Pi.basisFun ℤ I
  let e := LinearEquiv.ofInjective m.toLin' inj
  obtain ⟨u,r,w,h⟩ := Submodule.exists_smith_normal_form_of_rank_eq b e.symm.finrank_eq
  let v := w.map e.symm
  have d (i) : m.toLin' (v i) = r i • u i := by
    change (e (v i) : I → ℤ) = _
    rw [show v i = _ from Basis.map_apply _ _ _, LinearEquiv.apply_symm_apply, h]
  have diag : LinearMap.toMatrix v u m.toLin' = diagonal r := by
    ext i j
    rw [LinearMap.toMatrix_apply, d, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, diagonal_apply]
    by_cases i = j
    · subst j; simp
    · simp [*, @eq_comm _ j]
  refine ⟨b.toMatrix u, v.toMatrix b, r, b.isUnit_det _, v.isUnit_det _, ?_⟩
  rw [← diag, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

end

private abbrev up : Matrix I I ℤ →+* Matrix I I ℝ := (Int.castRingHom ℝ).mapMatrix

variable [Digit]

lemma unwind {g : Matrix I I ℝ} {p} (h : Margin g p)
    {m : Matrix I I ℤ} (em : up m = ((Digit.val : ℝ) ^ p) • g) :
    ∃ n, n * m = ((Digit.val : ℤ) ^ (2*p)) • 1 := by
  obtain ⟨n,en⟩ := h.right
  rw [Nat.cast_pow] at en
  change up n = _ at en
  refine ⟨n, ?_⟩
  have hi : Function.Injective (up (I := I)) := Matrix.map_injective Int.cast_injective
  apply hi
  rw [_root_.map_mul, em, en, smul_mul_assoc, mul_smul_comm,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.unit),
    smul_smul, ← pow_add, two_mul, map_zsmul, _root_.map_one]
  ext i j
  simp

lemma divisible {g : Matrix I I ℝ} {p} (h : Margin g p)
    {m : Matrix I I ℤ} (em : up m = ((Digit.val : ℝ) ^ p) • g)
    {a b : Matrix I I ℤ} {r : I → ℤ} (hb : IsUnit b.det)
    (f : m = a * diagonal r * b) (i) :
    r i ∣ (Digit.val : ℤ) ^ (2*p) := by
  obtain ⟨n, hn⟩ := unwind h em
  have u := congrArg (fun x => b * x * b⁻¹) hn
  simp only [f, mul_smul_comm, mul_one, smul_mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hb] at u
  simp only [← mul_assoc] at u
  have v := congrArg (fun x => x i i) u
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at v
  exact ⟨_, v.symm.trans (mul_comm ..)⟩

lemma signed_tick {r : ℤ} {p : ℕ} (h : r ∣ (Digit.val : ℤ) ^ (2*p)) :
    ∃ (s d : ℤ), IsUnit s ∧ |d| ≤ p ∧
      (r : ℝ) = Digit.val ^ p * (s * tick d) := by
  have z : 0 < (Digit.val : ℤ) := by exact_mod_cast Digit.prime.pos
  have t : (Digit.val : ℝ) ≠ 0 := by exact_mod_cast Digit.prime.ne_zero
  have dr := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow, Int.natAbs_natCast] at dr
  obtain ⟨k,hk,v⟩ := (Nat.dvd_prime_pow Digit.prime).mp dr
  refine ⟨r.sign, k - (p : ℤ), ?_, by rw [abs_le]; omega, ?_⟩
  · rcases (ne_zero_of_dvd_ne_zero (pow_ne_zero _ z.ne') h).lt_or_gt with l|l
    · rw [Int.sign_eq_neg_one_of_neg l]; exact isUnit_one.neg
    · rw [Int.sign_eq_one_of_pos l]; exact isUnit_one
  · rw [tick, zpow_sub₀ t, zpow_natCast, zpow_natCast, mul_left_comm,
      mul_div_cancel₀ _ (pow_ne_zero _ t)]
    have m := (Int.sign_mul_natAbs r).symm
    rw [v] at m
    exact_mod_cast m

lemma unwind_inj {g : Matrix I I ℝ} {p} (h : Margin g p)
    {m : Matrix I I ℤ} (em : up m = ((Digit.val : ℝ) ^ p) • g) :
    Function.Injective m.toLin' := by
  obtain ⟨n,hn⟩ := unwind h em
  intro x y eq
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at eq
  have u := congrArg (n *ᵥ ·) eq
  simp only [Matrix.mulVec_mulVec, hn, Matrix.smul_mulVec, Matrix.one_mulVec] at u
  exact smul_right_injective _ (pow_ne_zero _ (by exact_mod_cast Digit.prime.ne_zero)) u

lemma arithmeticProof : Arithmetic I where
  factor_dvd h _ em _ _ _ _ hb f := divisible h em hb f
  factorization {g p} h := by
    obtain ⟨m,em⟩ := h.left
    rw [Nat.cast_pow] at em
    change up m = _ at em
    obtain ⟨a,b,r,ha,hb,f⟩ := diagonalization (unwind_inj h em)
    choose s d u v e using fun i => signed_tick (divisible h em hb f i)
    refine ⟨a * diagonal s, b, d, ?_, hb, v, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal]
      exact ha.mul (by exact IsUnit.prod_iff.mpr fun i _ => u i)
    · change g = up _ * _ * up _
      apply smul_right_injective _ (pow_ne_zero p (show (Digit.val : ℝ) ≠ 0 by exact_mod_cast Digit.prime.ne_zero))
      dsimp only
      rw [← em, f, _root_.map_mul, _root_.map_mul, _root_.map_mul,
        mul_assoc (up a) (up (diagonal s)), ← smul_mul_assoc, ← mul_smul_comm]
      congr 2
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_diagonal, RingHom.mapMatrix_apply, Matrix.map_apply,
        smul_eq_mul, up, Int.coe_castRingHom]
      by_cases i = j
      · subst j; simpa using e i
      · simp [*]

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

section

variable {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def price (x y : A X) := (Arena.D x y, dist x y ^ 2)

lemma rewire [Arena.Facts] (e : X ≃+ Y) (x y : A X) :
    price (run e.toEquiv x) (run e.toEquiv y) = price x y := by
  have := (ENNReal.ofReal_eq_ofReal_iff (StateSpace.Debt.pos ..) (StateSpace.Debt.pos ..)).mp
    (StateSpace.Debt.rewire 0 e x y)
  simp only [StateSpace.Debt.f, neg_zero, Arena.shift_zero] at this
  rw [price, price, this, dist_run]

variable {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

def tab {ι : Type} [Finite ι] (X : DigitBand ι) (x y : StateSpace A t ι) := price (x.restrict X) (y.restrict X)

variable [Arena.Facts] [StateSpace.ActionFacts] [A.FlagInterpolation] [A.Fold]

lemma int_price {a : Matrix ι ι ℤ} (h : IsUnit a.det) (J : Region) (x y : StateSpace A t ι) :
    tab (J.all _) (x.act (a.map Int.cast)) (y.act (a.map Int.cast)) =
      tab (J.all _) x y := by
  rw [tab, tab, StateSpace.restrict_int h, StateSpace.restrict_int h, rewire]

lemma midway [Arithmetic ι] {p : ℕ} {g : Matrix ι ι ℝ} (h : Margin g p) (J : Region) :
    ∃ (k : Matrix ι ι ℝ) (Y : DigitBand ι), k.det ≠ 0 ∧ Y ≤ (J.widen p).all _ ∧
    ∀ x y : StateSpace A t ι,
      tab (J.all _) (x.act g) (y.act g) = tab Y (x.act k) (y.act k) ∧
      tab ((J.widen p).all _) (x.act k) (y.act k) = tab ((J.widen p).all _) x y := by
  obtain ⟨a,b,d,ha,hb,r,rfl⟩ := factorization h
  have u := ((Matrix.isUnit_iff_isUnit_det _).mp h.unit).ne_zero
  rw [Matrix.det_mul, mul_ne_zero_iff] at u
  let Y := (J.all ι).shift (-d)
  have y : Y.shift d = J.all ι := by
    ext <;> simp [Y, DigitBand.shift]
  refine ⟨_, Y, u.2, ?_, fun x z => ⟨?_, int_price hb ..⟩⟩
  · intro j
    have h' := abs_le.mp (r j)
    change J.shift (-(d j)) ≤ J.widen p
    simp only [Region.le_iff, Region.shift_lo, Region.shift_hi, Region.widen_lo, Region.widen_hi]
    omega
  · rw [StateSpace.act_mul u.1 u.2, StateSpace.act_mul u.1 u.2]
    rw [Matrix.det_mul, mul_ne_zero_iff] at u
    rw [StateSpace.act_mul u.1.1 u.1.2, StateSpace.act_mul u.1.1 u.1.2, int_price ha,
      ← y, tab, tab, StateSpace.restrict_ticks, StateSpace.restrict_ticks, rewire]

end

variable {α : Type} {t : Therm} {B : Batch α}

private abbrev ticks (d : α → I → ℤ) (i : α) := diagonal fun j => tick (d i j)

lemma tick_units (d : α → I → ℤ) :
    ∀ᶠ i in B.U, IsUnit (ticks d i) :=
  Eventually.of_forall fun _ => by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => (tick_pos _).ne'

lemma up_units {g : α → Matrix I I ℤ} (h : ∀ i, IsUnit (g i).det) :
    ∀ᶠ i in B.U, IsUnit (up (g i)) :=
  Eventually.of_forall fun i => ((Matrix.isUnit_iff_isUnit_det _).mpr (h i)).map _

section
variable [Lens] [StateSpace.ActionFacts] [B.VanishingBatch]

section
variable (a : FullBand B t I)

lemma band (J : α → Region) {g : α → Matrix I I ℤ} (h : ∀ i, IsUnit (g i).det) :
    (a.act (fun i => up (g i))).onBand J =
      (a.onBand J).relabel (fun i => ((J i).aut (h i)).toEquiv) :=
  ((a.shows.act (up_units h)).restrict _).unique
    ((a.shows.restrict _).run (fun i => (J i).aut (h i)))
    (funext fun i => StateSpace.restrict_int (h i) _ _)

lemma deep (u) {g : α → Matrix I I ℤ} (h : ∀ i, IsUnit (g i).det) :
    (a.act (fun i => up (g i))).fullIn u =
      (a.fullIn u).relabel (fun p => (fullAut g h p).toEquiv) :=
  ((a.shows.act (up_units h)).fullIn u).unique
    ((a.shows.fullIn u).run (fullAut g h))
    (funext fun p => StateSpace.restrict_int (h p.1) _ _)

lemma slide (J : α → DigitBand I) (d : α → I → ℤ) :
    (a.act (ticks d)).restrict (fun i => (J i).shift (d i)) =
      (a.restrict J).relabel (fun i => ((J i).slide (d i)).toEquiv) :=
  ((a.shows.act (tick_units d)).restrict _).unique
    ((a.shows.restrict J).run (fun i => (J i).slide (d i)))
    (funext fun _ => StateSpace.restrict_ticks _ _ _)

end

def cost (a b : FullBand B t I) (J : α → DigitBand I) :=
  ((a.restrict J).D (b.restrict J), (a.restrict J).sq (b.restrict J))

omit [DecidableEq I] [StateSpace.ActionFacts] in
lemma cost_eq_of_tabs {a b a' b' : FullBand B t I} {x y x' y' : BandFamily B t I}
    (hx : x.Shows a) (hy : y.Shows b) (hx' : x'.Shows a') (hy' : y'.Shows b')
    {J J' : α → DigitBand I}
    (h : ∀ᶠ i in B.U, tab (J i) (x i) (y i) = tab (J' i) (x' i) (y' i)) :
    cost a b J = cost a' b' J' := by
  unfold cost
  rw [← (hx.restrict J).D_eq (hy.restrict J), ← (hx'.restrict J').D_eq (hy'.restrict J'),
    ← (hx.restrict J).sq_eq (hy.restrict J), ← (hx'.restrict J').sq_eq (hy'.restrict J')]
  exact Prod.ext (B.eval_congr (h.mono fun _ => congrArg Prod.fst))
    (B.eval_congr (h.mono fun _ => congrArg Prod.snd))

variable (a b : FullBand B t I) (J : α → Region)

lemma estimate {g : α → Matrix I I ℝ} {p : α → ℕ} (h : ∀ᶠ i in B.U, Margin (g i) (p i)) :
    cost (a.act g) (b.act g) (fun i => (J i).all I) ≤
      cost a b (fun i => ((J i).widen (p i)).all I) := by
  have : Arithmetic I := arithmeticProof
  choose! k Y u sub e using fun i (m : Margin (g i) (p i)) =>
    midway (A := B.arena i) (t := t) m (J i)
  have g' := h.mono fun _ hi => hi.unit
  have k' : ∀ᶠ i in B.U, IsUnit (k i) := h.mono fun i hi =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (u i hi))
  calc
    _ = cost (a.act k) (b.act k) Y :=
      cost_eq_of_tabs (a.shows.act g') (b.shows.act g') (a.shows.act k') (b.shows.act k')
        (h.mono fun i hi => (e i hi (a.rep i) (b.rep i)).1)
    _ ≤ cost (a.act k) (b.act k) _ :=
      ⟨restrict_D_mono _ _ (h.mono sub), restrict_sq_mono _ _ (h.mono sub)⟩
    _ = _ := cost_eq_of_tabs (a.shows.act k') (b.shows.act k') a.shows b.shows
      (h.mono fun i hi => (e i hi (a.rep i) (b.rep i)).2)

end

omit [Digit] in
public theorem of_prerequisites [Lens] [StateSpace.ActionFacts] : Numeric where
  toCore := inferInstance
  arithmetic _ := arithmeticProof
  rules := @fun _ _ _ _ _ _ _ _ => {
    onBand_int := fun a J _ h => band a J h
    fullIn_int := fun a u _ h => deep a u h
    restrict_slide := slide
    smith_D := fun h a b J => (estimate a b J h).1
    smith_sq := fun h a b J => (estimate a b J h).2
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Numeric

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars

open Filter LimitStates Matrix
open scoped Alphabet

open Real in
private lemma kink (s v : ℝ) :
    |log (√(exp (2*s) + exp (2*v)) / exp s) - max (v - s) 0| ≤ log 2 / 2 := by
  rw [log_div (by positivity) (by positivity), log_sqrt (by positivity), log_exp,
    show (0 : ℝ) = s - s from (sub_self s).symm, max_sub_sub_right]
  have lower : exp (2 * max v s) ≤ exp (2*s) + exp (2*v) := by
    rcases max_choice v s with h|h <;> rw [h] <;> simp [(exp_pos _).le]
  have upper : exp (2*s) + exp (2*v) ≤ 2 * exp (2 * max v s) := by
    nth_rw 3 [two_mul]
    gcongr
    · exact le_max_right ..
    · exact le_max_left ..
  have l := log_le_log (by positivity) lower
  have u := log_le_log (by positivity) upper
  rw [log_exp] at l
  rw [log_mul (by positivity) (by positivity), log_exp] at u
  rw [abs_le]
  constructor <;> linarith

section

variable [Digit] [Numeric] [StateSpace.MaxwellFacts] [StateSpace.SpeedFacts] [StateSpace.ComplexFacts]
variable {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type} [Finite I]

open Real in
lemma scalarRules : ScalarRules B t I where
  real := by
    rintro a ⟨x,h,m⟩; exact ⟨_,h,m.real⟩
  dial_zero := dial_zero
  D_dial := by
    rintro a ⟨x,h,m⟩ s v
    have k : max (B.eval v - B.eval s) 0 =
        B.eval (fun i => log (√(exp (2*s i) + exp (2*v i)) / exp (s i))) := by
      rw [← Scale.eval_sub, ← B.eval_zero, ← Scale.eval_max]
      exact (B.eval_eq_of_bound _ (Eventually.of_forall fun _ => kink ..)).symm
    rw [k, ← Scale.eval_const_mul, ← (h.dial _).D (h.dial _)]
    refine B.eval_congr ?_
    filter_upwards [m, h.live.localized] with i p q
    exact StateSpace.RMaxwell.D_dial p q (s i) (v i)
  real_scalar := by
    rintro _ a ⟨x,h,m⟩ z n
    let := Fintype.ofFinite I
    refine (h.act ?_).eq_of_eventuallyEq (h.dial _) ?_
    · filter_upwards [n] with i ni
      simp [Matrix.isUnit_iff_isUnit_det, ni]
    · filter_upwards [m, n] with i mi ni
      exact StateSpace.RMaxwell.scalar mi ni
  complex_scalar := by
    rintro _ a ⟨x,h,m⟩ z n
    let := Fintype.ofFinite I
    refine (h.label ?_).eq_of_eventuallyEq (h.dial _) ?_
    · filter_upwards [n] with i ni
      simp [Matrix.isUnit_iff_isUnit_det, ni]
    · filter_upwards [m, n] with i mi ni
      exact StateSpace.Maxwell.scalar mi ni

end

public theorem of_prerequisites [Numeric] [StateSpace.MaxwellFacts] [StateSpace.SpeedFacts] [StateSpace.ComplexFacts] : Scalars where
  toNumeric := inferInstance
  scalar := @fun _ _ _ _ _ _ _ => scalarRules

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Scalars

namespace OAI.NumberTheory.Transcendence.PeriodBounds

public theorem FullBandLaws.of_prerequisites [StateLaws] [FullBand.Scalars] [FullBand.BandStepComparison]
    [FullBand.Lens] [FullBand.Propagation] : FullBandLaws :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
