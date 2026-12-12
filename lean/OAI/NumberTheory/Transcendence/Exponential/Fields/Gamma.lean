module

public import OAI.NumberTheory.Transcendence.Exponential.MClass
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Gamma value identities; labels

Here we provide the real beta integral and Gamma reflection identity in a
form convenient for rational arguments. Also, we work out labels as needed
in Paper 3: we define the expected Gamma label, show distinct arguments
in (0,1) give non-proportional labels, and reduce computing actual labels
to beta integrals. See later files for the actual label theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex Set MeasureTheory
open scoped Real

/-! ## Real beta integral -/

theorem real_beta_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) ∧
    Real.Gamma a * Real.Gamma b = Real.Gamma (a + b) *
      ∫ x : ℝ in Ioo 0 1, x ^ (a - 1) * (1 - x) ^ (b - 1) := by
  have he : EqOn (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) * (1 - x) ^ ((b : ℂ) - 1))
      (fun x => ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ)) (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [ofReal_mul, ofReal_cpow hx.1.le, ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  have ha' : 0 < (a : ℂ).re := ha
  have hb' : 0 < (b : ℂ).re := hb
  constructor
  · have h := ((betaIntegral_convergent ha' hb').1.mono_set Ioo_subset_Ioc_self)
    exact (h.congr_fun he measurableSet_Ioo).integrable.re
  · apply ofReal_injective
    rw [ofReal_mul, ofReal_mul, ← Gamma_ofReal, ← Gamma_ofReal, ← Gamma_ofReal, ofReal_add,
      Gamma_mul_Gamma_eq_betaIntegral ha' hb', betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo he, integral_complex_ofReal]

/-! ## Reflection -/

theorem sin_pi_mul_rat_mem_qbar (x : ℚ) : sin (π * x) ∈ qbar := by
  have h : exp (π * x * I) ∈ qbar := by
    convert! (mem_logSpace _).mp (logSpace.smul_mem (x / 2) two_pi_I_mem_logSpace) using 2
    rw [Rat.smul_def]
    push_cast
    ring
  have hI : I ∈ qbar := by
    suffices I ^ 2 ∈ qbar from IsIntegral.of_pow (n := 2) (by decide) this
    rw [I_sq]
    exact neg_mem (one_mem _)
  rw [sin, neg_mul, exp_neg]
  exact qbar.div_mem (mul_mem (sub_mem (inv_mem h) h) hI) (ofNat_mem ..)

theorem Gamma_rat_reflection (x : ℚ) :
    ∃ c : qbar, Gamma x * Gamma (1 - x) = (c : ℂ) * π := by
  rw [Gamma_mul_Gamma_one_sub, div_eq_mul_inv, mul_comm]
  exact ⟨⟨_, inv_mem (sin_pi_mul_rat_mem_qbar _)⟩, rfl⟩

theorem real_Gamma_rat_reflection (x : ℚ) :
    ∃ c : qbar, ((Real.Gamma x * Real.Gamma (1 - x) : ℝ) : ℂ) = (c : ℂ) * π := by
  simp only [ofReal_mul, ← Gamma_ofReal, ofReal_sub, ofReal_one, ofReal_ratCast]
  exact Gamma_rat_reflection x

variable {x y : ℚ}

theorem rat_noninteger_iff : (¬ ∃ n : ℤ, x = n) ↔ Int.fract x ≠ 0 := by
  simpa using not_congr (Int.fract_eq_fract (a := x) (b := 0)).symm

theorem rat_fract_ne_zero (hx : x ∈ Ioo 0 1) : Int.fract x ≠ 0 := by
  rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]
  exact hx.1.ne'

theorem Gamma_rat_ne_zero (hx : Int.fract x ≠ 0) : Gamma x ≠ 0 := by
  apply Gamma_ne_zero
  rintro n h
  exact rat_noninteger_iff.mpr hx ⟨-(n : ℤ), by exact_mod_cast h⟩

theorem Gamma_rat_class_add_one (hx : Int.fract x ≠ 0) :
    mclass (Gamma (x + 1)) = mclass (Gamma x) := by
  have h : (x : ℂ) ≠ 0 := by
    norm_cast
    rintro rfl
    simp at hx
  rw [Gamma_add_one _ h, mclass_mul_left h (qbar.algebraMap_mem x)]

theorem Gamma_rat_class_add_int (hx : Int.fract x ≠ 0) (n : ℤ) :
    mclass (Gamma (x + n)) = mclass (Gamma x) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, ← ih]
    simpa only [Rat.cast_add, Rat.cast_intCast] using Gamma_rat_class_add_one (x := x + (n : ℤ))
      ((Int.fract_add_intCast x _).trans_ne hx)
  | pred n ih =>
    rw [← ih]
    have h := Gamma_rat_class_add_one
      ((Int.fract_add_intCast x (-(n : ℤ) - 1)).trans_ne hx)
    rw [Rat.cast_add, Rat.cast_intCast, add_assoc, ← Int.cast_one (R := ℂ), ← Int.cast_add,
      sub_add_cancel] at h
    exact h.symm

def gammaClass (x : ℚ) := mclass (Gamma x)

theorem gammaClass_fract (hx : Int.fract x ≠ 0) : gammaClass (Int.fract x) = gammaClass x := by
  simpa [gammaClass, Int.fract, sub_eq_add_neg] using Gamma_rat_class_add_int hx (-⌊x⌋)

theorem gammaClass_reflect (hx : x ∈ Ioo 0 1) :
    gammaClass x + gammaClass (1 - x) = mclass π := by
  have hx' : 1 - x ∈ Ioo 0 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := mul_ne_zero (Gamma_rat_ne_zero (rat_fract_ne_zero hx))
    (Gamma_rat_ne_zero (rat_fract_ne_zero hx'))
  rw [gammaClass, gammaClass, ← mclass_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    mclass_eq_mul h (by exact_mod_cast Real.pi_ne_zero), Rat.cast_sub, Rat.cast_one]
  exact Gamma_rat_reflection x

theorem gammaClass_add (hx : 0 < x) (hy : 0 < y) :
    gammaClass x + gammaClass y = gammaClass (x + y) + mclass (betaIntegral x y) := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hy' : 0 < (y : ℂ).re := by simpa using hy
  have h := mul_ne_zero (Gamma_ne_zero_of_re_pos hx') (Gamma_ne_zero_of_re_pos hy')
  simp only [gammaClass, Rat.cast_add]
  rw [← mclass_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  rw [Gamma_mul_Gamma_eq_betaIntegral hx' hy'] at h ⊢
  exact mclass_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

/-! ## Expected labels -/

/-- Exponential identifying ℚ/ℤ with roots of unity. -/
def cisQ (x : ℚ) : qbar :=
  ⟨exp (2 * π * I * x), by
    rw [mul_comm _ (x : ℂ), ← Rat.smul_def]
    exact (mem_logSpace _).mp (logSpace.smul_mem x two_pi_I_mem_logSpace)⟩

theorem coe_cisQ (x : ℚ) : (cisQ x : ℂ) = exp (2 * π * I * x) := rfl

@[simp] theorem cisQ_zero : cisQ 0 = 1 := Subtype.ext (by simp [coe_cisQ])

theorem cisQ_ne_zero (x : ℚ) : cisQ x ≠ 0 := by
  intro h
  exact exp_ne_zero _ (congrArg (fun z : qbar => (z : ℂ)) h)

theorem cisQ_add (x y : ℚ) : cisQ (x + y) = cisQ x * cisQ y :=
  Subtype.ext (by simp [coe_cisQ, mul_add, exp_add])

theorem cisQ_nat_mul (n : ℕ) (x : ℚ) : cisQ (n * x) = cisQ x ^ n :=
  Subtype.ext (by simp [coe_cisQ, ← exp_nat_mul, mul_left_comm])

theorem cisQ_eq : cisQ x = cisQ y ↔ Int.fract x = Int.fract y := by
  rw [Int.fract_eq_fract, ← Subtype.coe_inj, coe_cisQ, coe_cisQ, ← div_eq_one_iff_eq (exp_ne_zero _),
    ← exp_sub, ← mul_sub, exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm (n : ℂ), mul_right_inj' (by simp [Real.pi_ne_zero])]
  norm_cast

theorem cisQ_eq_one : cisQ x = 1 ↔ Int.fract x = 0 := by simpa using (cisQ_eq (x := x) (y := 0))

@[simp] theorem cisQ_one : cisQ 1 = 1 := cisQ_eq_one.mpr Int.fract_one

@[simp] theorem cisQ_fract (x : ℚ) : cisQ (Int.fract x) = cisQ x := by simp [cisQ_eq]

abbrev GammaGal := qbar ≃ₐ[ℚ] qbar

theorem exists_cycFrac (x : ℚ) (σ : GammaGal) :
    ∃ y : ℚ, y ∈ Ico 0 1 ∧ cisQ y = σ (cisQ x) := by
  have hp : IsPrimitiveRoot (cisQ x : ℂ) x.den := isPrimitiveRoot_exp_rat x
  have h : cisQ x ^ x.den = 1 := Subtype.ext hp.pow_eq_one
  have h' := congrArg σ h
  rw [map_pow, map_one] at h'
  let : NeZero x.den := ⟨x.den_nz⟩
  obtain ⟨n, _, he⟩ := hp.eq_pow_of_pow_eq_one (ξ := (σ (cisQ x) : ℂ)) (congrArg Subtype.val h')
  refine ⟨Int.fract (n * x), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  rw [cisQ_fract, cisQ_nat_mul]
  exact Subtype.ext he

variable (σ : GammaGal)

/-- Fractional part after action by the cyclotomic character. -/
def cycFrac (x : ℚ) : ℚ := (exists_cycFrac x σ).choose

theorem cycFrac_mem (x : ℚ) : cycFrac σ x ∈ Ico 0 1 := (exists_cycFrac x σ).choose_spec.1

theorem cisQ_cycFrac (x : ℚ) : cisQ (cycFrac σ x) = σ (cisQ x) := (exists_cycFrac x σ).choose_spec.2

theorem cycFrac_eq (hy : y ∈ Ico 0 1) (h : cisQ y = σ (cisQ x)) :
    cycFrac σ x = y := by
  rw [← cisQ_cycFrac, cisQ_eq, Int.fract_eq_self.mpr hy,
    Int.fract_eq_self.mpr (cycFrac_mem σ x)] at h
  exact h.symm

theorem cycFrac_pos (hx : Int.fract x ≠ 0) : 0 < cycFrac σ x := by
  apply (cycFrac_mem σ x).1.lt_of_ne
  intro h
  apply hx
  rw [← cisQ_eq_one, ← σ.injective.eq_iff, ← cisQ_cycFrac, ← h, cisQ_zero, map_one]

theorem cycFrac_one_sub (hx : Int.fract x ≠ 0) : cycFrac σ (1 - x) = 1 - cycFrac σ x := by
  refine cycFrac_eq _ ⟨sub_nonneg.mpr (cycFrac_mem σ x).2.le, by linarith [cycFrac_pos σ hx]⟩ ?_
  rw [← mul_left_inj' (cisQ_ne_zero (cycFrac σ x)), ← cisQ_add, cisQ_cycFrac, ← map_mul,
    ← cisQ_add]
  simp

theorem cycFrac_add (x y : ℚ) : cycFrac σ (x + y) =
    cycFrac σ x + cycFrac σ y + (if cycFrac σ x + cycFrac σ y < 1 then 0 else -1) := by
  refine cycFrac_eq _ ?_ ?_
  · obtain ⟨a, b⟩ := cycFrac_mem σ x
    obtain ⟨c, d⟩ := cycFrac_mem σ y
    split <;> constructor <;> linarith
  · have h : cisQ (-1) = 1 := by
      rw [cisQ_eq_one, show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num]
      exact Int.fract_intCast _
    simp only [cisQ_add, cisQ_cycFrac, map_mul]
    split <;> simp [h]

@[simp] theorem cycFrac_fract (x : ℚ) : cycFrac σ (Int.fract x) = cycFrac σ x :=
  cycFrac_eq _ (cycFrac_mem ..) (by rw [cisQ_cycFrac, cisQ_fract])

@[simp] theorem cycFrac_id (x : ℚ) : cycFrac 1 x = Int.fract x :=
  cycFrac_eq _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (cisQ_fract x)

open scoped ComplexConjugate

def GammaGal.conj : GammaGal := (Complex.conjAe.restrictScalars ℚ).restrictNormal qbar

theorem GammaGal.coe_conj (x : qbar) : (GammaGal.conj x : ℂ) = conj (x : ℂ) :=
  (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes qbar x

theorem conj_cisQ (x : ℚ) : GammaGal.conj (cisQ x) = cisQ (-x) :=
  Subtype.ext (by rw [GammaGal.coe_conj, coe_cisQ, coe_cisQ, ← exp_conj]; simp [map_ofNat])

theorem cycFrac_conj (x : ℚ) : cycFrac GammaGal.conj x = Int.fract (-x) :=
  cycFrac_eq _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (by rw [conj_cisQ, cisQ_fract])

/-- The Gamma label \(h_x(g) = 1 - \{g x\}\), used for nonintegral \(x\). -/
def gammaLabel (x : ℚ) : GammaGal → ℚ := fun g => 1 - cycFrac g x

theorem gammaLabel_one_sub (hx : Int.fract x ≠ 0) :
    gammaLabel x + gammaLabel (1 - x) = 1 := by
  ext
  simp only [Pi.add_apply, gammaLabel, cycFrac_one_sub _ hx, Pi.one_apply]
  ring

theorem gammaLabel_add (x y : ℚ) :
    gammaLabel x σ + gammaLabel y σ - gammaLabel (x + y) σ =
      if cycFrac σ x + cycFrac σ y < 1 then 1 else 0 := by
  rw [gammaLabel, gammaLabel, gammaLabel, cycFrac_add]
  split <;> ring

@[simp] theorem gammaLabel_fract (x : ℚ) : gammaLabel (Int.fract x) = gammaLabel x :=
  funext fun _ => by simp [gammaLabel]

theorem gammaLabel_id (x : ℚ) : gammaLabel x 1 = 1 - Int.fract x := by simp [gammaLabel]

theorem gammaLabel_conj (hx : Int.fract x ≠ 0) : gammaLabel x GammaGal.conj = Int.fract x := by
  rw [gammaLabel, cycFrac_conj, Int.fract_neg hx]
  ring

theorem gammaLabel_pos (x : ℚ) : 0 < gammaLabel x σ := sub_pos.mpr (cycFrac_mem σ x).2

theorem gammaLabel_ne_zero (x : ℚ) : gammaLabel x ≠ 0 :=
  fun h => (gammaLabel_pos 1 x).ne' (congrFun h 1)

theorem gammaLabel_not_proportional {r : ℚ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (h : r • gammaLabel x = gammaLabel y) : x = y := by
  have h₁ := congrFun h 1
  have h₂ := congrFun h GammaGal.conj
  rw [Pi.smul_apply, gammaLabel_id, gammaLabel_id, smul_eq_mul] at h₁
  rw [Pi.smul_apply, gammaLabel_conj (rat_fract_ne_zero hx),
    gammaLabel_conj (rat_fract_ne_zero hy), smul_eq_mul] at h₂
  have : r = 1 := by linarith
  rwa [this, one_mul, Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩,
    Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩] at h₂

/-! ## Reduction to beta integrals -/

private theorem additive_vanish {V : Type*} [AddCommGroup V] [Module ℚ V] (m : ℕ) (f : ℕ → V)
    (hm : 1 < m)
    (hend : f 1 + f (m - 1) = 0)
    (hadd : ∀ a, 0 < a → a + 1 < m → f a + f 1 = f (a + 1)) :
    ∀ a, 0 < a → a < m → f a = 0 := by
  have hind : ∀ a, 0 < a → a < m → f a = a • f 1 := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => simp
    | succ a ha ih =>
      intro h
      rw [← hadd a ha h, ih (by omega), add_smul, one_smul]
  have h : f 1 = 0 := by
    rw [← smul_eq_zero_iff_right (show (m : ℚ) ≠ 0 by positivity), Nat.cast_smul_eq_nsmul]
    calc
      m • f 1 = (1 + (m - 1)) • f 1 := by rw [Nat.add_sub_of_le hm.le]
      _ = 0 := by rw [add_smul, one_smul, ← hind (m - 1) (by omega) (by omega), hend]
  intro a ha h'
  rw [hind a ha h', h, smul_zero]

/-- Beta label for \(x,y>0\), \(x+y<1\). -/
def betaLabel (x y : ℚ) : GammaGal → ℚ :=
  fun g => if cycFrac g x + cycFrac g y < 1 then 1 else 0

/-- Beta at rational arguments. -/
def betaQ (x y : ℚ) : ℂ := betaIntegral x y

theorem gamma_mem_of_beta_nat (W : Submodule ℚ (MClass × (GammaGal → ℚ)))
    (htate : (mclass π, 1) ∈ W)
    {m : ℕ} (hm : 1 < m)
    (hbeta : ∀ a : ℕ, 0 < a → a + 1 < m →
      (mclass (betaQ (a / m) (1 / m)), betaLabel (a / m) (1 / m)) ∈ W)
    {a : ℕ} (ha : 0 < a) (ham : a < m) :
    (gammaClass (a / m), gammaLabel (a / m)) ∈ W := by
  have hm' : (1 : ℚ) < m := by exact_mod_cast hm
  have h : 1 / (m : ℚ) ∈ Ioo 0 1 := ⟨by positivity, (by rw [div_lt_one (by positivity)]; exact hm')⟩
  rw [← Submodule.Quotient.mk_eq_zero W]
  apply additive_vanish m
    (fun a => W.mkQ (gammaClass (a / m), gammaLabel (a / m))) hm _ _ a ha ham
  · rw [← map_add, Prod.mk_add_mk, Nat.cast_one, Nat.cast_sub hm.le, Nat.cast_one, sub_div,
      div_self (by positivity), gammaClass_reflect h, gammaLabel_one_sub (rat_fract_ne_zero h)]
    exact (Submodule.Quotient.mk_eq_zero _).mpr htate
  · intro b hb hbm
    rw [← sub_eq_zero, ← map_add, ← map_sub, Prod.mk_add_mk, Prod.mk_sub_mk,
      Nat.cast_add, Nat.cast_one, add_div, gammaClass_add (by positivity) h.1,
      add_sub_cancel_left,
      show gammaLabel _ + gammaLabel _ - gammaLabel _ = _ from funext (fun g => gammaLabel_add g _ _)]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hbeta b hb hbm)

theorem exists_num_den (hx : x ∈ Ioo 0 1) :
    ∃ a m : ℕ, 0 < a ∧ a < m ∧ a / (m : ℚ) = x := by
  have hn := Rat.num_pos.mpr hx.1
  have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have he : x.num.toNat / (x.den : ℚ) = x := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le, Rat.num_div_den]
  refine ⟨x.num.toNat, x.den, by omega, ?_, he⟩
  exact_mod_cast (div_lt_one hd).mp (he.trans_lt hx.2)

/-- In particular, take W the graph of the CM label on the CM span. -/
theorem gamma_mem_of_beta (W : Submodule ℚ (MClass × (GammaGal → ℚ)))
    (htate : (mclass π, 1) ∈ W)
    (hbeta : ∀ a m : ℕ, 0 < a → a + 1 < m →
      (mclass (betaQ (a / m) (1 / m)), betaLabel (a / m) (1 / m)) ∈ W)
    (hx : Int.fract x ≠ 0) :
    (gammaClass x, gammaLabel x) ∈ W := by
  obtain ⟨a, m, ha, ham, he⟩ :=
    exists_num_den ⟨(Int.fract_nonneg x).lt_of_ne hx.symm, Int.fract_lt_one x⟩
  rw [← gammaClass_fract hx, ← gammaLabel_fract, ← he]
  exact gamma_mem_of_beta_nat W htate (by omega) (fun a => hbeta a m) ha ham

/-! ## Reading labels via residues -/

section

variable {m : ℕ} [NeZero m]

/-- Fraction with denominator m as a function of the numerator residue. -/
def fracRep (e : ZMod m) : ℚ := e.val / (m : ℚ)

theorem fracRep_mem (e : ZMod m) : fracRep e ∈ Ico 0 1 :=
  ⟨by unfold fracRep; positivity,
   (div_lt_one (by exact_mod_cast Nat.pos_of_neZero m)).mpr (by exact_mod_cast e.val_lt)⟩

theorem fracRep_pos {e : ZMod m} (he : e ≠ 0) : 0 < fracRep e := by
  have : 0 < e.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero e).mp he)
  unfold fracRep
  have hm := Nat.pos_of_neZero m
  positivity

theorem fracRep_natCast (a : ℕ) : fracRep (a : ZMod m) = Int.fract (a / (m : ℚ)) := by
  rw [← Int.fract_eq_self.mpr (fracRep_mem _), Int.fract_eq_fract]
  refine ⟨-(↑(a / m) : ℤ), ?_⟩
  rw [fracRep, ZMod.val_natCast, ← sub_div, div_eq_iff (by exact_mod_cast NeZero.ne m),
    Int.cast_neg, Int.cast_natCast, neg_mul, mul_comm, ← Nat.cast_mul]
  have : (↑(m * (a / m)) : ℚ) + ↑(a % m) = ↑a := by rw [← Nat.cast_add, Nat.div_add_mod]
  linarith

theorem fracRep_add (a b : ZMod m) : fracRep (a + b) = Int.fract (fracRep a + fracRep b) := by
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add,
      fracRep_natCast, Nat.cast_add, add_div]
  rfl

theorem fracRep_neg {e : ZMod m} (he : e ≠ 0) : fracRep (-e) = 1 - fracRep e := by
  have hepos := fracRep_pos he
  have h := fracRep_add e (-e)
  have h' : Int.fract (fracRep (-e)) = Int.fract (-fracRep e) := by
    rw [Int.fract_eq_fract, sub_neg_eq_add, add_comm]
    rw [add_neg_cancel, show fracRep (0 : ZMod m) = 0 by simp [fracRep]] at h
    exact (not_iff_not.mp rat_noninteger_iff).mpr h.symm
  have hf := Int.fract_eq_self.mpr (fracRep_mem e)
  rwa [Int.fract_eq_self.mpr (fracRep_mem _), Int.fract_neg (hf.trans_ne hepos.ne'), hf] at h'

variable (m) in
theorem cisQ_primitive : IsPrimitiveRoot (cisQ (1 / m)) m := by
  refine IsPrimitiveRoot.of_map_of_injective ?_ qbar.val.injective
  change IsPrimitiveRoot (exp _) _
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, mul_one_div]
  exact isPrimitiveRoot_exp _ (NeZero.ne m)

omit [NeZero m] in
theorem cisQ_fracRep (e : ZMod m) : cisQ (fracRep e) = cisQ (1 / m) ^ e.val := by
  rw [← cisQ_nat_mul, mul_one_div]
  rfl

theorem exists_coe_cisQ {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ u : (ZMod m)ˣ, (cisQ (fracRep (u : ZMod m)) : ℂ) = ζ := by
  have hprim : IsPrimitiveRoot (cisQ (1 / m) : ℂ) m :=
    (cisQ_primitive m).map_of_injective qbar.val.injective
  obtain ⟨i, hi, rfl⟩ := hprim.eq_pow_of_pow_eq_one hζ.pow_eq_one
  refine ⟨ZMod.unitOfCoprime i ((hprim.pow_iff_coprime (Nat.pos_of_neZero _) _).mp hζ), ?_⟩
  rw [ZMod.coe_unitOfCoprime, cisQ_fracRep, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  rfl

theorem fracRep_mul_natCast (e : ZMod m) (a : ℕ) :
    fracRep (e * (a : ZMod m)) = Int.fract (a * fracRep e) := by
  rw [fracRep, fracRep]
  conv_lhs => rw [mul_comm, ← ZMod.natCast_zmod_val e, ← Nat.cast_mul]
  rw [← fracRep, fracRep_natCast, Nat.cast_mul, mul_div_assoc]

/-- Read a Gamma label at any σ realizing a residue. -/
theorem cycFrac_nat_div {e : ZMod m} (he : σ (cisQ (1 / m)) = cisQ (fracRep e)) (a : ℕ) :
    cycFrac σ (a / m) = fracRep (e * (a : ZMod m)) := by
  refine cycFrac_eq _ (fracRep_mem _) ?_
  rw [fracRep_mul_natCast, cisQ_fract, cisQ_nat_mul, ← he, ← map_pow, ← cisQ_nat_mul, mul_one_div]

theorem gammaLabel_nat_div {e : ZMod m} (he : σ (cisQ (1 / m)) = cisQ (fracRep e)) (a : ℕ) :
    gammaLabel (a / m) σ = 1 - fracRep (e * (a : ZMod m)) := by rw [gammaLabel, cycFrac_nat_div σ he]

theorem betaLabel_nat_div {e : ZMod m} (he : σ (cisQ (1 / m)) = cisQ (fracRep e)) (a : ℕ) :
    betaLabel (a / m) (1 / m) σ =
      if fracRep (e * (a : ZMod m)) + fracRep e < 1 then 1 else 0 := by
  have hy := cycFrac_eq _ (fracRep_mem _) he.symm
  rw [betaLabel, cycFrac_nat_div σ he, hy]

end

/-! ## Particular beta values -/

theorem betaQ_ne_zero (hx : 0 < x) (hy : 0 < y) : betaQ x y ≠ 0 := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hy' : 0 < (y : ℂ).re := by simpa using hy
  have h := mul_ne_zero (Gamma_ne_zero_of_re_pos hx') (Gamma_ne_zero_of_re_pos hy')
  rw [Gamma_mul_Gamma_eq_betaIntegral hx' hy'] at h
  exact right_ne_zero_of_mul h

theorem gamma_quarter_sq_div : Gamma (1 / 4) ^ 2 / (√π : ℂ) = betaQ (1 / 4) (1 / 4) := by
  have h : 0 < (1 / 4 : ℂ).re := by norm_num
  rw [betaQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, betaIntegral_eq_Gamma_mul_div _ _ h h,
    _root_.sq, show (1 / 4 : ℂ) + 1 / 4 = ((1 / 2 : ℝ) : ℂ) by norm_num, Gamma_ofReal,
    Real.Gamma_one_half_eq]

theorem gamma_third_cube_div :
    ∃ c : qbar, (c : ℂ) ≠ 0 ∧ Gamma (1 / 3) ^ 3 / π = (c : ℂ) * betaQ (1 / 3) (1 / 3) := by
  obtain ⟨c, hc⟩ := Gamma_rat_reflection (1 / 3)
  push_cast at hc
  rw [show (1 : ℂ) - 1 / 3 = 1 / 3 + 1 / 3 by norm_num] at hc
  have h : 0 < (1 / 3 : ℂ).re := by norm_num
  have hg := Gamma_ne_zero_of_re_pos h
  have hcg : (c : ℂ) ≠ 0 := left_ne_zero_of_mul
    (hc ▸ mul_ne_zero hg (Gamma_ne_zero_of_re_pos (add_pos h h)))
  refine ⟨c, hcg, ?_⟩
  rw [div_eq_iff (by exact_mod_cast Real.pi_ne_zero), mul_right_comm, ← hc, mul_assoc,
    betaQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    ← Gamma_mul_Gamma_eq_betaIntegral h h]
  ring

end OAI.NumberTheory.Transcendence.Exponential
