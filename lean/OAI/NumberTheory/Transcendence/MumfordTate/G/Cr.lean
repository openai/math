module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Crystalline Frobenius: compatibility with morphisms

`X.crBetti φ p ι` is in the system group if `φ.over` fixes the base
field; these operators are functorial.

Also compatibility of `X.cr` with tensor operations, and behavior
under base extension when the relative Frobenius fixes the matrices.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Arith.Local Groups Matrix MumfordTate

variable {K L : IntermediateField ℚ ℂ}

lemma MumfordTate.Phi.over_eq_pow (φ : Phi) [NumberField K] [NumberField L]
    (h : K ≤ L) (p ι) :
    φ.over L p ι = φ.over K p ι ^ (resDeg L ι / resDeg K ι) := by
  rw [over, over, ← pow_mul, Nat.mul_div_cancel' (resDeg_dvd ι h)]

namespace Groups.RSys

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : Sys K n) (Y : Sys K m) (t : Sys K Unit)
variable (φ : Phi) (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p)

lemma cr_mul_twist_pp :
    X.cr φ p ι * twist (φ.over K p ι) (X.pp p ι) = X.pp p ι := by
  rw [cr, twist_inv, inv_mul_cancel_right]

lemma cr_mul_P : X.cr φ p ι * X.P = X.P * X.crBetti φ p ι := by
  rw [crBetti, mul_assoc, mul_inv_cancel_left]

lemma crBetti_eq :
    X.crBetti φ p ι = X.T (.pad p ι) * twist (φ.over K p ι) (X.T (.pad p ι))⁻¹ *
      (X.jump (φ.over K p ι))⁻¹ := by
  simp [crBetti, cr, pp, jump, mul_assoc]

lemma crBetti_mem_group (h : Fixes (φ.over K p ι) K) :
    X.crBetti φ p ι ∈ X.group := by
  rw [crBetti_eq]
  exact X.group.mul_mem
    (X.group.mul_mem (X.T_mem_group _) (X.definedOver_group _ (.rat _)
      (X.group.inv_mem (X.T_mem_group _))))
    (X.group.inv_mem (X.jump_mem_group h))

variable {X Y} in
lemma IsHom.cr_comm {f : Matrix m n ℂ} (hf : X.IsHom Y f)
    (h : Fixes (φ.over K p ι) K) :
    X.dR Y f * (X.cr φ p ι).val = (Y.cr φ p ι).val * X.dR Y f := by
  have ht := congrArg (twist (φ.over K p ι)) (msq_inv (hf.pp_comm p ι))
  rw [twist_matrix_mul, twist_matrix_mul, hf.rat_dR _ h, hf.rat _ (.rat _)] at ht
  exact msq_mul (hf.pp_comm p ι) ht

variable {X Y} in
lemma IsHom.crBetti_comm {f : Matrix m n ℂ} (hf : X.IsHom Y f)
    (h : Fixes (φ.over K p ι) K) :
    f * (X.crBetti φ p ι).val = (Y.crBetti φ p ι).val * f := by
  have e : X.dR Y f * X.P.val = Y.P.val * f := gl_inv_mul_cancel_right ..
  exact msq_mul (msq_mul (msq_inv e) (hf.cr_comm φ p ι h)) e

lemma cr_mulVec_of_rational_pp {v : n → ℂ} (hv : IsRationalPoint ℚ v)
    (h : Fixes (φ.over K p ι) K) (hq : IsRationalPoint K ((X.pp p ι).val *ᵥ v)) :
    (X.cr φ p ι).val *ᵥ ((X.pp p ι).val *ᵥ v) = (X.pp p ι).val *ᵥ v := by
  have he := hq _ h
  rw [twist_matrix_mulVec, hv _ (.rat _)] at he
  change (twist (φ.over K p ι) (X.pp p ι)).val *ᵥ v = _ at he
  conv_lhs => rw [← he]
  rw [mulVec_mulVec, ← Units.val_mul, cr_mul_twist_pp]

lemma crBetti_fixed_of_comparison {v : n → ℂ} (hv : IsRationalPoint ℚ v)
    (h : Fixes (φ.over K p ι) K) (hq : IsRationalPoint K (X.P.val *ᵥ v))
    (he : (X.pp p ι).val *ᵥ v = X.P.val *ᵥ v) :
    (X.crBetti φ p ι).val *ᵥ v = v := by
  apply (minj_gl X.P)
  rw [mulVec_mulVec, ← Units.val_mul, ← cr_mul_P, Units.val_mul, ← mulVec_mulVec, ← he]
  exact X.cr_mulVec_of_rational_pp φ p ι hv h (he.symm ▸ hq)

/-! ## Tensor operations -/

@[simp] lemma trivialSys_cr :
    (trivialSys K (RI K) n).cr φ p ι = 1 := by
  simp [cr]

@[simp] lemma unit_cr :
    (unit K (RI K)).cr φ p ι = 1 := by
  simp [cr]

@[simp] lemma sum_cr :
    (X.sum Y).cr φ p ι = glSum (X.cr φ p ι, Y.cr φ p ι) := by
  unfold cr
  rw [sum_pp, twist_inv, twist_glSum, ← map_inv, ← map_mul, twist_inv, twist_inv]
  rfl

@[simp] lemma tens_cr :
    (X.tens Y).cr φ p ι = glTens (X.cr φ p ι, Y.cr φ p ι) := by
  unfold cr
  rw [tens_pp, twist_inv, twist_glTens, ← map_inv, ← map_mul, twist_inv, twist_inv]
  rfl

@[simp] lemma dual_cr :
    X.dual.cr φ p ι = glDual (X.cr φ p ι) := by
  unfold cr
  rw [dual_pp, twist_inv, twist_glDual, ← map_inv, ← map_mul, twist_inv]

@[simp] lemma eval_cr (e : TensorExpr) :
    (X.eval e).cr φ p ι = e.eval (X.cr φ p ι) := by
  unfold cr
  rw [eval_pp, twist_inv, TensorExpr.twist_eval, ← map_inv, ← map_mul, twist_inv]

@[simp] lemma reindex_cr (e : n ≃ m) :
    (X.reindex e).cr φ p ι = glReindex e (X.cr φ p ι) := by
  unfold cr
  rw [reindex_pp, twist_inv, twist_glReindex, ← map_inv, ← map_mul, twist_inv]

@[simp] lemma lineTwist_cr :
    (X.lineTwist t).cr φ p ι = gl1 (t.cr φ p ι) • X.cr φ p ι := by
  rw [cr, cr, cr, lineTwist_pp, gl_smul_inv, twist_smul_gl, gl_smul_mul_smul,
    twist_inv, twist_gl1, map_mul, twist_inv, twist_inv, map_inv]

@[simp] lemma linePow_cr (a : ℤ) :
    (t.linePow a).cr φ p ι = t.cr φ p ι ^ a := by
  apply gl1.injective
  simp [cr, mul_zpow]

@[simp] lemma tateTwist_cr (a : ℤ) :
    (X.tateTwist t a).cr φ p ι = (gl1 (t.cr φ p ι) ^ a) • X.cr φ p ι := by
  simp [tateTwist]

@[simp] lemma trivialSys_crBetti :
    (trivialSys K (RI K) n).crBetti φ p ι = 1 := by
  simp [crBetti]

@[simp] lemma unit_crBetti :
    (unit K (RI K)).crBetti φ p ι = 1 := by
  simp [crBetti]

@[simp] lemma sum_crBetti :
    (X.sum Y).crBetti φ p ι = glSum (X.crBetti φ p ι, Y.crBetti φ p ι) := by
  unfold crBetti
  rw [sum_P, sum_cr, ← map_inv, ← map_mul, ← map_mul]
  rfl

@[simp] lemma tens_crBetti :
    (X.tens Y).crBetti φ p ι = glTens (X.crBetti φ p ι, Y.crBetti φ p ι) := by
  unfold crBetti
  rw [tens_P, tens_cr, ← map_inv, ← map_mul, ← map_mul]
  rfl

@[simp] lemma dual_crBetti :
    X.dual.crBetti φ p ι = glDual (X.crBetti φ p ι) := by
  unfold crBetti
  rw [dual_P, dual_cr, ← map_inv, ← map_mul, ← map_mul]

@[simp] lemma eval_crBetti (e : TensorExpr) :
    (X.eval e).crBetti φ p ι = e.eval (X.crBetti φ p ι) := by
  unfold crBetti
  rw [eval_P, eval_cr, ← map_inv, ← map_mul, ← map_mul]

@[simp] lemma reindex_crBetti (e : n ≃ m) :
    (X.reindex e).crBetti φ p ι = glReindex e (X.crBetti φ p ι) := by
  unfold crBetti
  rw [reindex_P, reindex_cr, ← map_inv, ← map_mul, ← map_mul]

@[simp] lemma lineTwist_crBetti :
    (X.lineTwist t).crBetti φ p ι = gl1 (t.crBetti φ p ι) • X.crBetti φ p ι := by
  rw [crBetti, crBetti, crBetti, lineTwist_P, lineTwist_cr, gl_smul_inv,
    gl_smul_mul_smul, gl_smul_mul_smul, map_mul, map_mul, map_inv]

@[simp] lemma linePow_crBetti (a : ℤ) :
    (t.linePow a).crBetti φ p ι = t.crBetti φ p ι ^ a := by
  apply gl1.injective
  simp [crBetti]

@[simp] lemma tateTwist_crBetti (a : ℤ) :
    (X.tateTwist t a).crBetti φ p ι = (gl1 (t.crBetti φ p ι) ^ a) • X.crBetti φ p ι := by
  simp [tateTwist]

lemma crBetti_eq_cr :
    t.crBetti φ p ι = t.cr φ p ι := by
  rw [crBetti, gl_unit_comm _ (t.cr ..), inv_mul_cancel_right]

lemma changeFrames_cr {b : GL n ℂ} (hb : IsRationalPoint ℚ b) (d : GL n ℂ) :
    (X.changeFrames b d).cr φ p ι =
      d * X.cr φ p ι * (twist (φ.over K p ι) d)⁻¹ := by
  simp only [cr, changeFrames_pp, _root_.mul_inv_rev, twist_mul, twist_inv, hb _ (.rat _),
    inv_inv, mul_assoc, inv_mul_cancel_left]

lemma changeFrames_crBetti {b d : GL n ℂ} (hb : IsRationalPoint ℚ b)
    (hd : IsRationalPoint K d) (h : Fixes (φ.over K p ι) K) :
    (X.changeFrames b d).crBetti φ p ι =
      b * X.crBetti φ p ι * b⁻¹ := by
  rw [crBetti, crBetti, changeFrames_P, X.changeFrames_cr φ p ι hb, hd _ h]
  simp [_root_.mul_inv_rev, mul_assoc]

/-! ## Base change -/

lemma cr_pow_mul_twist_pp
    (hfix : twist (φ.over K p ι) (X.cr φ p ι) = X.cr φ p ι) (a : ℕ) :
    X.cr φ p ι ^ a * twist (φ.over K p ι ^ a) (X.pp p ι) = X.pp p ι := by
  induction a with
  | zero => rw [pow_zero, pow_zero, one_twist, one_mul]
  | succ a ih =>
    rw [pow_succ, pow_succ, mul_assoc, mul_twist]
    apply Eq.trans _ ih
    congr 1
    simpa only [twist_mul, pow_twist_of_fixed hfix] using
      congrArg (twist (φ.over K p ι ^ a)) (X.cr_mul_twist_pp φ p ι)

variable [NumberField K] [NumberField L]

lemma base_cr (h : K ≤ L)
    (hfix : twist (φ.over K p ι) (X.cr φ p ι) = X.cr φ p ι) :
    (X.base h).cr φ p ι = X.cr φ p ι ^ (resDeg L ι / resDeg K ι) := by
  rw [cr, base_pp, φ.over_eq_pow h, twist_inv, mul_inv_eq_iff_eq_mul]
  exact (X.cr_pow_mul_twist_pp φ p ι hfix _).symm

lemma base_crBetti (h : K ≤ L)
    (hfix : twist (φ.over K p ι) (X.cr φ p ι) = X.cr φ p ι) :
    (X.base h).crBetti φ p ι = X.crBetti φ p ι ^ (resDeg L ι / resDeg K ι) := by
  rw [crBetti, crBetti, base_P, base_cr _ _ _ _ _ hfix]
  exact map_pow (MulAut.conj X.P⁻¹) _ _

variable {X t φ}

lemma CrFixed.base (hX : X.CrFixed φ) (h : K ≤ L) :
    (X.base h).CrFixed φ := by
  refine hX.mono fun p hp ι => ?_
  rw [φ.over_eq_pow h, base_cr _ _ _ _ _ (hp ι), twist_pow, pow_twist_of_fixed (hp ι)]

omit [NumberField K] in
lemma CrTate.crFixed (ht : t.CrTate φ) : t.CrFixed φ := by
  refine ht.mono fun p hp ι => ?_
  ext ⟨⟩ ⟨⟩
  change φ.over K p ι ((t.cr φ p ι).val () ()) = (t.cr φ p ι).val () ()
  rw [hp, map_inv₀, map_natCast]

lemma CrTate.base (ht : t.CrTate φ) (h : K ≤ L) :
    (t.base h).CrTate φ := by
  refine (ht.and ht.crFixed).mono fun p hp ι => ?_
  rw [base_cr _ _ _ _ _ (hp.2 ι), ← gl1_val, map_pow, Units.val_pow_eq_pow_val, gl1_val,
    hp.1, resCard_eq_pow_div ι h, Nat.cast_pow, inv_pow]

omit [NumberField K] [NumberField L] in
lemma EtTate.base (ht : t.EtTate) (h : K ≤ L) :
    (t.base h).EtTate := by
  intro ℓ σ
  rw [base_rho, ht]
  rfl

end Groups.RSys
end OAI.NumberTheory.Transcendence
