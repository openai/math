module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Station
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

import OAI.NumberTheory.Transcendence.MumfordTate.L.InstrBound
import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum

/-!
# Instruction algebra

The station command matrices as exact polynomial pullbacks. Evaluation
and intertwining under affine coordinate changes, over commutative rings.
Intertwining includes a rescaling of the writer, implemented by mutating
the script parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open PolyAction
open scoped Matrix Kronecker

variable {T F Sh Sh' ι K L : Type}

/-! ## Affine pull -/

section
variable [CommRing K] [CommRing L] [Fintype F] (d : ℕ)

lemma vecMul_pull (M : Matrix F F K) (v y : F → K) :
    evalVec d y ᵥ* pull d M v = evalVec d (M *ᵥ y + v) := by
  rw [pull, Matrix.vecMul_transpose, affMat_mulVec_evalVec]

lemma pull_mul (M : Matrix F F K) (v : F → K) (N : Matrix F F K) (w : F → K) :
    pull d M v * pull d N w = pull d (N * M) (N *ᵥ v + w) := by
  rw [pull, pull, ← Matrix.transpose_mul, affMat_mul]
  rfl

lemma map_pull (f : K →+* L) (M : Matrix F F K) (v : F → K) :
    (pull d M v).map f = pull d (M.map f) (f ∘ v) := by
  rw [pull, Matrix.transpose_map, map_affMat]
  rfl

variable [DecidableEq F]

@[simp] lemma pull_one : pull d (1 : Matrix F F K) 0 = 1 := by simp [pull]

def pullGL (M : GL F K) (v : F → K) : GL (Mon F d) K where
  val := pull d M.val v
  inv := pull d M⁻¹.val (-(M⁻¹.val *ᵥ v))
  val_inv := by simp [pull_mul]
  inv_val := by simp [Matrix.mulVec_neg, pull_mul]

lemma pullGL_val (M : GL F K) (v : F → K) :
    (pullGL d M v).val = pull d M.val v := rfl

lemma pullGL_inv_val (M : GL F K) (v : F → K) :
    (pullGL d M v)⁻¹.val = pull d M⁻¹.val (-(M⁻¹.val *ᵥ v)) := rfl

lemma map_pullGL (f : K →+* L) (M : GL F K) (v : F → K) :
    Matrix.GeneralLinearGroup.map f (pullGL d M v)
      = pullGL d (Matrix.GeneralLinearGroup.map f M) (f ∘ v) :=
  Units.ext (map_pull d f M.val v)

end

/-! ## Mutation -/

namespace Op

/-- Scale the parameter on a write. -/
def mutate [Mul K] (op : Op T F) (μ a : K) : K :=
  match op with
  | .write .. => μ * a
  | _ => a

variable [CommRing K] [CommRing L] (op : Op T F)

@[simp] lemma mutate_one (a : K) : op.mutate 1 a = a := by
  cases op <;> simp [mutate]

lemma map_mutate (f : K →+* L) (μ a : K) :
    f (op.mutate μ a) = op.mutate (f μ) (f a) := by
  cases op <;> simp [mutate]

lemma mutate_mutate (μ ν a : K) :
    op.mutate μ (op.mutate ν a) = op.mutate (μ * ν) a := by
  cases op <;> simp [mutate, mul_assoc]

end Op

namespace Script

def mutate [Mul K] (sc : Script T F) (μ : K) (a : ℕ → K) : ℕ → K :=
  fun i => (sc.op i).mutate μ (a i)

variable (sc : Script T F)

section
variable [CommRing K] [CommRing L]

@[simp] lemma mutate_one (a : ℕ → K) : sc.mutate 1 a = a :=
  funext fun i => (sc.op i).mutate_one (a i)

lemma map_mutate (f : K →+* L) (μ : K) (a : ℕ → K) :
    f ∘ sc.mutate μ a = sc.mutate (f μ) (f ∘ a) :=
  funext fun i => (sc.op i).map_mutate f μ (a i)

lemma mutate_mutate (μ ν : K) (a : ℕ → K) :
    sc.mutate μ (sc.mutate ν a) = sc.mutate (μ * ν) a :=
  funext fun i => (sc.op i).mutate_mutate μ ν (a i)

end

lemma norm_mutate [SeminormedRing K] (μ : K) (a : ℕ → K) (i : ℕ) :
    ‖sc.mutate μ a i‖ ≤ max 1 ‖μ‖ * ‖a i‖ := by
  unfold mutate Op.mutate
  split
  · exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)

end Script

/-! ## Evaluation rows -/

namespace PM
variable {d : ℕ}

lemma exp_injective : Function.Injective (@exp T F d) := by
  intro i j h
  refine Prod.ext (Mon.ext (Finsupp.ext fun k => ?_)) (Mon.ext (Finsupp.ext fun k => ?_))
  · exact congrArg (fun x => x (Sum.inl k)) h
  · exact congrArg (fun x => x (Sum.inr k)) h

lemma mem_range_exp {m : F ⊕ T ⊕ F →₀ ℕ} (h : m.degree ≤ d) :
    m ∈ Set.range (@exp T F d) := by
  induction m using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [Finsupp.degree_sumElim] at h
    exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩

abbrev row [CommMonoid K] (d : ℕ) (y : F → K) (m : T ⊕ F → K) : PM T F d → K :=
  Compiler.ev₂ Mon.val Mon.val y m

lemma row_apply [CommMonoid K] (y : F → K) (m : T ⊕ F → K) (i : PM T F d) :
    row d y m i = evalVec d y i.1 * evalVec d m i.2 := rfl

variable [Fintype F] [Fintype T]

lemma row_eq [CommMonoid K] (d : ℕ) (y : F → K) (m : T ⊕ F → K) :
    row d y m = fun i => monoEval i.exp (Sum.elim y m) := by
  funext i
  simp [row_apply, evalVec_eq, monoEval_prod, Fintype.prod_sum_type, exp]

variable [CommRing K]
open MvPolynomial

lemma coeff_row_vecMul (A : Matrix (PM T F d) ι K) (i : PM T F d) (j : ι) :
    coeff i.exp ((row d (X ∘ Sum.inl) (X ∘ Sum.inr) ᵥ* A.map C) j) = A i j := by
  classical
  have he : Sum.elim (X ∘ Sum.inl) (X ∘ Sum.inr)
      = X (R := K) (σ := F ⊕ T ⊕ F) := by ext (_|_) <;> rfl
  simp [Matrix.vecMul, dotProduct, coeff_sum, row_eq, he, monoEval_X,
    mul_comm _ (C _), C_mul_monomial, coeff_monomial, exp_injective.eq_iff]

lemma row_ext {A B : Matrix (PM T F d) ι K}
    (h : row d (X ∘ Sum.inl) (X ∘ Sum.inr) ᵥ* A.map C =
      row d (X ∘ Sum.inl) (X ∘ Sum.inr) ᵥ* B.map C) :
    A = B := by
  ext i j
  rw [← coeff_row_vecMul A, h, coeff_row_vecMul]

lemma row_pull [DecidableEq F] [DecidableEq T]
    (d : ℕ) (y : F → K) (m : T ⊕ F → K) (M : Matrix F F K) (v : F → K) :
    row d y m ᵥ* (pull d M v ⊗ₖ 1) = row d (M *ᵥ y + v) m := by
  funext i
  rw [row_apply, ← vecMul_pull]
  simp [Matrix.vecMul, dotProduct, Finset.sum_mul, row_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_right_comm]

end PM

variable [CommRing K] [CommRing L] [Fintype F]

namespace Instr
open MvPolynomial

section
variable (I : Instr F K) (op : Op T F) (a : K)

lemma eval_poly (x : F ⊕ T ⊕ F → K) (i) :
    eval x (I.poly op a i) = I.action₁ op a x i := by
  rw [poly, map_action₁, eval_C, show eval x ∘ X = x by ext; simp,
    show (I.map C).map (eval x) = I by ext <;> simp]

lemma closed {d e : ℕ} (h : 2*d ≤ e) :
    ClosedOn (@PM.exp T F d) (@PM.exp T F e) (I.poly op a) := by
  intro i n hn
  apply PM.mem_range_exp
  apply MvPolynomial.totalDegree_le_iff.mp _ n hn
  exact (totalDegree_monoEval_le (I.degree_poly op a) _).trans
    (by simpa using i.exp_degree_le.trans h)

lemma row_mat [Fintype T] {d e : ℕ} (h : 2*d ≤ e) (y : F → K) (m : T ⊕ F → K) :
    PM.row e y m ᵥ* I.mat op a d e =
      PM.row d (I.action op a y m).1 (I.action op a y m).2 := by
  rw [PM.row_eq, mat, Matrix.vecMul_transpose,
    subMat_mulVec_monoEval PM.exp_injective (I.closed op a h), PM.row_eq]
  simp only [eval_poly]
  rfl

end

/-! ## Affine equivariance -/

variable {I J : Instr F K} {M : Matrix F F K} {v : F → K} {μ : K}

lemma read_affine_iff :
    (∀ y, J.read (M *ᵥ y + v) = I.read y) ↔
    (J.r ᵥ* M = I.r ∧ J.read v = I.b) := by
  classical
  simp only [read, dotProduct_add, Matrix.dotProduct_mulVec, add_assoc]
  constructor
  · intro h
    have h₀ : J.r ⬝ᵥ v + J.b = I.b := by simpa using h 0
    exact ⟨funext fun i => by simpa [h₀] using h (Pi.single i 1), h₀⟩
  · rintro ⟨hr, hb⟩ y
    rw [hr, hb]

lemma read_affine_map (f : K →+* L)
    (hr : ∀ y, J.read (M *ᵥ y + v) = I.read y) :
    ∀ y, (J.map f).read (M.map f *ᵥ y + f ∘ v) = (I.map f).read y := by
  rw [read_affine_iff] at *
  rw [← map_read, hr.2]
  refine ⟨funext fun i => (f.map_vecMul _ _ _).symm.trans ?_, rfl⟩
  rw [hr.1]; rfl

lemma action_affine (op : Op T F) (a : K)
    (hr : ∀ y, J.read (M *ᵥ y + v) = I.read y) (hw : M *ᵥ I.w = μ • J.w)
    (y : F → K) (m : T ⊕ F → K) :
    J.action op (op.mutate μ a) (M *ᵥ y + v) m =
      (M *ᵥ (I.action op a y m).1 + v, (I.action op a y m).2) := by
  cases op with
  | read => simp only [action, Compiler.Cmd.act, Op.mutate, hr]
  | shift | scale => rfl
  | write j _ =>
    refine Prod.ext ?_ rfl
    change M *ᵥ y + v + (μ * a * m j) • J.w =
      M *ᵥ (y + (a * m j) • I.w) + v
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hw, smul_smul, mul_comm _ μ,
      ← mul_assoc, add_right_comm]

variable [Fintype T] [DecidableEq F] [DecidableEq T]

lemma equivariant_mutate (op : Op T F) (a : K) {d e : ℕ} (h : 2*d ≤ e)
    (hr : ∀ y, J.read (M *ᵥ y + v) = I.read y) (hw : M *ᵥ I.w = μ • J.w) :
    (pull e M v ⊗ₖ 1) * J.mat op (op.mutate μ a) d e =
      I.mat op a d e * (pull d M v ⊗ₖ 1) := by
  apply PM.row_ext
  rw [Matrix.map_mul, Matrix.map_mul, map_mat, map_mat, map_tensor, map_tensor]
  rw [map_pull, map_pull, Matrix.map_one _ (map_zero C) (map_one C),
    Matrix.map_one _ (map_zero C) (map_one C), Op.map_mutate,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    PM.row_pull, row_mat _ _ _ h, row_mat _ _ _ h, PM.row_pull,
    action_affine _ _ (read_affine_map C hr)]
  · funext i
    refine (C.map_mulVec M I.w i).symm.trans ?_
    simp [hw]

lemma equivariant (op : Op T F) (a : K) {d e : ℕ} (h : 2*d ≤ e)
    (hr : ∀ y, J.read (M *ᵥ y + v) = I.read y) (hw : M *ᵥ I.w = J.w) :
    (pull e M v ⊗ₖ 1) * J.mat op a d e =
      I.mat op a d e * (pull d M v ⊗ₖ 1) := by
  simpa only [Op.mutate_one] using equivariant_mutate op a h hr (μ := 1) (by simpa)

end Instr

/-- Read formula assembled with the de Rham parameter. -/
lemma Station.read_instr [Fintype T] (s : Station T F Sh ι K)
    (z : T → K) (r : ι) (y : F → K) :
    (s.instr z r).read y = s.rd ⬝ᵥ Sum.elim y z + s.lbl r := by
  simp [Station.instr, Instr.read, dotProduct, Fintype.sum_sum_type, add_assoc]

namespace Station

variable [Fintype T] [DecidableEq F] [DecidableEq T] [Fintype ι]
  [Fintype Sh] [Fintype Sh']
  (s : Station T F Sh ι K) (t : Station T F Sh' ι K) (z z' : T → K)

lemma mat_intertwine (op : Op T F) (a : K) {d e : ℕ} (h : 2*d ≤ e)
    (M : Matrix F F K) (v : F → K) (μ : K) (W : Matrix Sh Sh' K)
    (hD : ∀ r, W * t.D r = s.D r * W)
    (hr : ∀ r y, (t.instr z' r).read (M *ᵥ y + v) = (s.instr z r).read y)
    (hw : M *ᵥ s.wd = μ • t.wd) :
    (W ⊗ₖ (pull e M v ⊗ₖ 1)) * t.mat z' op (op.mutate μ a) d e =
      s.mat z op a d e * (W ⊗ₖ (pull d M v ⊗ₖ 1)) := by
  rw [mat, mat, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hD, Instr.equivariant_mutate op a h (hr r) hw]

lemma steps_intertwine (sc : Script T F) (a : ℕ → K) (d i : ℕ)
    (M : Matrix F F K) (v : F → K) (μ : K) (W : Matrix Sh Sh' K)
    (hD : ∀ r, W * t.D r = s.D r * W)
    (hr : ∀ r y, (t.instr z' r).read (M *ᵥ y + v) = (s.instr z r).read y)
    (hw : M *ᵥ s.wd = μ • t.wd) :
    ((W ⊗ₖ pull (width d (i+1)) M v) ⊗ₖ 1) * t.steps z' sc (sc.mutate μ a) d i =
      s.steps z sc a d i * ((W ⊗ₖ pull (width d i) M v) ⊗ₖ 1) := by
  rw [← layout_tensor, ← layout_tensor, steps, steps, ← layout_mul, ← layout_mul]
  exact congrArg layout
    (mat_intertwine s t z z' (sc.op i) (a i) (width_succ d i).ge M v μ W hD hr hw)

end Station

end OAI.NumberTheory.Transcendence.MumfordTate.L
