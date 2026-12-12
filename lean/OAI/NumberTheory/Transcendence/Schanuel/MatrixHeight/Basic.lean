module

public import OAI.Analysis.TensorNorm
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula

/-! # Matrix polynomial heights

Hilbert operator norm on archimedean evaluation, entry max at finite places.
Gauss norm on polynomials, in both cases encoded by evaluation on unit disk
(coefficient bounds follow separately).
-/

@[expose] public noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Polynomial
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight

open Places

variable {ι κ ν ρ : Type*}

section
variable (σ : Arch) (z : ℂ)

/-- Run the matrix polynomial at `z` after coefficientwise change of archimedean place. -/
def run (A : Matrix ι κ ℂ[X]) : Matrix ι κ ℂ :=
  A.map (eval₂RingHom σ.toAlgHom.toRingHom z)

lemma run_zero : run σ z (0 : Matrix ι κ ℂ[X]) = 0 :=
  Matrix.map_zero _ (map_zero _)
lemma run_one [DecidableEq ι] : run σ z (1 : Matrix ι ι ℂ[X]) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

variable (A B : Matrix ι κ ℂ[X])

lemma run_add : run σ z (A+B) = run σ z A + run σ z B :=
  Matrix.map_add _ (map_add _) _ _
lemma run_sub : run σ z (A-B) = run σ z A - run σ z B :=
  Matrix.map_sub _ (map_sub _) _ _
lemma run_neg : run σ z (-A) = -run σ z A :=
  Matrix.map_neg _ (map_neg _) _
lemma run_sum {j : Type*} (s : Finset j) (f : j → Matrix ι κ ℂ[X]) :
    run σ z (∑ i ∈ s, f i) = ∑ i ∈ s, run σ z (f i) := by
  ext; simp only [run, Matrix.sum_apply, Matrix.map_apply, map_sum]

lemma run_mul [Fintype κ] (B : Matrix κ ν ℂ[X]) :
    run σ z (A * B) = run σ z A * run σ z B :=
  Matrix.map_mul
lemma run_smul (r : ℂ[X]) :
    run σ z (r • A) = eval₂ σ.toAlgHom.toRingHom z r • run σ z A := by
  ext i j; exact map_mul (eval₂RingHom _ _) _ _
lemma run_kronecker (B : Matrix ν ρ ℂ[X]) :
    run σ z (A ⊗ₖ B) = run σ z A ⊗ₖ run σ z B := by
  ext i j; exact map_mul (eval₂RingHom _ _) _ _
lemma run_submatrix (f : ν → ι) (g : ρ → κ) :
    run σ z (A.submatrix f g) = (run σ z A).submatrix f g := rfl

lemma run_at_apply :
    run σ (σ z) A = (A.map (eval z)).map σ := by
  ext i j; exact eval₂_at_apply σ.toAlgHom.toRingHom z

lemma run_map_C (T : Matrix ι κ ℂ) :
    run σ z (T.map C) = T.map σ := by
  ext; simp [run]
end

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ν] [Fintype ρ] [DecidableEq ρ]

def LocalBound (v : Place) (b : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  match v with
  | .arch σ => ‖A.map σ‖ ≤ Real.exp b
  | .fin w => ∀ i j, w.abv (A i j) ≤ Real.exp b

def MeanMajorant (μ : Law) (b : ℝ) (P : Place → ℝ → Prop) : Prop :=
  ∃ B, Light B ∧ (∀ v, 0 ≤ B v) ∧ μ.mean B ≤ b ∧ ∀ v, P v (B v)

def MeanBound (μ : Law) (b : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  MeanMajorant μ b (fun v c => LocalBound v c A)

structure LocalPolyBound (v : Place) (d : ℕ) (b : ℝ) (A : Matrix ι κ ℂ[X]) : Prop where
  degree : ∀ i j, (A i j).natDegree ≤ d
  eval : ∀ z, v.abv z ≤ 1 → LocalBound v b (A.map (eval z))

def MeanPolyBound (μ : Law) (d : ℕ) (b : ℝ) (A : Matrix ι κ ℂ[X]) : Prop :=
  MeanMajorant μ b (fun v c => LocalPolyBound v d c A)

variable {μ : Law} {v : Place} {b c : ℝ} {d e : ℕ}

namespace LocalBound
variable {A B : Matrix ι κ ℂ}

lemma arch {σ} (h : LocalBound (.arch σ) b A) : ‖A.map σ‖ ≤ Real.exp b := h

lemma entry (h : LocalBound v b A) (i j) : v.abv (A i j) ≤ Real.exp b := by
  cases v with
  | arch σ => exact (Matrix.norm_entry_le_l2_opNorm (A.map σ) i j).trans h
  | fin w => exact h i j

lemma mono (h : LocalBound v b A) (le : b ≤ c) : LocalBound v c A := by
  cases v
  · exact h.arch.trans (Real.exp_le_exp.mpr le)
  · exact fun i j => (h i j).trans (Real.exp_le_exp.mpr le)

lemma zero : LocalBound v b (0 : Matrix ι κ ℂ) := by
  cases v
  · rw [LocalBound, Matrix.map_zero _ (map_zero _), norm_zero]; positivity
  · intro i j; simp [Real.exp_nonneg]

lemma one : LocalBound v 0 (1 : Matrix κ κ ℂ) := by
  cases v
  · rw [LocalBound, Matrix.map_one _ (map_zero _) (map_one _), Real.exp_zero]
    exact Matrix.l2_opNorm_one_le
  · intro i j; by_cases h : i = j <;> simp [Matrix.one_apply,h]

lemma neg (h : LocalBound v b A) : LocalBound v b (-A) := by
  cases v
  · rw [LocalBound, Matrix.map_neg _ (map_neg _), norm_neg]
    exact h
  · intro i j; simpa using h i j

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : LocalBound v b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    LocalBound v b (A.submatrix f g) := by
  cases v with
  | arch σ => exact (Matrix.l2_opNorm_submatrix_le hf hg (A.map σ)).trans h
  | fin w => exact fun _ _ => h _ _

lemma smul {r : ℂ} (h : LocalBound v b A) (hr : v.abv r ≤ Real.exp c) :
    LocalBound v (c + b) (r • A) := by
  cases v with
  | arch σ =>
    have e : (r • A).map σ = σ r • A.map σ := by ext; exact map_mul σ _ _
    rw [LocalBound, e, norm_smul, Real.exp_add]
    exact mul_le_mul hr h (norm_nonneg _) (Real.exp_nonneg _)
  | fin w =>
    intro i j; rw [Matrix.smul_apply, smul_eq_mul, map_mul, Real.exp_add]
    exact mul_le_mul hr (h i j) (w.abv.nonneg _) (Real.exp_nonneg _)

private lemma finSum {α : Type*} {s : Finset α} {f : α → ℂ}
    (w : FinitePlace) (h : ∀ i ∈ s, w.abv (f i) ≤ Real.exp b) :
    w.abv (∑ i ∈ s, f i) ≤ Real.exp b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.exp_nonneg]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.nonarch ..).trans (max_le (h i (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma sum {α : Type*} {s : Finset α} {f : α → Matrix ι κ ℂ}
    (h : ∀ i ∈ s, LocalBound v b (f i)) :
    LocalBound v (Real.log s.card * v.a + b) (∑ i ∈ s, f i) := by
  cases v with
  | arch σ =>
    have e : (∑ i ∈ s, f i).map σ = ∑ i ∈ s, (f i).map σ := by
      ext; simp [Matrix.sum_apply]
    rw [LocalBound, e, Place.a_arch, mul_one, Real.exp_add]
    simpa using (norm_sum_le_of_le s fun i hi => (h i hi).arch).trans
      (by simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_nonneg b))
  | fin w =>
    rw [Place.a_fin, mul_zero, zero_add]
    intro i j; rw [Matrix.sum_apply]; exact finSum w fun k hk => h k hk i j

lemma add (h : LocalBound v b A) (k : LocalBound v b B) : LocalBound v (v.a + b) (A+B) := by
  cases v with
  | arch σ =>
    rw [LocalBound, Matrix.map_add _ (map_add _), Place.a_arch, Real.exp_add]
    exact (norm_add_le ..).trans ((add_le_add h.arch k.arch).trans
      (by rw [← two_mul]; gcongr; linarith [Real.add_one_le_exp 1]))
  | fin w =>
    rw [Place.a_fin, zero_add]
    exact fun i j => (w.nonarch ..).trans (max_le (h i j) (k i j))

lemma sub (h : LocalBound v b A) (k : LocalBound v b B) : LocalBound v (v.a + b) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {B : Matrix κ ρ ℂ} (h : LocalBound v b A) (k : LocalBound v c B) :
    LocalBound v (b+c) (A * B) := by
  cases v with
  | arch σ =>
    rw [LocalBound, Matrix.map_mul, Real.exp_add]
    exact (Matrix.l2_opNorm_mul ..).trans
      (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
  | fin w =>
    intro i j
    rw [Matrix.mul_apply]
    apply finSum
    intro l _
    rw [map_mul, Real.exp_add]
    exact mul_le_mul (h i l) (k l j) (w.abv.nonneg _) (Real.exp_nonneg _)

lemma kronecker {B : Matrix ν ρ ℂ} (h : LocalBound v b A) (k : LocalBound v c B) :
    LocalBound v (b+c) (A ⊗ₖ B) := by
  cases v with
  | arch σ =>
    have e : (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ := by ext; exact map_mul σ _ _
    rw [LocalBound, e, Matrix.l2_opNorm_kronecker, Real.exp_add]
    exact mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _)
  | fin w =>
    intro i j
    rw [Matrix.kroneckerMap_apply, map_mul, Real.exp_add]
    exact mul_le_mul (h ..) (k ..) (w.abv.nonneg _) (Real.exp_nonneg _)

end LocalBound

lemma LocalBound.map_C {A : Matrix ι κ ℂ} (h : LocalBound v b A) :
    LocalPolyBound v 0 b (A.map C) where
  degree _ _ := by simp
  eval z _ := by
    rwa [show (A.map C).map (eval z) = A from by ext; simp]

namespace LocalPolyBound
variable {A B : Matrix ι κ ℂ[X]}

lemma arch {σ} (h : LocalPolyBound (.arch σ) d b A)
    (z) (hz : ‖z‖ ≤ 1) : ‖run σ z A‖ ≤ Real.exp b := by
  obtain ⟨x,rfl⟩ := σ.surjective z
  rw [run_at_apply]
  exact h.eval x hz

lemma mono (h : LocalPolyBound v d b A) (de : d ≤ e) (bc : b ≤ c) :
    LocalPolyBound v e c A :=
  ⟨fun i j => (h.degree i j).trans de, fun z hz => (h.eval z hz).mono bc⟩

lemma zero : LocalPolyBound v d b (0 : Matrix ι κ ℂ[X]) := by
  simpa only [Matrix.map_zero _ (map_zero C)] using
    (LocalBound.zero (ι := ι) (κ := κ) (v := v) (b := b)).map_C.mono (Nat.zero_le d) le_rfl

lemma one : LocalPolyBound v 0 0 (1 : Matrix κ κ ℂ[X]) := by
  simpa only [Matrix.map_one _ (map_zero C) (map_one C)] using
    (LocalBound.one (κ := κ) (v := v)).map_C

lemma neg (h : LocalPolyBound v d b A) : LocalPolyBound v d b (-A) where
  degree i j := by simpa using h.degree i j
  eval z hz := by rw [Matrix.map_neg (Polynomial.eval z) (fun _ => eval_neg ..)]; exact (h.eval z hz).neg

lemma add (h : LocalPolyBound v d b A) (k : LocalPolyBound v d b B) :
    LocalPolyBound v d (v.a + b) (A+B) where
  degree i j := natDegree_add_le_of_degree_le (h.degree i j) (k.degree i j)
  eval z hz := by
    rw [Matrix.map_add (Polynomial.eval z) (fun _ _ => eval_add)]
    exact (h.eval z hz).add (k.eval z hz)

lemma sub (h : LocalPolyBound v d b A) (k : LocalPolyBound v d b B) :
    LocalPolyBound v d (v.a + b) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : LocalPolyBound v d b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    LocalPolyBound v d b (A.submatrix f g) where
  degree _ _ := h.degree _ _
  eval z hz := (h.eval z hz).submatrix hf hg

lemma smul {r : ℂ[X]} (h : LocalPolyBound v d b A) (hd : r.natDegree ≤ e)
    (hr : ∀ z, v.abv z ≤ 1 → v.abv (r.eval z) ≤ Real.exp c) :
    LocalPolyBound v (e+d) (c+b) (r • A) where
  degree i j := natDegree_mul_le.trans (Nat.add_le_add hd (h.degree i j))
  eval z hz := by
    rw [show (r • A).map (Polynomial.eval z) = r.eval z • A.map (Polynomial.eval z) from by
      ext; simp]
    exact (h.eval z hz).smul (hr z hz)

lemma mul {B : Matrix κ ρ ℂ[X]} (h : LocalPolyBound v d b A)
    (k : LocalPolyBound v e c B) : LocalPolyBound v (d+e) (b+c) (A * B) where
  degree i j := by
    rw [Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_mul_le.trans
      (Nat.add_le_add (h.degree i l) (k.degree l j))
  eval z hz := by
    change LocalBound _ _ ((A * B).map (evalRingHom z))
    rw [Matrix.map_mul]
    exact (h.eval z hz).mul (k.eval z hz)

lemma kronecker {B : Matrix ν ρ ℂ[X]} (h : LocalPolyBound v d b A)
    (k : LocalPolyBound v e c B) : LocalPolyBound v (d+e) (b+c) (A ⊗ₖ B) where
  degree i j := natDegree_mul_le.trans
    (Nat.add_le_add (h.degree _ _) (k.degree _ _))
  eval z hz := by
    rw [show (A ⊗ₖ B).map (Polynomial.eval z) =
      A.map (Polynomial.eval z) ⊗ₖ B.map (Polynomial.eval z) from by ext; exact eval_mul]
    exact (h.eval z hz).kronecker (k.eval z hz)

end LocalPolyBound

namespace MeanMajorant
variable {P Q R : Place → ℝ → Prop}

lemma nonneg (h : MeanMajorant μ b P) : 0 ≤ b :=
  let ⟨_, l, n, eb, _⟩ := h
  (μ.nonneg l n).trans eb

lemma mono (h : MeanMajorant μ b P) (bc : b ≤ c) : MeanMajorant μ c P :=
  let ⟨_, l, n, eb, p⟩ := h
  ⟨_, l, n, eb.trans bc, p⟩

lemma imp (h : MeanMajorant μ b P) (pq : ∀ v x, P v x → Q v x) : MeanMajorant μ b Q :=
  let ⟨_, l, n, eb, p⟩ := h
  ⟨_, l, n, eb, fun v => pq v _ (p v)⟩

lemma zero (h : ∀ v, P v 0) : MeanMajorant μ 0 P :=
  ⟨_, .zero, fun _ => le_rfl, (mean_zero _).le, h⟩

lemma add (h : MeanMajorant μ b P) (k : MeanMajorant μ c Q)
    (r : ∀ v x y, P v x → Q v y → R v (x+y)) : MeanMajorant μ (b+c) R :=
  let ⟨_, l, n, e, p⟩ := h
  let ⟨_, l', n', e', q⟩ := k
  ⟨_, l.add l', fun v => add_nonneg (n v) (n' v),
    (mean_add ..).le.trans (add_le_add e e'), fun v => r v _ _ (p v) (q v)⟩

lemma plus (h : MeanMajorant μ b P) (k : MeanMajorant μ c Q)
    (r : ∀ v x y, P v x → Q v y → x ≤ x+y → y ≤ x+y → R v (v.a+(x+y))) :
    MeanMajorant μ (1+(b+c)) R :=
  let ⟨_, l, n, e, p⟩ := h
  let ⟨_, l', n', e', q⟩ := k
  ⟨_, LogBoundedOn.a.add (l.add l'), fun v => add_nonneg v.a_nonneg (add_nonneg (n v) (n' v)),
    by rw [mean_add, mean_add]; exact add_le_add μ.mean_a.le (add_le_add e e'), fun v => r v _ _ (p v) (q v)
      (le_add_of_nonneg_right (n' v)) (le_add_of_nonneg_left (n v))⟩

end MeanMajorant

lemma LocalBound.permMatrix (e : Equiv.Perm κ) :
    LocalBound v 0 (e.permMatrix ℂ) := by
  rw [show e.permMatrix ℂ = (1 : Matrix κ κ ℂ).submatrix e id from by
    ext i j; by_cases h : e i = j <;> simp [Equiv.Perm.permMatrix, Matrix.one_apply, h]]
  exact LocalBound.one.submatrix e.injective Function.injective_id

namespace MeanBound
variable {A B : Matrix ι κ ℂ}

lemma nonneg (h : MeanBound μ b A) : 0 ≤ b := MeanMajorant.nonneg h

lemma mono (h : MeanBound μ b A) (bc : b ≤ c) :
    MeanBound μ c A :=
  MeanMajorant.mono h bc

lemma zero : MeanBound μ 0 (0 : Matrix ι κ ℂ) :=
  MeanMajorant.zero fun _ => LocalBound.zero

lemma one : MeanBound μ 0 (1 : Matrix κ κ ℂ) :=
  MeanMajorant.zero fun _ => LocalBound.one

lemma permMatrix (e : Equiv.Perm κ) : MeanBound μ 0 (e.permMatrix ℂ) :=
  MeanMajorant.zero fun _ => LocalBound.permMatrix _

lemma neg (h : MeanBound μ b A) : MeanBound μ b (-A) :=
  MeanMajorant.imp h fun _ _ p => p.neg

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : MeanBound μ b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    MeanBound μ b (A.submatrix f g) :=
  MeanMajorant.imp h fun _ _ p => p.submatrix hf hg

lemma add (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (1+(b+c)) (A+B) :=
  MeanMajorant.plus h k fun _ _ _ p q hp hq => (p.mono hp).add (q.mono hq)

lemma sub (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (1+(b+c)) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {B : Matrix κ ρ ℂ} (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (b+c) (A * B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.mul q

lemma kronecker {B : Matrix ν ρ ℂ} (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (b+c) (A ⊗ₖ B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.kronecker q

end MeanBound

lemma LocalPolyBound.permMatrix (e : Equiv.Perm κ) :
    LocalPolyBound v 0 0 (e.permMatrix ℂ[X]) := by
  rw [show e.permMatrix ℂ[X] = (1 : Matrix κ κ ℂ[X]).submatrix e id from by
    ext i j; by_cases h : e i = j <;> simp [Equiv.Perm.permMatrix, Matrix.one_apply, h]]
  exact LocalPolyBound.one.submatrix e.injective Function.injective_id

namespace MeanPolyBound
variable {A B : Matrix ι κ ℂ[X]}

lemma nonneg (h : MeanPolyBound μ d b A) : 0 ≤ b := MeanMajorant.nonneg h

lemma mono (h : MeanPolyBound μ d b A) (de : d ≤ e) (bc : b ≤ c) :
    MeanPolyBound μ e c A :=
  MeanMajorant.mono (MeanMajorant.imp h (fun _ _ p => p.mono de le_rfl)) bc

lemma zero : MeanPolyBound μ d 0 (0 : Matrix ι κ ℂ[X]) :=
  MeanMajorant.zero fun _ => LocalPolyBound.zero

lemma one : MeanPolyBound μ 0 0 (1 : Matrix κ κ ℂ[X]) :=
  MeanMajorant.zero fun _ => LocalPolyBound.one

lemma permMatrix (e : Equiv.Perm κ) : MeanPolyBound μ 0 0 (e.permMatrix ℂ[X]) :=
  MeanMajorant.zero fun _ => LocalPolyBound.permMatrix _

lemma neg (h : MeanPolyBound μ d b A) : MeanPolyBound μ d b (-A) :=
  MeanMajorant.imp h fun _ _ p => p.neg

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : MeanPolyBound μ d b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    MeanPolyBound μ d b (A.submatrix f g) :=
  MeanMajorant.imp h fun _ _ p => p.submatrix hf hg

lemma add (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ d c B) :
    MeanPolyBound μ d (1+(b+c)) (A+B) :=
  MeanMajorant.plus h k fun _ _ _ p q hp hq => (p.mono le_rfl hp).add (q.mono le_rfl hq)

lemma sub (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ d c B) :
    MeanPolyBound μ d (1+(b+c)) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {B : Matrix κ ρ ℂ[X]} (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ e c B) :
    MeanPolyBound μ (d+e) (b+c) (A * B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.mul q

lemma kronecker {B : Matrix ν ρ ℂ[X]} (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ e c B) :
    MeanPolyBound μ (d+e) (b+c) (A ⊗ₖ B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.kronecker q

end MeanPolyBound

lemma MeanBound.map_C {A : Matrix ι κ ℂ} (h : MeanBound μ b A) :
    MeanPolyBound μ 0 b (A.map C) :=
  MeanMajorant.imp h fun _ _ p => p.map_C

lemma MeanPolyBound.degree {A : Matrix ι κ ℂ[X]} (h : MeanPolyBound μ d b A)
    (i j) : (A i j).natDegree ≤ d :=
  let ⟨_, _, _, _, g⟩ := h
  (g (.arch 1)).degree i j

lemma MeanBound.smul {A : Matrix ι κ ℂ} (h : MeanBound μ b A) (r : ℂ) :
    MeanBound μ (μ.h r + b) (r • A) :=
  let ⟨_, l, n, e, p⟩ := h
  ⟨_, ((LogBoundedOn.log r).max .zero).add l, fun v => add_nonneg (le_max_right ..) (n v),
    (mean_add ..).le.trans (add_le_add le_rfl e),
    fun v => (p v).smul ((v.abv_le_exp_log r).trans (Real.exp_le_exp.mpr (le_max_left ..)))⟩

end OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight
