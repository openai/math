module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Logarithm of single-valued comparison and tensor products

Extends the `TMatrix` API with `logSV` and tensor compatibility. We first record
compatibilities for general matrix logarithms of unipotents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Matrix OAI.NumberTheory.Transcendence.Groups
open scoped Kronecker

variable {K n m : Type*} [Field K]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma nilLog_intertwine [CharZero K] {g : GL n K} {h : GL m K}
    (hg : IsUnip g) (hh : IsUnip h)
    {f : Matrix m n K} (hf : f * g.val = h.val * f) :
    f * nilLog g = nilLog h * f := by
  have aux (i : ℕ) : f * (g.val - 1) ^ i = (h.val - 1) ^ i * f := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hf,
        Matrix.one_mul, Matrix.mul_one]
  rw [nilLog_eq hg, nilLog_eq hh]
  obtain ⟨i, hi⟩ := hg
  obtain ⟨j, hj⟩ := hh
  rw [NilSeries.logOnePlus_eq_sum (n := i+j) (by rw [pow_add, hi, zero_mul]),
      NilSeries.logOnePlus_eq_sum (n := i+j) (by rw [pow_add, hj, mul_zero]),
      Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, aux]

lemma nilLog_hom [CharZero K] (f : Matrix n n K →+* Matrix m m K)
    {g : GL n K} {h : GL m K} (hg : IsUnip g) (e : f g.val = h.val) :
    IsUnip h ∧ f (nilLog g) = nilLog h := by
  obtain ⟨i, hi⟩ := hg
  have hi' : (h.val - 1) ^ i = 0 := by
    rw [← e, ← f.map_one, ← map_sub, ← map_pow, hi, map_zero]
  refine ⟨⟨i, hi'⟩, ?_⟩
  rw [nilLog_eq (show IsUnip g from ⟨i,hi⟩), nilLog_eq (show IsUnip h from ⟨i,hi'⟩),
    NilSeries.logOnePlus_eq_sum hi, NilSeries.logOnePlus_eq_sum hi']
  simp [map_rat_smul, e]

lemma nilLog_kronecker [CharZero K] {g : GL n K} {h : GL m K}
    (hg : IsUnip g) (hh : IsUnip h) :
    nilLog (g.kronecker h) =
      (nilLog g ⊗ₖ (1 : Matrix m m K)) + ((1 : Matrix n n K) ⊗ₖ nilLog h) := by
  let l := g.kronecker (1 : GL m K)
  let r := (1 : GL n K).kronecker h
  have hl : l.val = g.val ⊗ₖ 1 := rfl
  have hr : r.val = 1 ⊗ₖ h.val := rfl
  have mul₁ : l * r = g.kronecker h := by
    apply Units.ext
    rw [Units.val_mul, hl, hr, ← mul_kronecker_mul, mul_one, one_mul]; rfl
  have mul₂ : r * l = g.kronecker h := by
    apply Units.ext
    rw [Units.val_mul, hl, hr, ← mul_kronecker_mul, mul_one, one_mul]; rfl
  let fl : Matrix n n K →+* Matrix (n × m) (n × m) K := {
    toFun a := a ⊗ₖ 1
    map_zero' := zero_kronecker _
    map_add' _ _ := add_kronecker ..
    map_one' := one_kronecker_one
    map_mul' _ _ := by rw [← mul_kronecker_mul, one_mul] }
  let fr : Matrix m m K →+* Matrix (n × m) (n × m) K := {
    toFun a := 1 ⊗ₖ a
    map_zero' := kronecker_zero _
    map_add' _ _ := kronecker_add ..
    map_one' := one_kronecker_one
    map_mul' _ _ := by rw [← mul_kronecker_mul, one_mul] }
  obtain ⟨ul,el⟩ := nilLog_hom fl hg hl.symm
  obtain ⟨ur,er⟩ := nilLog_hom fr hh hr.symm
  rw [← mul₁, nilLog_mul ul ur (mul₁.trans mul₂.symm), ← el, ← er]
  rfl

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan

namespace OAI.NumberTheory.Transcendence.MixedTate.TMatrix

open Matrix OAI.NumberTheory.Transcendence.Groups
open scoped Kronecker

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (p : TMatrix n) (q : TMatrix m)

def svGL : GL n ℂ := (p.triDeg_sv.isUnit one_ne_zero).unit

@[simp] lemma svGL_val : p.svGL.val = p.sv := rfl
lemma isUnip_svGL : IsUnip p.svGL := p.sv_nilpotent

def logSV : Matrix n n ℂ := nilLog p.svGL

lemma logSV_intertwine (f fB : Matrix m n ℂ)
    (deg : ShiftHomog q.deg p.deg 0 f)
    (period : f * p.P.val = q.P.val * fB)
    (real : f.map (starRingEnd ℂ) = f)
    (realB : fB.map (starRingEnd ℂ) = fB) :
    f * p.logSV = q.logSV * f :=
  PathSpan.nilLog_intertwine p.isUnip_svGL q.isUnip_svGL
    (p.sv_intertwine q f fB deg period real realB)

@[simp] lemma twist_logSV (k : ℤ) : (p.twist k).logSV = p.logSV :=
  congrArg nilLog (Units.ext (p.twist_sv k))

def tens : TMatrix (n × m) where
  deg i := p.deg i.1 + q.deg i.2
  P := p.P.kronecker q.P
  triangular := by
    rintro ⟨i,i'⟩ ⟨j,j'⟩ hij
    change p.P i j * q.P i' j' = if (i,i') = (j,j') then
      tatePeriod ^ (p.deg i + q.deg i') else 0
    change p.deg i + q.deg i' ≤ p.deg j + q.deg j' at hij
    rw [zpow_add₀ tatePeriod_ne_zero]
    rcases lt_trichotomy (p.deg i) (p.deg j) with h|h|h
    · have : i ≠ j := by rintro rfl; omega
      simp [p.triangular i j h.le, this]
    · rw [p.triangular i j h.le, q.triangular i' j' (by omega)]
      by_cases e : i = j <;> simp [e]
    · have : i' ≠ j' := by rintro rfl; omega
      simp [q.triangular i' j' (by omega), this]

@[simp] lemma tens_deg (i) : (p.tens q).deg i = p.deg i.1 + q.deg i.2 := rfl
lemma tens_val : (p.tens q).P.val = p.P.val ⊗ₖ q.P.val := rfl
lemma tens_inv_val :
    ((p.tens q).P⁻¹).val = (p.P⁻¹).val ⊗ₖ (q.P⁻¹).val := rfl

lemma tens_grade (x : ℂˣ) :
    (gradeUnit (p.tens q).deg x).val =
    (gradeUnit p.deg x).val ⊗ₖ (gradeUnit q.deg x).val := by
  rw [gradeUnit_val, gradeUnit_val, gradeUnit_val, diagonal_kronecker_diagonal]
  congr 1
  funext i
  rw [tens_deg, zpow_add, Units.val_mul]

lemma tens_unip : (p.tens q).unip = p.unip ⊗ₖ q.unip := by
  unfold unip
  rw [tens_grade, tens_val, ← mul_kronecker_mul]

lemma tens_sv : (p.tens q).sv = p.sv ⊗ₖ q.sv := by
  have he (M : Matrix n n ℂ) (N : Matrix m m ℂ) :
      (M ⊗ₖ N).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) ⊗ₖ N.map (starRingEnd ℂ) :=
    Matrix.ext fun i j => map_mul (starRingEnd ℂ) (M i.1 j.1) (N i.2 j.2)
  unfold sv
  rw [tens_grade, tens_val, tens_inv_val, he, ← mul_kronecker_mul, ← mul_kronecker_mul]

lemma tens_logSV :
    (p.tens q).logSV =
    (p.logSV ⊗ₖ (1 : Matrix m m ℂ)) + ((1 : Matrix n n ℂ) ⊗ₖ q.logSV) :=
  (congrArg nilLog (Units.ext (p.tens_sv q))).trans
    (PathSpan.nilLog_kronecker p.isUnip_svGL q.isUnip_svGL)

/-- Looking at the sub-diagonal of a morphism, without any rationality assumptions. -/
lemma morphism_adjacent (f fB : Matrix m n ℂ)
    (hf : ShiftHomog q.deg p.deg 0 f)
    (h : f * p.P.val = q.P.val * fB)
    {i j} (hij : q.deg i - p.deg j = 1) :
    (f * p.unip) i j - (q.unip * f) i j = fB i j := by
  let G (r : TMatrix n) := gradeUnit r.deg tatePeriodUnit⁻¹
  let H := gradeUnit q.deg tatePeriodUnit⁻¹
  have hg : f * (G p).val = H.val * f := by
    unfold G H
    ext a b
    rw [gradeUnit_val, gradeUnit_val, mul_diagonal, diagonal_mul]
    by_cases e : q.deg a - p.deg b = 0
    · rw [sub_eq_zero.mp e, mul_comm]
    · rw [hf e, zero_mul, mul_zero]
  have hu : f * p.unip = q.unip * fB := by
    change f * ((G p).val * _) = (H.val * _) * _
    rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc, h, Matrix.mul_assoc]
  let U := H * q.P
  have eqU : U.val = q.unip := rfl
  have hd : ShiftGE q.deg p.deg 1 (q.unip * (fB - f)) := by
    have eq : q.unip * (fB - f) = f * (p.unip - 1) - (q.unip - 1) * f := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hu]
      abel
    rw [eq]
    exact (hf.ge.zero_mul p.triDeg_unip.sub_one).sub (q.triDeg_unip.sub_one.mul_zero hf.ge)
  have hi : ShiftGE q.deg q.deg 0 (U⁻¹).val := ShiftGE.inv q.triDeg_unip.ge
  have h1 := hi.zero_mul hd
  rw [← eqU, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h1
  have h2 := (q.triDeg_unip.sub_one.mul h1) (i := i) (j := j) (by omega)
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← hu,
      Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, hf (i := i) (j := j) (by omega),
      sub_zero] at h2
  exact sub_eq_zero.mp h2

end OAI.NumberTheory.Transcendence.MixedTate.TMatrix

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Matrix
open scoped Kronecker

/-- Single observation at one fiber. High = homogeneous piece of the Lie logarithm.
Low = one adjacent diagonal read by a functional that kills integral periods. -/
inductive Op where
  | low (φ : ℂ →ₗ[ℚ] ℂ) (h : φ tatePeriod = 0)
  | high (k : ℕ)

namespace Op

def wt : Op → ℕ
  | .low .. => 1
  | .high k => k+2

lemma wt_pos (o : Op) : 0 < o.wt := by cases o <;> simp [wt]

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def raw (o : Op) (p : TMatrix n) : Matrix n n ℂ :=
  match o with
  | low φ _ => p.unip.map fun z => φ (tatePeriod * z)
  | high _ => p.logSV

def mat (o : Op) (p : TMatrix n) : Matrix n n ℂ :=
  shiftPart p.deg p.deg o.wt (o.raw p)

lemma mat_homog (o : Op) (p : TMatrix n) :
    ShiftHomog p.deg p.deg o.wt (o.mat p) := shiftHomog_shiftPart

lemma mat_of_shift (o : Op) (p : TMatrix n) {i j} (h : p.deg i - p.deg j = o.wt) :
    o.mat p i j = o.raw p i j := by rw [mat, shiftPart_apply, ite_eq_left h]

@[simp] lemma twist_mat (o : Op) (p : TMatrix n) (k : ℤ) :
    o.mat (p.twist k) = o.mat p := by
  ext i j
  cases o <;> simp [mat, shiftPart_apply, raw]

private lemma low_natural_aux (p : TMatrix n) (q : TMatrix m)
    (f fB : Matrix m n ℂ)
    (hf : ShiftHomog q.deg p.deg 0 f)
    (h : f * p.P.val = q.P.val * fB)
    (hr : ∀ i j, ∃ r : ℚ, f i j = r)
    (hrB : ∀ i j, ∃ r : ℚ, fB i j = r)
    (φ : ℂ →ₗ[ℚ] ℂ) (hφ : φ tatePeriod = 0)
    {i j} (hij : q.deg i - p.deg j = 1) :
    (f * (low φ hφ).raw p) i j = ((low φ hφ).raw q * f) i j := by
  let ψ : ℂ →ₗ[ℚ] ℂ := φ ∘ₗ LinearMap.mulLeft ℚ tatePeriod
  have rat (r : ℚ) (z : ℂ) : ψ (r * z) = r * ψ z :=
    by rw [← Rat.smul_def, map_smul, Rat.smul_def]
  calc
    _ = ψ ((f * p.unip) i j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      obtain ⟨r,hr'⟩ := hr i a
      rw [hr', rat]; rfl
    _ = ψ ((q.unip * f) i j) := by
      obtain ⟨r,hr'⟩ := hrB i j
      have : ψ 1 = 0 := by simp [ψ, hφ]
      rw [← sub_eq_zero, ← map_sub, p.morphism_adjacent q f fB hf h hij, hr',
        ← mul_one (r:ℂ), rat, this, mul_zero]
    _ = _ := by
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      obtain ⟨r,hr'⟩ := hr a j
      rw [hr', mul_comm, rat, mul_comm]; rfl

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
private lemma real_of_rat (f : Matrix m n ℂ)
    (h : ∀ i j, ∃ r : ℚ, f i j = r) : f.map (starRingEnd ℂ) = f := by
  ext i j
  obtain ⟨r, hr⟩ := h i j
  rw [Matrix.map_apply, hr, map_ratCast]

lemma natural (o : Op) (p : TMatrix n) (q : TMatrix m) (f fB : Matrix m n ℂ)
    (hf : ShiftHomog q.deg p.deg 0 f)
    (h : f * p.P.val = q.P.val * fB)
    (hr : ∀ i j, ∃ r : ℚ, f i j = r)
    (hrB : ∀ i j, ∃ r : ℚ, fB i j = r) :
    f * o.mat p = o.mat q * f := by
  ext i j
  by_cases hij : q.deg i - p.deg j ≠ o.wt
  · rw [(hf.zero_mul (o.mat_homog p)) hij, ((o.mat_homog q).mul_zero hf) hij]
  replace hij := not_ne_iff.mp hij
  calc
    _ = (f * o.raw p) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : q.deg i - p.deg a = 0
      · rw [o.mat_of_shift p (i := a) (j := j) (by omega)]
      · rw [hf ha, zero_mul, zero_mul]
    _ = (o.raw q * f) i j := by
      cases o with
      | low => exact low_natural_aux _ _ _ _ hf h hr hrB _ _ hij
      | high =>
        rw [raw, raw, p.logSV_intertwine q f fB hf h (real_of_rat _ hr) (real_of_rat _ hrB)]
    _ = _ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : q.deg a - p.deg j = 0
      · rw [o.mat_of_shift q (i := i) (j := a) (by omega)]
      · rw [hf ha, mul_zero, mul_zero]

private lemma tens_raw (o : Op) (p : TMatrix n) (q : TMatrix m)
    (i j : n) (k l : m)
    (h : p.deg i + q.deg k - (p.deg j + q.deg l) = o.wt) :
    o.raw (p.tens q) (i,k) (j,l) =
    (if k = l then o.raw p i j else 0) + if i = j then o.raw q k l else 0 := by
  cases o with
  | high =>
    simp [raw, p.tens_logSV, Matrix.one_apply]
  | low φ hφ =>
    simp only [raw, Matrix.map_apply, p.tens_unip]
    change φ (tatePeriod * (p.unip i j * q.unip k l)) = _
    simp [wt] at h
    by_cases hi : p.deg i ≤ p.deg j
    · have hk : k ≠ l := by rintro rfl; omega
      rw [p.triDeg_unip i j hi, ite_eq_right hk, zero_add]
      split <;> simp
    · have hij : i ≠ j := by rintro rfl; omega
      rw [q.triDeg_unip k l (by omega), ite_eq_right hij, add_zero]
      split <;> simp

lemma tens_mat_apply (o : Op) (p : TMatrix n) (q : TMatrix m)
    (i j : n) (k l : m) :
    o.mat (p.tens q) (i,k) (j,l) =
    (if k = l then o.mat p i j else 0) + if i = j then o.mat q k l else 0 := by
  by_cases h : (p.tens q).deg (i,k) - (p.tens q).deg (j,l) = o.wt
  · rw [o.mat_of_shift _ h]
    simp only [TMatrix.tens_deg] at h
    rw [o.tens_raw p q i j k l h]
    congr 1
    · split
      · subst l; rw [o.mat_of_shift p (i := i) (j := j) (by omega)]
      · rfl
    · split
      · subst j; rw [o.mat_of_shift q (i := k) (j := l) (by omega)]
      · rfl
  · rw [o.mat_homog _ h]
    simp only [TMatrix.tens_deg] at h
    symm
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · split
      · subst l; exact o.mat_homog _ (by omega)
      · rfl
    · split
      · subst j; exact o.mat_homog _ (by omega)
      · rfl

end Op
end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
