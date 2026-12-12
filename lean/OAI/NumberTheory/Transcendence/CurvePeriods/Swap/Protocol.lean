module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Gauges
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Precise
public import Mathlib.LinearAlgebra.Matrix.Permutation
import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Height

/-!
# Protocol invariant for composing exchange commands

We track an arithmetic matrix for executing each word, along with
nearby model matrices at high (preferred embedding) and low (each
embedding in play). All on a joint mask × slot register. Between
gauge frames:

* The high model must act on slots alone, by some scalar matrix
  close to the intended permutation.
* At low the regular part of the model is to be a filtered operator
  blockwise; the rest must factor through a small dimension.

These residual conditions only hold from input slots interior for
the number of steps involved, at the chart in question.

We budget heights, norms, errors, filtration and rank so the
invariant composes cleanly with costs that are additive in the word
length.

Paper 6 §i21–22.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Arith Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

open Matrix (Precise permMatrixHom)
open MvPolynomial (C)

variable {L : ℕ}

/-! ## Costs -/

section
variable (p : Pace L)

def precision : ℝ := (lam L)⁻¹ ^ 3 * p.N
def faultPrecision : ℝ := 5 * M p
def expense : ℝ := Loop.cost p + 2 + p.light

theorem precision_nonneg : 0 ≤ precision p := by unfold precision lam; positivity
theorem light_nonneg : 0 ≤ p.light := by unfold light; positivity
theorem cost_nonneg : 0 ≤ Loop.cost p := by unfold Loop.cost lam; positivity
theorem light_le_expense : p.light ≤ expense p :=
  le_add_of_nonneg_left (add_nonneg (cost_nonneg p) (by norm_num))
theorem expense_nonneg : 0 ≤ expense p := (light_nonneg p).trans (light_le_expense p)

/-- Added filtration budget. -/
def addition (n : ℕ) : Samples L → ℕ :=
  n • (Loop.allowance p + Loop.allowance p)

theorem addition_add (m n : ℕ) : addition p (m + n) = addition p m + addition p n :=
  add_smul ..

theorem addition_one : addition p 1 = Loop.allowance p + Loop.allowance p := one_smul ..

def thin (L : ℕ) (ι : Type) [Fintype ι] : ℝ :=
  exp (-200 * R L) * Fintype.card ι

end

/-! ## Slot frame -/

/-- Gauge frames and interiority for a slot type `r`. -/
structure Frames (L : ℕ) (d r : Type) [Fintype d] [DecidableEq d] where
  G : Emb → r → StageGauge L d
  Nice : Emb → ℕ → r → Prop

abbrev Block (p : Pace L) (d : Type) :=
  Matrix (aMask p d).Idx (aMask p d).Idx (Poly L)

variable {d r : Type} [Fintype d] [DecidableEq d]

namespace Frames

variable (F : Frames L d r) {p : Pace L} (σ : Emb)

/-- Residual operator between gauge frames. -/
def resid (x y : r) (A : Block p d) : Block p d :=
  (F.G σ x).back _ * A * (F.G σ y).g _

theorem of_resid (x y : r) (A : Block p d) :
    (F.G σ x).g _ * F.resid σ x y A * (F.G σ y).back _ = A := by
  rw [resid, ← mul_assoc, ← mul_assoc, Clock.Gauge.g_back, one_mul,
    mul_assoc, Clock.Gauge.g_back, mul_one]

theorem resid_zero (x y : r) : F.resid σ x y (0 : Block p d) = 0 := by
  simp [resid]

theorem resid_add (x y : r) (A B : Block p d) :
    F.resid σ x y (A + B) = F.resid σ x y A + F.resid σ x y B := by
  simp [resid, mul_add, add_mul]

theorem resid_smul (x y : r) (c : Poly L) (A : Block p d) :
    F.resid σ x y (c • A) = c • F.resid σ x y A := by
  simp [resid]

theorem resid_mul (x y z : r) (A B : Block p d) :
    F.resid σ x z (A * B) = F.resid σ x y A * F.resid σ y z B := by
  simp only [resid, mul_assoc]
  rw [← mul_assoc ((F.G σ y).g _), Clock.Gauge.g_back, one_mul]

/-- Carries the gauge forward exactly. -/
def Transit (n : ℕ) (x y : r) (A : Block p d) : Prop :=
  ∀ t, F.Nice σ (t + n) y →
    F.Nice σ t x ∧ A * (F.G σ y).g _ = (F.G σ x).g _

variable (p)

/-- High model block: residual action is a given scalar. -/
def High (n : ℕ) (x y : r) (A : Block p d) (a : ℂ) : Prop :=
  ∀ t, F.Nice inclusion (t + n) y →
    F.resid inclusion x y A = (C a : Poly L) • 1 ∧ (¬ F.Nice inclusion t x → a = 0)

/-- Low regular model block: residual action is filtered. -/
def Low (n : ℕ) (x y : r) (A : Block p d) : Prop :=
  ∀ t, F.Nice σ (t + n) y →
    Clock.Filtered (addition p n) (F.resid σ x y A) ∧ (¬ F.Nice σ t x → A = 0)

variable {F p σ} {m n : ℕ} {x y z : r} {A B : Block p d} {a b : ℂ}

namespace High

theorem zero : F.High p n x y 0 0 := by
  intro t _
  simp [resid_zero]

theorem add (h : F.High p n x y A a) (h' : F.High p n x y B b) :
    F.High p n x y (A + B) (a + b) := by
  intro t hy
  rw [resid_add, (h t hy).1, (h' t hy).1, map_add, add_smul]
  exact ⟨rfl, fun hn => by rw [(h t hy).2 hn, (h' t hy).2 hn, add_zero]⟩

theorem smul (h : F.High p n x y A a) (c : ℂ) :
    F.High p n x y ((C c : Poly L) • A) (c * a) := by
  intro t hy
  rw [resid_smul, (h t hy).1, map_mul, mul_smul]
  exact ⟨rfl, fun hn => by rw [(h t hy).2 hn, mul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Block p d} {g : ι → ℂ}
    (h : ∀ i, F.High p n x y (f i) (g i)) :
    F.High p n x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

theorem mul (h : F.High p m x y A a) (h' : F.High p n y z B b) :
    F.High p (m + n) x z (A * B) (a * b) := by
  intro t hz
  rw [← add_assoc] at hz
  obtain ⟨he', hb⟩ := h' _ hz
  rw [resid_mul _ _ _ y, he']
  by_cases hy : F.Nice inclusion (t + m) y
  · obtain ⟨he, ha⟩ := h t hy
    refine ⟨?_, fun hn => by rw [ha hn, zero_mul]⟩
    rw [he, smul_mul_assoc, one_mul, map_mul, mul_smul]
  · rw [hb hy]
    simp

end High

namespace Low

theorem zero : F.Low p σ n x y 0 := by
  intro t _
  rw [resid_zero]
  exact ⟨.zero, fun _ => rfl⟩

theorem add (h : F.Low p σ n x y A) (h' : F.Low p σ n x y B) :
    F.Low p σ n x y (A + B) := by
  intro t hy
  rw [resid_add]
  exact ⟨(h t hy).1.add (h' t hy).1,
    fun hn => by rw [(h t hy).2 hn, (h' t hy).2 hn, add_zero]⟩

theorem smul (h : F.Low p σ n x y A) (c : Poly L) :
    F.Low p σ n x y (c • A) := by
  intro t hy
  rw [resid_smul]
  exact ⟨(h t hy).1.smul c, fun hn => by rw [(h t hy).2 hn, smul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Block p d}
    (h : ∀ i, F.Low p σ n x y (f i)) :
    F.Low p σ n x y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

theorem mul (h : F.Low p σ m x y A) (h' : F.Low p σ n y z B) :
    F.Low p σ (m + n) x z (A * B) := by
  intro t hz
  rw [← add_assoc] at hz
  by_cases hy : F.Nice σ (t + m) y
  · rw [resid_mul _ _ _ y, addition_add]
    exact ⟨(h t hy).1.mul (h' _ hz).1, fun hn => by rw [(h t hy).2 hn, zero_mul]⟩
  · rw [(h' _ hz).2 hy, mul_zero, resid_zero]
    exact ⟨.zero, fun _ => rfl⟩

end Low

namespace Transit

theorem eq_one (h : F.Transit σ n x y A) {t : ℕ} (hy : F.Nice σ (t + n) y) :
    F.resid σ x y A = 1 := by
  rw [resid, mul_assoc, (h t hy).2, Clock.Gauge.back_g]

theorem high (h : F.Transit inclusion n x y A) :
    F.High p n x y A 1 := by
  intro t hy
  rw [map_one, one_smul]
  exact ⟨h.eq_one hy, fun hn => (hn (h t hy).1).elim⟩

theorem low (h : F.Transit σ n x y A) :
    F.Low p σ n x y A := by
  intro t hy
  rw [h.eq_one hy]
  exact ⟨.one, fun hn => (hn (h t hy).1).elim⟩

/-- Low, allowing local noise before and after a loop command. -/
theorem sandwich (h : F.Transit σ 1 x y A)
    {P Q : Block p d}
    (hP : Clock.Filtered (Loop.allowance p) P) (hQ : Clock.Filtered (Loop.allowance p) Q) :
    F.Low p σ 1 x y (P * A * Q) := by
  intro t hy
  refine ⟨?_, fun hn => (hn (h t hy).1).elim⟩
  rw [resid_mul _ _ _ y, resid_mul _ _ _ x, h.eq_one hy, mul_one, addition_one]
  exact ((F.G σ x).back_conj hP).mul ((F.G σ y).back_conj hQ)

end Transit
end Frames

/-! ## The protocol invariant -/

abbrev Index (p : Pace L) (d r : Type) := (aMask p d).Idx × r

variable [Fintype r] [DecidableEq r]

theorem target_apply (f : Equiv.Perm r) (x y : r) :
    permMatrixHom f x y = if x = f y then (1 : ℂ) else 0 := by
  simp [Equiv.symm_apply_eq]

theorem target_norm (f : Equiv.Perm r) :
    ‖(permMatrixHom f : Matrix r r ℂ)‖ ≤ exp 0 := by
  have e : permMatrixHom f = (1 : Matrix r r ℂ).submatrix id f :=
    Matrix.ext fun x y => by rw [target_apply, Matrix.submatrix_apply, Matrix.one_apply]; rfl
  rw [e, Real.exp_zero]
  exact (Matrix.opNorm_submatrix_le _ _ f.injective).trans Matrix.opNorm_one_le

namespace Frames

variable (F : Frames L d r) (p : Pace L)

/-- Data:
* arithmetic approximation
* high model and its residual scalar
* at each low, full model and its regular part. -/
def Works (n : ℕ) (f : Equiv.Perm r) : Prop :=
  ∃ (A : Matrix (Index p d r) (Index p d r) (ArithPoly L)), ∃ H X,
    GateHeight (n * expense p) A ∧
    Precise (precision p) (n * expense p) (A.map (MvPolynomial.map inclusion)) H ∧
    Precise (faultPrecision p) (n * 2) (permMatrixHom f) X ∧
    (∀ x y, F.High p n x y (cut H x y) (X x y)) ∧
    ∀ σ, RootI.Good σ →
      ∃ D B, Precise (precision p) (n * expense p) (A.map (MvPolynomial.map σ)) D ∧
        Factors (n * thin L (Index p d r)) (D - B) ∧
        (∀ x y, F.Low p σ n x y (cut B x y))

variable {F p} {m n : ℕ} {f g : Equiv.Perm r}

theorem Works.mul (h : F.Works p m f) (h' : F.Works p n g) :
    F.Works p (m + n) (f * g) := by
  obtain ⟨A, H, X, hA, hH, hX, hhigh, hlow⟩ := h
  obtain ⟨A', H', X', hA', hH', hX', hhigh', hlow'⟩ := h'
  unfold Works
  simp only [map_mul, Nat.cast_add, add_mul]
  refine ⟨A * A', H * H', X * X', hA.mul hA', ?_, hX.mul hX', ?_, ?_⟩
  · rw [Matrix.map_mul]
    exact hH.mul hH'
  · intro x y
    rw [cut_mul, Matrix.mul_apply]
    exact High.sum _ (fun z => (hhigh x z).mul (hhigh' z y))
  · intro σ hσ
    obtain ⟨D, B, hD, hB, hl⟩ := hlow σ hσ
    obtain ⟨D', B', hD', hB', hl'⟩ := hlow' σ hσ
    rw [Matrix.map_mul]
    refine ⟨D * D', B * B', hD.mul hD', ?_, ?_⟩
    · rw [← sub_add_sub_cancel _ (B * D'), ← sub_mul, ← mul_sub]
      exact (hB.mul_right _).add (hB'.mul_left _)
    · intro x y
      rw [cut_mul]
      exact Low.sum _ (fun z => (hl x z).mul (hl' z y))

/-! ## Exact moves -/

/-- Exact implementation by integral-polynomial blocks. -/
theorem works_of_exact
    (W : r → Matrix (aMask p d).Idx (aMask p d).Idx (IntPoly L))
    (hb : ∀ y, ‖(W y).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ exp (n * expense p))
    (ht : ∀ σ y, F.Transit σ n (f y) y ((W y).map (MvPolynomial.map (Int.castRingHom ℂ)))) :
    F.Works p n f := by
  let w y := (W y).map (MvPolynomial.map (Int.castRingHom qbar))
  let A : Matrix (Index p d r) (Index p d r) (ArithPoly L) :=
    (Matrix.blockDiagonal w).submatrix (Prod.map id f.symm) id
  have map_w (σ : Emb) (y : r) :
      (w y).map (MvPolynomial.map σ) = (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) :=
    Matrix.ext fun i j => (MvPolynomial.map_map _ σ (W y i j)).trans
      (congrArg (fun t => MvPolynomial.map t (W y i j)) (Subsingleton.elim _ _))
  have hd : Den (n * expense p) 1 :=
    Den.one.mono (mul_nonneg (by positivity) (expense_nonneg p))
  have hA : Budget (n * expense p) 1 A := by
    refine (Budget.blockDiagonal hd (fun y => ⟨hd, ?_, ?_⟩)).submatrix _ Function.injective_id
    · refine clears_one.mpr (fun i j => mem_ints.mpr fun e => ?_)
      change IsIntegral ℤ (MvPolynomial.coeff e
        (MvPolynomial.map (Int.castRingHom qbar) (W y i j)))
      rw [MvPolynomial.coeff_map_apply]
      exact isIntegral_intCast _
    · intro σ
      rw [map_w]
      exact hb y
  have he (σ : Emb) (x y : r) :
      cut (A.map (MvPolynomial.map σ)) x y =
        if x = f y then (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) else 0 := by
    change (cut (Matrix.blockDiagonal w) (f.symm x) y).map (MvPolynomial.map σ) = _
    simp only [cut_blockDiagonal, Equiv.symm_apply_eq]
    split
    · subst x; rw [Equiv.symm_apply_apply, map_w]
    · exact Matrix.map_zero _ (map_zero _)
  refine ⟨A, _, permMatrixHom f, hA.height, .refl (hA.house _),
    (Precise.refl (target_norm f)).mono (by positivity), ?_, ?_⟩
  · intro x y
    rw [he, target_apply]
    split
    · subst x; exact (ht inclusion y).high
    · exact .zero
  · intro σ _
    refine ⟨A.map (MvPolynomial.map σ), A.map (MvPolynomial.map σ), .refl (hA.house _), ?_, ?_⟩
    · rw [sub_self]
      exact Factors.zero.mono (by unfold thin; positivity)
    · intro x y
      rw [he]
      split
      · subst x; exact (ht σ y).low
      · exact .zero

theorem works_of_trivial (h : ∀ σ y, F.Transit (p := p) σ n (f y) y 1) :
    F.Works p n f := by
  refine works_of_exact (fun _ => 1) ?_ ?_
  · intro _
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.opNorm_one_le.trans (Real.one_le_exp
      (mul_nonneg (by positivity) (expense_nonneg p)))
  · intro σ y
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h σ y

theorem Works.one : F.Works p 0 1 :=
  works_of_trivial (fun _ _ _ h => ⟨h, one_mul _⟩)

end Frames

/-! ## Loop gates -/

namespace Frames

open Matrix

variable {K : Type} [Field K]
variable {A : Arm K d} {v : InfinitePlace K} {p : Pace L}
variable {V h : ℕ} {f : GL d (ZMod V) →* Equiv.Perm r}
variable {F : Frames L d (r × Buffer p)} {x y : r × Buffer p}
variable {N : Matrix (aMask p d).Idx (aMask p d).Idx ℂ}

private theorem vacuum (g : GL d ℤ) :
    Loop.action A v p g 0 0 = 1 := by
  simp [Loop.action, Clock.yLift, Clock.aff_apply, PolyAction.monoEval]

omit [Fintype r] [DecidableEq r] in
theorem high_loop (hN : N ∈ Loop.highSpace A v p f h x.1 y.1)
    (ht : ∀ g, Loop.Allowed A h g → x.1 = f (Loop.reduce V g) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p g).map C)) :
    F.High p 1 x y (N.map C) (N 0 0) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, hg, hx, rfl⟩ := hN
    rw [vacuum]
    exact (ht g hg hx).high
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul c

private theorem vacuum_target (g : GL d ℤ) :
    (Loop.target A v p f g).submatrix (0, ·) (0, ·) =
      permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))) := by
  apply Matrix.ext
  intro x y
  rw [target_apply]
  by_cases he : x.2 = y.2 <;> simp [Loop.target, vacuum, Matrix.one_apply, Prod.ext_iff, he]

variable [NumberField K] [NeZero V] {i : RootI K}

omit [Fintype r] [DecidableEq r] in
theorem low_loop {σ : Emb} (hN : N ∈ Loop.lowSpace i A v p f h σ x.1 y.1)
    (ht : ∀ g, Loop.Allowed A h g → x.1 = f (Loop.step A v V σ g) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p g).map C)) :
    F.Low p σ 1 x y (N.map C) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, hg, hx, P, Q, hP, hQ, rfl⟩ := hN
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (ht g hg hx).sandwich (hP.map _) (hQ.map _)
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul _

variable {g : GL d ℤ} (a : Loop.Gate i A v p f g h)

private theorem fault :
    Precise (faultPrecision p) 2
      (permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))))
      (a.model.submatrix (0, ·) (0, ·)) := by
  rw [← zero_add (2 : ℝ)]
  refine Precise.of_error (by unfold faultPrecision; positivity) (target_norm _) ?_
  rw [← vacuum_target (A := A) (v := v), norm_sub_rev, zero_sub, faultPrecision, ← neg_mul]
  exact (opNorm_submatrix_le (a.model - Loop.target A v p f g) _ (Prod.mk_right_injective _)).trans a.fault

private theorem spread (σ : Emb) :
    (a.mat.map C).map (MvPolynomial.map (σ := Vars L) σ) =
      (a.mat.map σ).map C :=
  Matrix.ext fun _ _ => MvPolynomial.map_C ..

private theorem height : GateHeight (expense p) (a.mat.map (C (σ := Vars L))) := by
  have : Loop.cost p ≤ expense p :=
    le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      (le_add_of_nonneg_right (light_nonneg _))
  obtain ⟨D, hd, he⟩ := a.clears
  refine GateHeight.mono ⟨D, hd, ?_, ?_⟩ this
  · intro x y
    rw [map_apply, ← map_mul, C_mem_ints]
    exact he x y
  · intro σ
    rw [spread]
    exact (opNorm_map_le _ _ (fun _ => (MvPolynomial.norm_C _).le)).trans (a.house _)

private theorem precise {σ : Emb} {D} (he : ‖a.mat.map σ - D‖ ≤ Loop.noise p) :
    Precise (precision p) (expense p)
      ((a.mat.map C).map (MvPolynomial.map (σ := Vars L) σ)) (D.map C) := by
  rw [spread]
  refine ((Precise.of_error (precision_nonneg p) (a.house σ) ?_).mono
    (le_add_of_nonneg_right (light_nonneg p))).map _ (fun _ => (MvPolynomial.norm_C _).le)
  exact he.trans (Real.exp_le_exp.mpr (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (cost_nonneg p)))

include a in
/-- Use a loop gate. On the sheet part we have a modular action; each
step allowed in the model is expected to transport the frames exactly. -/
theorem works_of_gate
    (high : ∀ x y : r × Buffer p, ∀ u, Loop.Allowed A h u →
      x.1 = f (Loop.reduce V u) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p u).map C))
    (low : ∀ σ, ∀ x y : r × Buffer p, ∀ u, Loop.Allowed A h u →
      x.1 = f (Loop.step A v V σ u) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p u).map C)) :
    F.Works p 1 ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))) := by
  unfold Works
  simp only [Nat.cast_one, one_mul]
  refine ⟨_, _, _, height a, precise a a.precise, fault a, ?_, ?_⟩
  · intro x y
    exact high_loop (a.high x y) (high x y)
  · intro σ hσ
    obtain ⟨P, B, hP, hB, he⟩ := a.low σ hσ
    refine ⟨_, P.map C, precise a he, ?_, fun x y => low_loop (hP x y) (low σ x y)⟩
    rw [Matrix.map_add _ (map_add _), add_sub_cancel_left]
    exact hB.map C

end Frames

/-! ## Availability for the phase program -/

variable {K : Type} [Field K] [NumberField K]
variable {A : Arm K d} {v : InfinitePlace K}

open Filter

namespace Cmd

def Ready (i : RootI K) (p : Pace L) (H : ℕ) : Cmd A v → Prop
  | .plain cmd => cmd.bound ≤ H
  | .loop g _ =>
    ∀ {V : ℕ} [NeZero V], 2 ≤ V → V ≤ Pace.K L (depth L) →
      ∀ {S : Type} [Fintype S] [DecidableEq S] (f : GL d (ZMod V) →* Equiv.Perm S),
        (∀ s, Function.Injective (fun z => f z s)) →
          Nonempty (Loop.Gate i A v p f g H)

variable {i : RootI K} (hl : A.Lifted Loop.GatePrimitives i)

include hl

theorem eventually_ready (cmd : Cmd A v) :
    ∃ c : ℕ, ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ H, 2 ^ (c * R L) ≤ H → cmd.Ready i p H := by
  cases cmd with
  | plain cmd =>
    refine ⟨cmd.bound, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine Eventually.of_forall fun p H hH => le_trans ?_ hH
    exact le_trans (Nat.le_mul_of_pos_right _ (by unfold R; positivity))
      (Nat.lt_two_pow_self.le)
  | loop g hg =>
    obtain ⟨c, hc⟩ := Loop.available_of_lifted hl hg
    refine ⟨c, ?_⟩
    filter_upwards [hc] with L hL
    filter_upwards [hL] with p hp
    intro H hH V _ hv hv' S _ _ f hf
    exact (hp hv hv' f hf).map fun a => a.mono hH

theorem eventually_list_ready (l : List (Cmd A v)) :
    ∃ c : ℕ, ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ H, 2 ^ (c * R L) ≤ H →
      ∀ cmd ∈ l, Ready i p H cmd := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons cmd l ih =>
    obtain ⟨c, hc⟩ := eventually_ready hl cmd
    obtain ⟨e, he⟩ := ih
    refine ⟨max c e, ?_⟩
    filter_upwards [hc, he] with L hc he
    filter_upwards [hc, he] with p hc he
    intro H hH cmd' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc H (le_trans (by gcongr; simp) hH)
    · exact he H (le_trans (by gcongr; simp) hH) _ hm

end Cmd

/-! ## Executing the swap -/

open Seed (Cells)

abbrev Ambient (p : Pace L) (d : Type) [Fintype d] [DecidableEq d] (U V : ℕ) :=
  Sheet d (Cells L) U V × Buffer p

namespace Stage

variable {U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H)

def frames (p : Pace L) : Frames L d (Ambient p d U V) where
  G σ x := S.gauge σ x.1.1
  Nice σ n x := S.Nice σ n x.1.1

variable {S} {p : Pace L}

theorem transit_of_traverses {σ : Emb} {x y : Ambient p d U V} {B : Block p d}
    (h : S.Traverses σ y.1.1 x.1.1 B) :
    (S.frames p).Transit σ 1 x y B :=
  fun t hy => h t hy

variable [NeZero U]

theorem works_swap (hv : 2 ≤ V) (hv' : V ≤ Pace.K L (depth L))
    (hb : S.SmallBound p)
    (hr : ∀ cmd ∈ Cmd.program A S.v, Cmd.Ready S.i p H cmd) :
    (S.frames p).Works p (length A S.v) (swap S.T) := by
  refine induction_swap A S.v S.T _ .one (fun h h' => h.mul h') ?_ ?_
  · exact Frames.works_of_trivial (fun σ y =>
      transit_of_traverses (S.traverses_one σ y.1.1 _))
  intro cmd hcmd x hx
  have hc := hr cmd hcmd
  cases cmd with
  | plain cmd =>
    refine Frames.works_of_exact (fun y => S.direct (cmd.step (x y.1.2)) _) ?_ ?_
    · intro y
      rw [Nat.cast_one, one_mul]
      exact (hb _ (cmd.small hc (hx _))).trans (Real.exp_le_exp.mpr (light_le_expense _))
    · intro σ y
      exact transit_of_traverses (S.traverses_simple σ y.1.1 _ cmd hc (hx y.1.2))
  | loop g hg =>
    obtain ⟨a⟩ := hc hv hv' (sheetAction (C := Cells L) (U := U)) sheetAction_free
    simp only [Cmd.step, controlled_loop]
    refine Frames.works_of_gate a ?_ ?_
    · intro s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop_high _ p hu
    · intro σ s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop σ _ p hu

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
