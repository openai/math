module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Clock
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Basic
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exchange interface

Counterpart of paper 6 §i16. The central specification here is
`AdmitsSwap`, for one high and a family of low charts (constant
matrices, repeated across the samples). All its high and low models
are given **in base coordinates** as are all norms and errors.

Exchange acts on

* the active clock mask,
* a **slot**: (payload, buffer) × (coarse, carrier).

The position at which to take a gauge consists only of payload and
coarse coordinates. Exchange is to swap payload with carrier at high,
in the gauge frame and up to small faults. A displacement of payload
afterwards can give a desired scalar translation at high, while at low
the same displacement gives *some* affordable scalar translation.

We thus allow nonzero moves even at low. In return the low model for
the exchange itself can be cleaner: in the gauge frame just a filtered
operator (blockwise on the clocks), plus thin rank loss.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Abstract interface of the gauges used in the high and low charts. -/
structure Clock.Gauge (I C Y : Type) (R : Type*)
    [Fintype I] [Fintype C] [Fintype Y]
    [DecidableEq I] [DecidableEq C] [DecidableEq Y] [CommRing R] where
  g : (k : Clock I C Y) → Matrix k.Idx k.Idx R
  back : (k : Clock I C Y) → Matrix k.Idx k.Idx R
  g_back k : g k * back k = 1
  back_g k : back k * g k = 1
  comm_shift k {v : Clock.Alphabet I C Y → R} (hv : ∀ y i, v (.inr y, i) = 0) :
    g k * k.shift v = k.shift v * g k
  conj {a b : Clock I C Y} {q : I → ℕ} {F : Matrix b.Idx a.Idx R} :
    Clock.Filtered q F → Clock.Filtered q (g b * F * back a)
  back_conj {a b : Clock I C Y} {q : I → ℕ} {F : Matrix b.Idx a.Idx R} :
    Clock.Filtered q F → Clock.Filtered q (back b * F * g a)

namespace Bridge

open Pace Seed

open scoped Kronecker

/-! ## Matrix tools -/

section
variable {m n v k l h R S : Type*}

/-- Take a block by fixing the second component in both row and column. -/
def cut (A : Matrix (m × k) (n × l) R) (i : k) (j : l) : Matrix m n R :=
  A.submatrix (·, i) (·, j)

@[simp] theorem cut_apply (A : Matrix (m × k) (n × l) R) (i j x y) :
    cut A i j x y = A (x, i) (y, j) := rfl

theorem cut_ext {A B : Matrix (m × k) (n × l) R}
    (he : ∀ i j, cut A i j = cut B i j) : A = B :=
  Matrix.ext fun (x, i) (y, j) ↦ congrArg (fun T ↦ T x y) (he i j)

theorem cut_map (A : Matrix (m × k) (n × l) R) (f : R → S) (i j) :
    cut (A.map f) i j = (cut A i j).map f := rfl

theorem cut_zero [Zero R] (i : k) (j : l) :
    cut (0 : Matrix (m × k) (n × l) R) i j = 0 := rfl

theorem cut_add [Add R] (A B : Matrix (m × k) (n × l) R) (i j) :
    cut (A + B) i j = cut A i j + cut B i j := rfl

theorem cut_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι) (A : ι → Matrix (m × k) (n × l) R)
    (i j) :
    cut (∑ t ∈ s, A t) i j = ∑ t ∈ s, cut (A t) i j :=
  Matrix.ext fun x y ↦ by simp [Matrix.sum_apply]

theorem cut_one [Zero R] [One R] [DecidableEq m] [DecidableEq k] (i j : k) :
    cut (1 : Matrix (m × k) (m × k) R) i j = if i = j then 1 else 0 := by
  apply Matrix.ext
  intro x y
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem cut_blockDiagonal [Zero R] [DecidableEq k] (A : k → Matrix m n R) (i j) :
    cut (Matrix.blockDiagonal A) i j = if i = j then A i else 0 := by
  apply Matrix.ext
  intro x y
  rw [cut_apply, Matrix.blockDiagonal_apply]
  split <;> rfl

theorem cut_kronecker [CommSemiring R] (A : Matrix m n R) (B : Matrix k l R) (i j) :
    cut (A ⊗ₖ B) i j = (B i j) • A :=
  Matrix.ext fun x y ↦ mul_comm (A x y) (B i j)

variable [Semiring R] [Fintype n]

theorem cut_mul [Fintype l] (A : Matrix (m × k) (n × l) R) (B : Matrix (n × l) (v × h) R) (i j) :
    cut (A * B) i j = ∑ t, cut A i t * cut B t j := by
  apply Matrix.ext
  intro x y
  simp only [cut_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

theorem cut_diag_mul [Fintype k] [DecidableEq k] (A : k → Matrix m n R)
    (B : Matrix (n × k) (v × h) R) (i j) :
    cut (Matrix.blockDiagonal A * B) i j = A i * cut B i j := by
  rw [cut_mul, Finset.sum_eq_single i]
  · rw [cut_blockDiagonal, ite_eq_left rfl]
  · intro t _ ht; rw [cut_blockDiagonal, ite_eq_right (Ne.symm ht), Matrix.zero_mul]
  · simp

theorem cut_mul_diag [Fintype l] [DecidableEq l] (A : Matrix (m × k) (n × l) R)
    (B : l → Matrix n v R) (i j) :
    cut (A * Matrix.blockDiagonal B) i j = cut A i j * B j := by
  rw [cut_mul, Finset.sum_eq_single j]
  · rw [cut_blockDiagonal, ite_eq_left rfl]
  · intro t _ ht; rw [cut_blockDiagonal, ite_eq_right ht, Matrix.mul_zero]
  · simp

end

section
variable {m n k l R S : Type} {r s : ℝ}

/-- Factor-rank bound (used over polynomial rings as well as fields). -/
def Factors [Semiring R] (r : ℝ) (A : Matrix m n R) : Prop :=
  ∃ (d : Type) (_ : Fintype d), (Fintype.card d : ℝ) ≤ r ∧
    ∃ (U : Matrix m d R) (V : Matrix d n R), U * V = A

namespace Factors
section
variable [Semiring R] {A B : Matrix m n R}

theorem mono (h : Factors r A) (hle : r ≤ s) : Factors s A :=
  let ⟨d, f, hd, hA⟩ := h; ⟨d, f, hd.trans hle, hA⟩

theorem rows [Fintype m] (A : Matrix m n R) : Factors (Fintype.card m) A := by
  classical exact ⟨m, inferInstance, le_rfl, 1, A, Matrix.one_mul _⟩

theorem cols [Fintype n] (A : Matrix m n R) : Factors (Fintype.card n) A := by
  classical exact ⟨n, inferInstance, le_rfl, A, 1, Matrix.mul_one _⟩

theorem zero : Factors 0 (0 : Matrix m n R) :=
  ⟨Empty, inferInstance, by simp, 0, 0, Matrix.zero_mul _⟩

theorem mul_left [Fintype m] (h : Factors r A) (B : Matrix k m R) :
    Factors r (B * A) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, B * U, V, Matrix.mul_assoc ..⟩

theorem mul_right [Fintype n] (h : Factors r A) (B : Matrix n k R) :
    Factors r (A * B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, U, V * B, (Matrix.mul_assoc ..).symm⟩

theorem submatrix (h : Factors r A) (i : k → m) (j : l → n) :
    Factors r (A.submatrix i j) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.submatrix_mul_equiv U V i (Equiv.refl d) j⟩

theorem map [Semiring S] (h : Factors r A) (g : R →+* S) :
    Factors r (A.map g) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.map_mul.symm⟩

theorem add (h : Factors r A) (h' : Factors s B) :
    Factors (r + s) (A + B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  obtain ⟨d', f', hd', U', V', rfl⟩ := h'
  refine ⟨d ⊕ d', inferInstance, ?_, _, _, Matrix.fromCols_mul_fromRows ..⟩
  rw [Fintype.card_sum, Nat.cast_add]
  exact add_le_add hd hd'

end

theorem kronecker [CommSemiring R] {A : Matrix m n R} {B : Matrix k l R}
    (h : Factors r A) (h' : Factors s B) :
    Factors (r * s) (A ⊗ₖ B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  obtain ⟨d', f', hd', U', V', rfl⟩ := h'
  refine ⟨d × d', inferInstance, ?_, _, _, (Matrix.mul_kronecker_mul ..).symm⟩
  rw [Fintype.card_prod, Nat.cast_mul]
  exact mul_le_mul hd hd' (by positivity) ((Nat.cast_nonneg _).trans hd)

end Factors
end

/-! ## Arithmetic gate height -/

section
open MvPolynomial

variable {m n V : Type*} {b b' : ℝ} {d d' : qbar}

/-- Denominator budget. -/
structure Den (b : ℝ) (d : qbar) : Prop where
  ne : d ≠ 0
  integral : IsIntegral ℤ d
  house : ∀ σ : qbar →+* ℂ, ‖σ d‖ ≤ Real.exp b

/-- Subring of polynomials over the algebraic integers. -/
def ints (V : Type*) : Subring (MvPolynomial V qbar) :=
  coeffsSubring V (integralClosure ℤ qbar).toSubring

theorem mem_ints {p : MvPolynomial V qbar} :
    p ∈ ints V ↔ ∀ e, IsIntegral ℤ (coeff e p) := Iff.rfl

def Clears (d : qbar) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∀ i j, C d * A i j ∈ ints V

def House [Fintype m] [Fintype n] (b : ℝ) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∀ σ : qbar →+* ℂ, ‖A.map (map σ)‖ ≤ Real.exp b

/-- Arithmetic matrix with a known denominator. -/
structure Budget [Fintype m] [Fintype n] (b : ℝ) (d : qbar)
    (A : Matrix m n (MvPolynomial V qbar)) : Prop where
  den : Den b d
  clears : Clears d A
  house : House b A

def GateHeight [Fintype m] [Fintype n] (b : ℝ) (A : Matrix m n (MvPolynomial V qbar)) : Prop :=
  ∃ d, Budget b d A

namespace Den

theorem mono (h : Den b d) (hle : b ≤ b') : Den b' d :=
  ⟨h.ne, h.integral, fun σ ↦ (h.house σ).trans (Real.exp_le_exp.mpr hle)⟩

theorem one : Den 0 1 :=
  ⟨one_ne_zero, isIntegral_one, fun σ ↦ by simp⟩

theorem mul (h : Den b d) (h' : Den b' d') : Den (b + b') (d * d') where
  ne := mul_ne_zero h.ne h'.ne
  integral := h.integral.mul h'.integral
  house σ := by
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (h.house σ) (h'.house σ) (norm_nonneg _) (Real.exp_pos _).le

theorem pow (h : Den b d) (e : ℕ) : Den (e * b) (d ^ e) := by
  induction e with
  | zero => simpa using Den.one
  | succ e ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

end Den

end

/-! ## Parameters -/

variable {L : ℕ}

/-- Length of the loop buffer. -/
def M (p : Pace L) : ℕ := ⌊lam L ^ 20 * (p.N : ℝ)⌋₊

abbrev Buffer (p : Pace L) := Fin (M p)

abbrev StageClock (L : ℕ) (Y : Type) := Clock (Samples L) (Cells L) Y

/-- Mask on the input side of the bend (in particular, used during exchange).
Slow-clock total plus enough allowance for all scalar cells. -/
def aMask (p : Pace L) (Y : Type) : StageClock L Y where
  scalar i := p.D i - 1
  total i := slowLen p i + m L * p.D i

/-- Mask on the output side of the bend. -/
def cMask (p : Pace L) (Y : Type) : StageClock L Y where
  scalar i := Dplus p i - 1
  total i := slowLen p i + 3 * m L * p.D i

/-- Additional filtration budget in the low model of the exchange. -/
def added (p : Pace L) (i : Samples L) : ℕ := ⌊lam L ^ 4 * (p.D i : ℝ)⌋₊

def gateBudget (p : Pace L) : ℝ := lam L ^ 6 * (p.N : ℝ)

def gateError (p : Pace L) : ℝ := Real.exp (-((m L : ℝ) ^ 30 * p.N))

abbrev Poly (L : ℕ) := MvPolynomial (Vars L) ℂ
abbrev ArithPoly (L : ℕ) := MvPolynomial (Vars L) qbar

abbrev StageGauge (L : ℕ) (Y : Type) [Fintype Y] [DecidableEq Y] :=
  Clock.Gauge (Samples L) (Cells L) Y (Poly L)

section
variable {Y : Type} [Fintype Y] [DecidableEq Y]

structure GaugeBound (p : Pace L) (k : StageClock L Y) (G : StageGauge L Y) : Prop where
  norm_g : ‖G.g k‖ ≤ Real.exp p.light
  norm_back : ‖G.back k‖ ≤ Real.exp p.light
  deg_g : ∀ i j, (G.g k i j).totalDegree ≤ p.N
  deg_back : ∀ i j, (G.back k i j).totalDegree ≤ p.N

end

/-- Offset box for boosted lanes. -/
abbrev Jump (L s : ℕ) (n : Type) :=
  Cells L → n → ↥(Set.Icc (-(K L s : ℤ)) (K L s : ℤ))

open MvPolynomial in
/-- Scalar shift vector from a boosted offset, expressed in base coordinates. -/
def vector {n Y : Type} [Fintype n] (e : n ↪ Lane L) (T : Matrix n n ℂ)
    {s : ℕ} (z : Jump L s n) :
    Clock.Alphabet (Samples L) (Cells L) Y → Poly L
  | (.inl c, i) => ∑ j, ((z c j).val : Poly L) * ∑ l, C (T j l) * X (e l, i)
  | (.inr _, _) => 0

/-! ## Positions and slot labels -/

/-- Data chosen at fixed stage, before sending sample sizes to infinity. -/
structure Tiles where
  P : Type -- payload (also carrier)
  D : Type -- coarse label
  Start : Type
  [finP : Fintype P]
  [finD : Fintype D]
  [finStart : Fintype Start]
  [decP : DecidableEq P]
  [decD : DecidableEq D]
  [neD : Nonempty D]
  [neStart : Nonempty Start]
  start : Start ↪ P
  score : P → ℂ
  inj : Function.Injective (score ∘ start)

namespace Tiles

attribute [instance] finP finD finStart decP decD neD neStart

variable (t : Tiles)

instance : Nonempty t.P := Nonempty.map t.start inferInstance

structure Good (L : ℕ) : Prop where
  payload : Fintype.card t.P ≤ 2 ^ H L
  coarse : Fintype.card t.D ≤ 2 ^ (m L * L ^ 40)
  full : (Fintype.card t.P : ℝ) ≤ (Fintype.card t.Start : ℝ) * (1 + lam L ^ 50)

abbrev Pos := t.P × t.D

abbrev Track := t.D × t.P

variable (p : Pace L)

abbrev Head := t.P × Buffer p

abbrev Slot := t.Head p × t.Track

abbrev GateIdx (Y : Type) := (aMask p Y).Idx × t.Slot p

variable {p} in
def pos (x : t.Slot p) : t.Pos := (x.1.1, x.2.1)

def swap : Equiv.Perm (t.Slot p) where
  toFun x := ((x.2.2, x.1.2), x.2.1, x.1.1)
  invFun x := ((x.2.2, x.1.2), x.2.1, x.1.1)

def swapMat (R : Type*) [Zero R] [One R] : Matrix (t.Slot p) (t.Slot p) R :=
  (1 : Matrix (t.Slot p) (t.Slot p) R).submatrix id (t.swap p)

theorem swapMat_apply (R : Type*) [Zero R] [One R] (x y) :
    t.swapMat p R x y = if x = t.swap p y then 1 else 0 :=
  Matrix.one_apply

end Tiles

/-! ## Exchange specification -/

variable {n τ : Type} [Fintype n]

section
variable (t : Tiles) (p : Pace L) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Model conjugated by position gauges on the clocks. -/
def gauged (G : t.Pos → StageGauge L Y)
    (X : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) :
    Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L) :=
  Matrix.blockDiagonal (fun x ↦ (G (t.pos x)).g _) *
  X *
  Matrix.blockDiagonal (fun x ↦ (G (t.pos x)).back _)

def ideal (G : t.Pos → StageGauge L Y) (X : Matrix (t.Slot p) (t.Slot p) ℂ) :
    Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L) :=
  gauged t p G (1 ⊗ₖ X.map MvPolynomial.C)

/-- Moving the position from `x` to `x'` only, with no simultaneous action
on clocks, realizes a scalar translation between gauge frames. -/
def Displaces (G : t.Pos → StageGauge L Y) (x x' : t.Pos)
    (e : n ↪ Lane L) (T : Matrix n n ℂ) {s : ℕ} (z : Jump L s n) : Prop :=
  (G x).g (aMask p Y) = (G x').g (aMask p Y) * (aMask p Y).shift (vector e T z)

variable {t} (e : n ↪ Lane L) (s : ℕ)

/-- Low approximation: a filtered term in a gauge frame, plus rank loss.
No norm bound on either part is needed. -/
def LowExchange (lo : Matrix n n ℂ) (move : Jump L s n → t.Start → t.P)
    (target : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (Poly L)) : Prop :=
  ∃ (G : t.Pos → StageGauge L Y), ∃ F B,
    (∀ z a d, ∃ z' : Jump L (s + 1) n,
      Displaces t p G (t.start a, d) (move z a, d) e lo z') ∧
    (∀ i j, Clock.Filtered (added p) (cut F i j)) ∧
    Factors (Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) B ∧
    ‖target - (gauged t p G F + B)‖ ≤ gateError p

variable (t Y)

/-- Exchange data and high approximation.

After passing to gauge frames, the high model is the tensor product
of the identity on clocks and a *near*-swap of payload and carrier.
In particular all faults too are localized purely to the slot.
-/
structure Exchange (hi : Matrix n n ℂ) where
  G : t.Pos → StageGauge L Y
  move : Jump L s n → t.Start → t.P
  X : Matrix (t.Slot p) (t.Slot p) ℂ
  gate : Matrix (t.GateIdx p Y) (t.GateIdx p Y) (ArithPoly L)
  boundsA x : GaugeBound p (aMask p Y) (G x)
  boundsC x : GaugeBound p (cMask p Y) (G x)
  score_move z : ∃ c : ℂ, ∀ a, t.score (move z a) = t.score (t.start a) + c
  displaces z a d : Displaces t p G (t.start a, d) (move z a, d) e hi z
  fault : ‖X - t.swapMat p ℂ‖ ≤ Real.exp (-(M p : ℝ))
  height : GateHeight (gateBudget p) gate
  high : ‖gate.map (MvPolynomial.map (algebraMap qbar ℂ)) - ideal t p G X‖ ≤ gateError p

variable {t p Y e s}

def Exchange.Low {hi : Matrix n n ℂ} (E : Exchange t p Y e s hi)
    (views : (qbar →+* ℂ) → τ → Prop) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ σ v, views σ v →
    LowExchange p e s (lo v) E.move (E.gate.map (MvPolynomial.map σ))

end

open Filter

/-- Availability of exchanges at all necessary stages and boosts.
Tiles depend only on the slow asymptotic parameter and stage. -/
def AdmitsSwap (Y : Type) [Fintype Y] [DecidableEq Y]
    (views : (qbar →+* ℂ) → τ → Prop) (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ᶠ L in atTop, ∀ s < depth L,
    ∃ t : Tiles, t.Good L ∧
      ∀ᶠ p in fast L, ∀ e : n ↪ Lane L,
        ∃ E : Exchange t p Y e s hi, E.Low views lo

end Bridge
end OAI.NumberTheory.Transcendence.CurvePeriods
