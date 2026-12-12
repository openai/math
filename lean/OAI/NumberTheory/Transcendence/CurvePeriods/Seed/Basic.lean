module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Shape
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Pace
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# The P6 seed

Counterpart of `sec:i8`. The carrier containing many clocks from A to C is the
*scalar register*. Here we use **dual clocks**: polynomials in the ordinary
monomial basis on the input side; a "shift" translates them. On top of
this translation one may apply small divided derivatives and monomial
multiplications. The translation steps depend on a family of variables
indexed by `Pace.Vars`, the same variables in every stage of descent.

`scalar` is a four-site polynomial tensor carrying this register with
the choice of operation at B. `Bundle.tensor` is an auxiliary tensor
**without** variables. One such bundle is available for each step of
descent; think of it as a dormant package, containing slow clocks on
a simplex and some free labels/wires.

Crucially these are raw resources: they do not specify a final external
format or local restrictions. Actual tensor terms can then be built by
taking their products, tensoring passive wires (or other already-bounded
tensors), and restricting by local maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Pace

/-! ## Indices -/

/-- Simplex of slow-clock monomial indices. -/
@[ext] structure Simplex (d : Type) [Fintype d] (n : ℕ) where
  val : d → ℕ
  bound : ∑ j, val j ≤ n

namespace Simplex

variable {d : Type} [Fintype d] {n : ℕ}

theorem le (x : Simplex d n) (j) : x.val j ≤ n := by
  apply le_trans _ x.bound
  exact Finset.single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

instance : Nonempty (Simplex d n) :=
  ⟨⟨(fun _ => 0), by simp⟩⟩

instance : Fintype (Simplex d n) := by
  classical
  let f (x : Simplex d n) (j : d) : Fin (n+1) := ⟨x.val j, Nat.lt_succ_of_le (x.le j)⟩
  exact Fintype.ofInjective f fun x y h =>
    Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))

theorem card (d : Type) [Fintype d] (n : ℕ) :
    Fintype.card (Simplex d n) = (n + Fintype.card d).choose (Fintype.card d) := by
  classical
  let e : Simplex d n ≃ {f : Option d → ℕ // ∑ j, f j = n} := {
    toFun x := ⟨fun s => Option.elim s (n - ∑ j, x.val j) x.val, by
      simpa [Fintype.sum_option] using (Nat.sub_add_cancel x.bound)⟩
    invFun y := ⟨(fun j => y.val (some j)), by
      have := y.2
      rw [Fintype.sum_option] at this
      omega⟩
    left_inv x := rfl
    right_inv y := by
      apply Subtype.ext
      funext j
      cases j with
      | none =>
        change n - ∑ j, y.val (some j) = y.val none
        have := y.2
        rw [Fintype.sum_option] at this
        omega
      | some _ => rfl
  }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card d + 1 + n - 1 = n + Fintype.card d by omega]
  exact Nat.choose_symm_add

end Simplex

/-- Orders (divided derivative, multiplication), constrained in
differential order and in amount of degree increase. -/
@[ext] structure Orders (growth extra : ℕ) where
  deriv : ℕ
  mul : ℕ
  deriv_le : deriv ≤ growth
  mul_le : mul ≤ deriv + extra

namespace Orders
variable {g e : ℕ}

instance : Nonempty (Orders g e) :=
  ⟨⟨0, 0, Nat.zero_le _, Nat.zero_le _⟩⟩

def bound : Orders g e ↪ Fin (g+1) × Fin (g+e+1) where
  toFun t :=
    (⟨t.deriv, Nat.lt_succ_of_le t.deriv_le⟩,
     ⟨t.mul, Nat.lt_succ_of_le (t.mul_le.trans (Nat.add_le_add_right t.deriv_le e))⟩)
  inj' _ _ h :=
    Orders.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)

instance : Fintype (Orders g e) := by
  classical
  exact Fintype.ofInjective _ Orders.bound.injective

end Orders

/-! ## Scalar register -/

def pascal {R : Type} [CommSemiring R] (x : R) (k i : ℕ) : R :=
  (i.choose k : R) * x ^ (i-k)

/-- Coefficient of u^k in u^b ∂^[a] (u+x)^i. -/
def op {R : Type} [CommSemiring R] (x : R) (a b k i : ℕ) : R :=
  if b ≤ k then
    ((k-b+a).choose a : R) * pascal x (k-b+a) i
  else 0

variable {L : ℕ}

def extra (p : Pace L) (i : Samples L) : ℕ :=
  p.D i / 2 ^ (L ^ 2)

def growth (p : Pace L) (s : ℕ) (i : Samples L) : ℕ :=
  extra p i + s * (p.D i / (2 ^ (L ^ 2)) ^ 2)

def Dplus (p : Pace L) (i : Samples L) : ℕ :=
  p.D i + extra p i

abbrev Cells (L : ℕ) := Fin (m L)

/-- Offset vector for one cell. -/
abbrev Offset (L s : ℕ) :=
  Lane L → ↥(Set.Icc (-(K L s : ℤ)) (K L s : ℤ))

def Offset.zero (L s : ℕ) : Offset L s :=
  fun _ => ⟨0, neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩

abbrev CellOps (p : Pace L) (s : ℕ) :=
  Offset L s × (∀ i : Samples L, Orders (growth p s i) (extra p i))

abbrev scalarShape (p : Pace L) (s : ℕ) : Shape where
  W := Unit
  A := Cells L → ∀ i, Fin (p.D i)
  B := Cells L → CellOps p s
  C := Cells L → ∀ i, Fin (Dplus p i)

theorem scalar_nonempty (p : Pace L) (s : ℕ) :
    Nonempty (scalarShape p s).Idx :=
  ⟨((), fun _ i => ⟨0, p.D_pos i⟩,
    fun _ => (Offset.zero L s, Classical.ofNonempty),
    fun _ i => ⟨0, lt_of_lt_of_le (p.D_pos i) (Nat.le_add_right ..)⟩)⟩

def step {R : Type} [CommRing R] {s : ℕ} (x : Vars L → R)
    (z : Offset L s) (i : Samples L) : R :=
  ∑ l, ((z l).val : R) * x (l, i)

/-- Scalar register over arbitrary coefficients. -/
def scalarAt {R : Type} [CommRing R] (p : Pace L) (s : ℕ) (x : Vars L → R)
    (e : (scalarShape p s).Idx) : R :=
  let input := e.2.1
  let off := fun c => (e.2.2.1 c).1
  let ord := fun c => (e.2.2.1 c).2
  let output := e.2.2.2
  ∏ c : Cells L, ∏ i : Samples L,
    op (step x (off c) i) (ord c i).deriv (ord c i).mul
      (output c i).val (input c i).val

/-- The polynomial version. -/
def scalar (p : Pace L) (s : ℕ) : (scalarShape p s).Idx → MvPolynomial (Vars L) ℂ :=
  scalarAt p s MvPolynomial.X

theorem map_op {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : R) (a b k i : ℕ) :
    f (op x a b k i) = op (f x) a b k i := by
  simp [op, pascal, apply_ite f]

theorem map_scalarAt {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Pace L) (s : ℕ) (x : Vars L → R)
    (e : (scalarShape p s).Idx) :
    f (scalarAt p s x e) = scalarAt p s (f ∘ x) e := by
  simp [scalarAt, step, map_op]

/-! ## Slow clock and bundles -/

def slowLen (p : Pace L) (i : Samples L) : ℕ :=
  m L ^ 100 * p.D i

def slowGrowth (p : Pace L) (i : Samples L) : ℕ :=
  slowLen p i / (2 ^ (L ^ 2)) ^ 5

abbrev SlowMono (p : Pace L) (d : Type) [Fintype d] :=
  ∀ i : Samples L, Simplex d (slowLen p i)

abbrev SlowOps (p : Pace L) (d : Type) [Fintype d] :=
  ∀ i : Samples L, Simplex d (slowGrowth p i) × Simplex d (slowGrowth p i)

def slow {R : Type} [CommSemiring R] {p : Pace L} {d : Type} [Fintype d]
    (b : SlowOps p d) (k i : SlowMono p d) : R :=
  ∏ s : Samples L, ∏ j : d, op 0 ((b s).1.val j) ((b s).2.val j) ((k s).val j) ((i s).val j)

/-- Bundle metadata (two free label types). -/
structure Bundle where
  A : Type
  W : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [neA : Nonempty A]
  [neW : Nonempty W]

namespace Bundle
attribute [instance] finA finW neA neW

def Small (b : Bundle) (p : Pace L) : Prop :=
  (Fintype.card b.A : ℝ) * Fintype.card b.W ≤ Real.exp (p.light / 100)

variable (b : Bundle) (p : Pace L) (d : Type) [Fintype d]

abbrev shape : Shape where
  W := b.W
  A := SlowMono p d × b.A
  B := SlowOps p d × b.A × b.A
  C := SlowMono p d × b.A × b.W

theorem nonempty : Nonempty (b.shape p d).Idx :=
  inferInstanceAs (Nonempty (b.W × (SlowMono p d × b.A) ×
    (SlowOps p d × b.A × b.A) × SlowMono p d × b.A × b.W))

open Classical in
/-- Payload: A–B label and B–C label. Through: W–C label. Plus slow clocks. -/
def tensorOver (R : Type) [CommSemiring R] (e : (b.shape p d).Idx) : R :=
  let i := e.2.1
  let a := e.2.2.1
  let k := e.2.2.2
  if i.2 = a.2.1 ∧ a.2.2 = k.2.1 ∧ e.1 = k.2.2 then slow a.1 k.1 i.1 else 0

def tensor : (b.shape p d).Idx → ℂ :=
  b.tensorOver p d ℂ

theorem map_tensorOver {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (e) :
    f (b.tensorOver p d R e) = b.tensorOver p d S e := by
  simp [tensorOver, apply_ite f, slow, map_op]

end Bundle
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
