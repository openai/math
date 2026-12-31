module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Reading crystalline rank: rank-algebra interface

MS two:p:rank. `RankAPI` collects quantitative bounds in terms of
an abstract measurement obeying the distance formula (`Ruler.Valid`).
`WronskiAPI` collects the uniform split-rank certificates used in
proving the averaged bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open Matrix

/-- Normalized distance squared between readings. -/
structure Ruler (S : Type) where
  d {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    {k : Type} [Fintype k] [DecidableEq k]
    (F : Matrix m k S) (G : Matrix n k S) : ℝ

variable {S : Type} [CommRing S]

def Full {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    (F : Matrix m n S) : Prop :=
  ∃ G : Matrix n m S, F * G = 1

/-- The rank function on matrices. -/
structure RankTest (S : Type) [CommRing S] where
  rk {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    (F : Matrix m n S) : ℝ
  one {m : Type} [Fintype m] [DecidableEq m] : rk (1 : Matrix m m S) = Fintype.card m
  mono {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    {k : Type} [Fintype k] [DecidableEq k]
    (F : Matrix m n S) (G : Matrix n k S) : rk (F * G) ≤ rk F ∧ rk (F * G) ≤ rk G
  blocks {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    {k : Type} [Fintype k] [DecidableEq k] {l : Type} [Fintype l] [DecidableEq l]
    (F : Matrix m k S) (G : Matrix n l S) :
    rk (fromBlocks F 0 0 G) = rk F + rk G

/-- Distance certificate at one scalar and error. -/
def Ruler.Valid (X : Ruler S) (t : S) (δ : ℝ) : Prop :=
  ∃ R : RankTest S,
    1 - δ ≤ R.rk (t • (1 : Matrix Unit Unit S)) ∧
    ∀ {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
      {k : Type} [Fintype k] [DecidableEq k]
      (F : Matrix m k S) (G : Matrix n k S), Full F → Full G →
      X.d F G = 2 * R.rk (fromRows F G) - Fintype.card m - Fintype.card n

/-- Expand coefficients. e is indexing a basis. -/
def expand {T : Type} [CommRing T] {e : Type} [Fintype e] [DecidableEq e]
    (f : T →+* Matrix e e S)
    {m n : Type} (F : Matrix m n T) :
    Matrix (m × e) (n × e) S :=
  .of fun i j => f (F i.1 j.1) i.2 j.2

def Ruler.coeffs {T : Type} [CommRing T] {e : Type} [Fintype e] [DecidableEq e]
    (f : T →+* Matrix e e S)
    (X : Ruler S) : Ruler T where
  d F G := X.d (expand f F) (expand f G) / Fintype.card e

/-- Factorization through rank R, and a rank R compression
that becomes invertible after inverting s. -/
def Certificate {r b : ℕ} (P : Matrix (Fin r) (Fin b) S) (R : ℕ) (s : S) : Prop :=
  (∃ (A : Matrix (Fin r) (Fin R) S) (B : Matrix (Fin R) (Fin b) S), P = A * B) ∧
  ∃ (L : Matrix (Fin R) (Fin r) S) (H : Matrix (Fin b) (Fin R) S) (k : ℕ),
    L * P * H = s^k • 1

/-- Wronskian rows. -/
def wr (b r : ℕ) (t : S) : Matrix (Fin b) (Fin r) S :=
  .of fun j i => (i.val.choose j.val : S) * t^(i.val - j.val)

variable {r b : ℕ}

def shortfall (X : Ruler S) (P : Matrix (Fin r) (Fin b) S) (t : S) : ℝ :=
  (r : ℝ) + b - X.d (fromCols (wr b r t) 0) (fromCols 1 (-P))

def loss (X : Ruler S) (P : Matrix (Fin r) (Fin b) S) (R : ℕ) : ℝ :=
  2 * (R : ℝ) - X.d (fromCols (1 : Matrix (Fin r) (Fin r) S) 0) (fromCols 1 (-P))

/-- Quantitative estimators. -/
def RankClaim (P : Matrix (Fin r) (Fin b) S) (R : ℕ) (s : S) : Prop :=
  ∃ k : ℕ, ∀ (X : Ruler S) (δ : ℝ), X.Valid (s^k) δ →
    0 ≤ loss X P R ∧ loss X P R ≤ 2 * (R : ℝ) * δ

def AverageClaim (P : Matrix (Fin r) (Fin b) S) (s : S) {n : ℕ}
    (u : Fin n → S) : Prop :=
  ∃ k : ℕ, ∀ (X : Ruler S) (δ : ℝ), X.Valid (s^k) δ →
    (∀ i, 0 ≤ shortfall X P (u i) ∧ shortfall X P (u i) ≤ 2 * (b : ℝ)) ∧
    (∑ i, shortfall X P (u i)) ≤
      2 * (b : ℝ) * (b * ((r : ℝ) - b)) + 2 * (b : ℝ) * n * δ

/-- Wronskian moment certificate: compress the block-diagonal action
by `n − b(r−b)` blocks. -/
def Moment (P : Matrix (Fin r) (Fin b) S) (s : S) {n : ℕ}
    (u : Fin n → S) : Prop :=
  let c := Fin b × Fin (n - b * (r - b))
  ∃ (L : Matrix c (Fin b × Fin n) S) (H : Matrix (Fin b × Fin n) c S) (k : ℕ),
    L * blockDiagonal (fun i => wr b r (u i) * P) * H = s^k • 1

/-- Wronskian certificate provider. -/
class WronskiAPI : Prop where
  full {S : Type} [CommRing S] {b r : ℕ} (h : b ≤ r) (u : S) : Full (wr b r u)
  cert {S : Type} [CommRing S] {b r : ℕ} {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p] →+* S) (P : Matrix (Fin r) (Fin b) S) (s : S)
    (h : b ≤ r) (hp : (p : S) ∣ s) (cert : Certificate P b s)
    {n : ℕ} (u : Fin n → ℤ_[p]) (hu : Function.Injective u) :
    Moment P s (fun i => f (u i))

/-- Rank algebra, including two helpers for checking fullness (e.g. for window norms). -/
class RankAPI : Prop where
  main {S : Type} [CommRing S] {r b : ℕ} (P : Matrix (Fin r) (Fin b) S)
    (R : ℕ) (s : S) (cert : Certificate P R s) : RankClaim P R s
  average {S : Type} [CommRing S] {b r : ℕ} {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p] →+* S) (P : Matrix (Fin r) (Fin b) S) (s : S)
    (h : b ≤ r) (hp : (p : S) ∣ s) (cert : Certificate P b s)
    {n : ℕ} (u : Fin n → ℤ_[p]) (hu : Function.Injective u) :
    AverageClaim P s (fun i => f (u i))
  coeffs {S : Type} [CommRing S] {T : Type} [CommRing T]
    {e : Type} [Fintype e] [Nonempty e] [DecidableEq e]
    (f : T →+* Matrix e e S) (t : T) (s : S) (eq : f t = s • 1)
    (X : Ruler S) (δ : ℝ) (h : X.Valid s δ) :
    (X.coeffs f).Valid t δ
  expandFull {S : Type} [CommRing S] {T : Type} [CommRing T]
    {e : Type} [Fintype e] [DecidableEq e] (f : T →+* Matrix e e S)
    {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    (F : Matrix m n T) (h : Full F) : Full (expand f F)
  colsFull {S : Type} [CommRing S]
    {m : Type} [Fintype m] [DecidableEq m] {n : Type} [Fintype n] [DecidableEq n]
    {k : Type} [Fintype k] [DecidableEq k] (F : Matrix m n S) (G : Matrix m k S)
    (h : Full F) : Full (fromCols F G)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
