module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NMotivated
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.SumTree


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function Matrix Module

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti Groups

variable {X Y : SP} {i j k : ℤ}

/-- External cup product. -/
def external (X Y : SP) {R : Type} [CommRing R] (h : i + j = k)
    (x : X.H R i) (y : Y.H R j) : (X.prod Y).H R k :=
  cupH h (pullH R ((X.fst Y).an SP.qc) i x) (pullH R ((X.snd Y).an SP.qc) j y)

namespace Frame

variable {n m p : Type}

def coord (r : Frame X i n) (x : X.H ℚ i) : n → ℂ :=
  fun a => r.basis.repr x a

def columns (r : Frame X i n) (x : m → X.H ℚ i) : Matrix n m ℂ :=
  Matrix.of fun a b => r.coord (x b) a

def pullMap (r : Frame X i n) (s : Frame Y i m) (f : X.alg ⟶ Y.alg) :
    Matrix n m ℂ :=
  r.columns fun a => pullH ℚ (f.an SP.qc) i (s.basis a)

def cupMap (r : Frame X i n) (s : Frame X j m) (b : Frame X k p)
    (h : i + j = k) : Matrix p (n × m) ℂ :=
  b.columns fun u => cupH h (r.basis u.1) (s.basis u.2)

def crossMap (r : Frame X i n) (s : Frame Y j m) (b : Frame (X.prod Y) k p)
    (h : i + j = k) : Matrix p (n × m) ℂ :=
  b.columns fun u => external X Y h (r.basis u.1) (s.basis u.2)

def oneMap (r : Frame X 0 n) : Matrix n Unit ℂ :=
  r.columns fun _ => constClass X.pt 1

/-- PD-dual bases, using `ω` as top basis. Thus tracing `x ∪ y` along X
extracts coefficients in the first basis using the second on the right. -/
def DualTo [DecidableEq n] (r : Frame X i n) (b : Frame X j n)
    (h : i + j = 2 * X.dim) (ω : X.H ℚ (2 * X.dim)) : Prop :=
  ω ≠ 0 ∧
    ∀ a c : n, cupH h (r.basis a) (b.basis c) = if a = c then ω else 0

/-- Class with Künneth coefficients `f` on the (i,j)-piece, and zero otherwise.
In the correspondence theorem the basis `b` is PD-dual to the source basis. -/
def kernelClass [Fintype n] [Fintype m] (b : Frame X i n) (s : Frame Y j m)
    (f : Matrix m n ℚ) : (X.prod Y).H ℚ (i+j) :=
  ∑ u : n × m, f.vec u • external X Y rfl (b.basis u.1) (s.basis u.2)

end Frame

def PreservesComponents : Prop :=
  ∀ (X Y : SP) (k i : ℤ),
    ∃ p : Module.End ℚ ((X.prod Y).H ℚ k),
      (∀ ⦃a b : ℤ⦄ (h : a+b=k) x y,
        p (external X Y h x y) = if i=a then external X Y h x y else 0) ∧
      ∀ x ∈ (X.prod Y).motivated k, p x ∈ (X.prod Y).motivated k

/-- Availability and relations of the geometric building blocks. -/
structure Blocks : Prop extends FrameFacts where
  of_basis {X : SP} {i : ℤ} {n : Type} (b : Basis n ℚ (X.H ℚ i)) :
    ∃ r : Frame X i n, r.basis = b
  trace (X : SP) : Nonempty X.Trace
  range (X : SP) (i : ℤ) (h : i < 0 ∨ 2 * (X.dim : ℤ) < i) :
    Subsingleton (X.H ℚ i)
  product_basis {X Y : SP} {n m : ℤ → Type}
      (a : ∀ i, Basis (n i) ℚ (X.H ℚ i))
      (b : ∀ i, Basis (m i) ℚ (Y.H ℚ i)) (k : ℤ) :
    ∃ c : Basis (Σ i, n i × m (k-i)) ℚ ((X.prod Y).H ℚ k),
      ∀ i x y, c ⟨i, x, y⟩ = external X Y (by omega) (a i x) (b (k-i) y)
  pd {X : SP} {i j : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : Frame X i n) (h : i + j = 2 * X.dim)
      {ω : X.H ℚ (2 * X.dim)} (hω : ω ≠ 0) :
    ∃ b : Frame X j n, r.DualTo b h ω
  pull {X Y : SP} {i : ℤ}
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (r : Frame X i n) (s : Frame Y i m) (f : X.alg ⟶ Y.alg) (t : ℤ) :
    (s.piece t).IsHom (r.piece t) (r.pullMap s f)
  cup {X : SP} {i j k : ℤ}
      {n m p : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      [DecidableEq p] [Fintype p]
      (r : Frame X i n) (s : Frame X j m) (b : Frame X k p)
      (h : i + j = k) (t u : ℤ) :
    ((r.piece t).tens (s.piece u)).IsHom (b.piece (t+u)) (r.cupMap s b h)
  cross {X Y : SP} {i j k : ℤ}
      {n m p : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      [DecidableEq p] [Fintype p]
      (r : Frame X i n) (s : Frame Y j m) (b : Frame (X.prod Y) k p)
      (h : i + j = k) (t u : ℤ) :
    ((r.piece t).tens (s.piece u)).IsHom (b.piece (t+u)) (r.crossMap s b h) ∧
      Injective (r.crossMap s b h).mulVec
  one {X : SP} {n : Type} [DecidableEq n] [Fintype n] (r : Frame X 0 n) :
    (RSys.unit qbar Op).IsHom (r.piece 0) r.oneMap ∧ Bijective r.oneMap.mulVec
  dual {X : SP} {i j : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      {r : Frame X i n} {b : Frame X j n} {h : i + j = 2 * X.dim}
      {ω} (pd : r.DualTo b h ω) (t : ℤ) :
    (r.piece t).dual.IsHom (b.piece (X.dim - t)) 1

/-- Morphisms in terms of motivated correspondences. -/
structure Correspondences : Prop where
  odd (X : SP) (i : ℤ) (h : Odd i) : X.motivated i = ⊥
  cycles {X : SP} {i t : ℤ} {n : Type} [DecidableEq n] [Fintype n]
      (r : Frame X i n) (h : i = 2 * t) (x : X.H ℚ i) :
    x ∈ X.motivated i ↔ (r.piece t).IsInvariant (r.coord x)
  weight {X Y : SP} {i j t u : ℤ}
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {r : Frame X i n} {s : Frame Y j m} {f : Matrix m n ℂ}
      (h : (r.piece t).IsHom (s.piece u) f) :
    f ≠ 0 → i - 2 * t = j - 2 * u
  kernel {X Y : SP} {i j k t u : ℤ}
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (r : Frame X i n) (s : Frame Y j m) {b : Frame X k n}
      {h : i + k = 2 * X.dim} {ω} (pd : r.DualTo b h ω)
      (wt : i - 2 * t = j - 2 * u) (f : Matrix m n ℚ) :
    (r.piece t).IsHom (s.piece u) (f.map (algebraMap ℚ ℂ)) ↔
      b.kernelClass s f ∈ (X.prod Y).motivated (k+j)
  components : PreservesComponents

/-- André motives are obtained by finite sums and retracts.
These categories are semisimple. -/
def Decomposition : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (M : ASys n), Motive M →
    M.EpiSplit ∧
      ∃ (u : FI) (V : ASys u), RSys.Pred.SumTree Atom V ∧
        ∃ i p, M.IsHom V i ∧ V.IsHom M p ∧ p * i = 1

/-- Precisely tensor generation by a single h¹. -/
def Abelians : Prop :=
  AbelianMotive ≤ Motive ∧
    ∀ {n : Type} [DecidableEq n] [Fintype n] (M : ASys n), AbelianMotive M ↔
      ∃ (A : AGp (Sp qbar)) (av : A.AbVar) (u : FI)
        (r : Frame (SP.av av) 1 u), M.GeneratedBy r.plain

/-- Over the algebraic numbers, the motivated tensor equations generate
the full ideal of the torsor, and in the abelian case this is also the ideal
of all polynomial relations of the comparison point (using entries and
inverse entries). -/
def ComparisonIdeal : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (M : ASys n), Motive M →
    Ideal.span (tensorEquations qbar M.P fun e => (M.eval e).IsInvariant) =
      GLRelations qbar M.torsor ∧
    (AbelianMotive M →
      GLRelations qbar M.torsor = GLRelations qbar {M.P})

/-- P2 cor:motivated. -/
structure MotivatedPeriod : Prop where
  blocks : Blocks
  correspondences : Correspondences
  decomposition : Decomposition
  abelians : Abelians
  comparison : AbelianComparison
  ideal : ComparisonIdeal

end OAI.NumberTheory.Transcendence.MixedTate.Andre
