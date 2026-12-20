module
public import OAI.NumberTheory.RankCircuits.Place
public import OAI.NumberTheory.RankCircuits.NSA.StdPart
public import OAI.NumberTheory.RankCircuits.Grid.Matrix
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

/-- Spectator size requirement: log size infinitesimal compared with precision. -/
class Fits (S : NSA.Obj.{0}) (n : ℕˢ) : Prop where
  large : 1 ≺ (n : ℝˢ)
  small : hlog (hcard S) ≺ (n : ℝˢ)

@[internal] def opObj (S : NSA.Obj.{0}) (K G : Type) [Field K] : NSA.Obj :=
  HMatrix S S (MonoidAlgebra K G)

abbrev Op (S : NSA.Obj.{0}) (K G : Type) [Field K] := (opObj S K G).El

namespace Op

variable {S : NSA.Obj.{0}} {K G : Type} [Field K]

@[internal] def coeff (A : Op S K G) (i j : S) (g : Hy G) : Hy K :=
  ★((A i j).coeff g)

theorem ext {A B : Op S K G} : (∀ i j g, A.coeff i j g = B.coeff i j g) → A = B := by
  standardize
  intro h
  ext
  exact h ..

instance [HIdx S] [Group G] : Ring (Op S K G) :=
  show Ring (HMatrix S S (MonoidAlgebra K G)) from inferInstance

/-- Integral at all finite places. -/
@[internal] def Integral (A : Op S K G) : Prop :=
  ★(∀ i j g, IsIntegral ℤ ((A i j).coeff g))

/-- Integral at one finite place. -/
@[internal] def IntegralAt {p : Nat.Primes} (v : FinEmb K p) (A : Op S K G) : Prop :=
  ★(∀ i j g, ‖v ((A i j).coeff g)‖ ≤ 1)

/-- Log house bound. -/
@[internal] def Bdd (A : Op S K G) (c : ℝˢ) : Prop :=
  ★(∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c)

/-- Least nonnegative log house bound. -/
@[internal] def logHouse (A : Op S K G) : ℝˢ :=
  ★(sInf {c : ℝ | 0 ≤ c ∧ ∀ i j g (v : Arch K), ‖v ((A i j).coeff g)‖ ≤ Real.exp c})

def cost (n : ℕˢ) (A : Op S K G) : ℝ := sts (A.logHouse / (n : ℝˢ))

/-- All gate coefficients supported on a given (standard) set. -/
@[internal] def Supported (A : Op S K G) (s : Set G) : Prop :=
  ★(∀ i j g, (A i j).coeff g ≠ 0 → g ∈ s)

def FiniteSupport (A : Op S K G) : Prop := ∃ s : Set G, s.Finite ∧ A.Supported s

structure Good (n : ℕˢ) (A : Op S K G) : Prop where
  supp : A.FiniteSupport
  integral : A.Integral
  bound : A.logHouse ≼ (n : ℝˢ)

structure Local {p : Nat.Primes} (v : FinEmb K p) (A : Op S K G) : Prop where
  supp : A.FiniteSupport
  integral : A.IntegralAt v

@[internal] def rename {G' : Type} (f : G → G') (A : Op S K G) : Op S K G' :=
  ★(A.map (MonoidAlgebra.mapDomain f))

variable [Group G]

/-- No gates. -/
@[internal] def Pure (A : Op S K G) : Prop := A.Supported {1}

@[internal] def ofMatrix (M : HMatrix S S K) : Op S K G :=
  ★(M.map (MonoidAlgebra.single 1))

@[internal] def matrix (A : Op S K G) : HMatrix S S K :=
  ★(A.map (fun a => a.coeff 1))

variable [HIdx S]

@[internal] def rawRank (A : Op S K G) : ℕˢ :=
  ★ᵢ[S]((A.map (fun a => a.coeff 1)).rank)

/-- Relative rank for pure operators (standard part). -/
def rank (A : Op S K G) : ℝ :=
  sts ((A.rawRank : ℝˢ) / hcard S)

@[internal] def scalar (x : Hy K) : Op S K G :=
  ★ᵢ[S](Matrix.diagonal (fun _ => MonoidAlgebra.single 1 x))

@[internal] def gate (g : G) : Op S K G :=
  ★ᵢ[S](Matrix.diagonal (fun _ => MonoidAlgebra.single g 1))

@[internal] def mask (f : IPred S) : Op S K G :=
  ★ᵢ[S](by classical exact Matrix.diagonal (fun i => if f i then 1 else 0))

@[internal] def Scalar (A : Op S K G) : Prop := ∃ x : Hy K, A = scalar x

def Rat (n : ℕˢ) (A : Op S K G) : Prop :=
  ∃ x : Hy K, x ≠ 0 ∧ Good n (scalar x : Op S K G) ∧ Good n (scalar x * A)

end Op
end OAI.NumberTheory.ShaFiniteness
