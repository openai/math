module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Audible
public import OAI.NumberTheory.Langlands.Schatten.Basic

/-! # Exact mixed forms on arbitrary renewal -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open CategoryTheory.Langlands

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace


open Filter Topology InnerProductSpace Schatten

attribute [local instance] InnerProductSpace.complexToReal

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
variable {d : Type} [Fintype d]

/-- An approximation in ambient with convergence of vectors and
base/diagonal degrees only. -/
structure Approaches (s : Scalar R) (v : (d → ℂ) →ₗ[ℂ] s.H)
    (A : ℕ → Diagram d R.B) : Prop where
  horizontal (n) : s.Horizontal (A n)
  rank (n) : brank (A n 0) = 1
  vectors (x) : Tendsto (fun n => s.vec (A n) x) atTop (𝓝 (v x))
  base : Tendsto (fun n => bdeg (A n 0)) atTop (𝓝 0)
  along (x : d → ℚ) :
    Tendsto (fun n => bdeg (A n (Width.diag x))) atTop (𝓝 (score v (Width.diag x)))

variable {e : Type} [Fintype e] {ι : Type} [Fintype ι]

/-- Mixed Hermitian width corresponding to two lists, the
sum of x* y plus adjoints. -/
def off (x : ι → d → ℂ) (y : ι → e → ℂ) : Matrix (d ⊕ e) (d ⊕ e) ℂ :=
  ∑ i, (dir (rightRow (y i)) (leftRow (x i)) + dir (leftRow (x i)) (rightRow (y i)))

def cost (s : Scalar R) (D : Set (Width d)) (T : Diagram d R.B)
    (A : Diagram e R.B) (x : ι → d → ℂ) (y : ι → e → ℂ) : ℂ :=
  euler bdeg (joint D Set.univ) (s.prod D Set.univ T A) (off x y)

structure Dictum (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R) (close : Bool) : Prop where
  ready : l.RunSetup m
  valid : s.Valid
  fixed : FixedClaims l m s
  quat : ∃ Q : QuatStr (m.height s close), s.skew.Fits (m.height s close).subtypeₗᵢ Q
  audible {d : Type} [Fintype d]
      {v : (d → ℂ) →ₗ[ℂ] m.height s close} {F : Parade P L G d} :
    F.Realizes l m s v → ∀ {w}, 0 < w → Audible l m s v w (F.domain w) (F.T w)
  clear_parade {d : Type} [Fintype d]
      {v : (d → ℂ) →ₗ[ℂ] m.height s close} {F : Parade P L G d} :
    F.Realizes l m s v → ∀ {w}, 0 < w → Clear m s v w (F.domain w) (F.T w)
  boosts {d : Type} [Fintype d] {v : (d → ℂ) →ₗ[ℂ] m.height s close} {w D T} :
    Audible l m s v w D T →
      (∃ T', Boosts s D T T') ∧
      ∀ T', Boosts s D T T' → Clear m s v w (completed D) T'
  approaches {d : Type} [Fintype d] {v : (d → ℂ) →ₗ[ℂ] s.H} {A} :
    Approximates m s close A 0 v →
    Approaches s v (fun n => (A n).post (m.horiz close).realize.bundleAF)
  by_peaks {d : Type} [Fintype d] {v : (d → ℂ) →ₗ[ℂ] s.H}
      {A : ℕ → Diagram d (m.horiz close).R.B} :
    (∀ n, (m.scalar s close).Horizontal (A n)) →
    (∀ n, brank (A n 0) = 1) →
    (∀ i, let x := Pi.basisFun ℂ d i
          Tendsto (fun n => s.vec ((A n).post (m.horiz close).realize.bundleAF) x)
            atTop (𝓝 (v x))) →
    (∀ y : d → ℚ,
      Tendsto (fun n => Bundle.dAbs (R := (m.horiz close).R)
        (A n (Width.diag y)) (score v (Width.diag y))) atTop (𝓝 0)) →
    Approaches s v (fun n => (A n).post (m.horiz close).realize.bundleAF)

  cost_limit {e ι : Type} [Fintype e] [Fintype ι] {w}
      {Q : QuatStr (m.height s close)}
      (q : s.skew.Fits (m.height s close).subtypeₗᵢ Q)
      {v : (e → ℂ) →ₗ[ℂ] m.height s close} {A}
      (ap : Approaches s ((m.height s close).subtype.comp v) A)
      (b : ι → m.height s close) (y : ι → e → ℂ)
      (hw : 0 < w) :
    let B := ∑ i, rankOne ℝ (v (y i)) (b i)
    (IsHS B ∧ IsHS (Q.proj B) ∧ Q.Commutes (Q.proj B) ∧
      ∀ C, IsHS C → Q.Commutes C →
        hsNorm (B - C)^2 = hsNorm (B - Q.proj B)^2 + hsNorm (Q.proj B - C)^2) ∧
      ∀ N ∈ 𝓝 ((-4*hsNorm (Q.proj B)^2 : ℝ) : ℂ),
      ∀ᶠ n in atTop,
        ∀ {d : Type} [Fintype d] (u : (d → ℂ) →ₗ[ℂ] m.height s close) (D T),
          Clear m s u w D T →
            ∀ x : ι → d → ℂ, u ∘ x = b → cost s D T (A n) x y ∈ N
  cost_eq {d e ι : Type} [Fintype d] [Fintype e] [Fintype ι] {w D T}
      {u : (d → ℂ) →ₗ[ℂ] m.height s close}
      (c : Clear m s u w D T) {A} (h : s.Horizontal A)
      (x : ι → d → ℂ) (y : ι → e → ℂ) (W : Width (d ⊕ e))
      (p : W.complex.val = off x y) :
    let X := s.prod D Set.univ T A
    IsBox s.target (tensorBi _) D Set.univ T A X ∧
      W ∈ joint D Set.univ ∧ cost s D T A x y = bdeg (X W)

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
