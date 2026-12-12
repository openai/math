module

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.PowerSeries

/-!
# Polynomial amplification of frame systems

An internal degree-budgeted version of `View.rep` (for a single degree).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
open Curves Continuation MatrixApprox
open Real (exp)

/-- Generic matrix. -/
def vars (J : Type) : Matrix J J (MvPolynomial (J × J) ℤ) :=
  Matrix.of (fun i j => MvPolynomial.X (i,j))

structure Amp (J Y : Type) [DecidableEq J] [Fintype J] [DecidableEq Y] [Fintype Y] (D : ℕ) where
  rep {R : Type} [CommRing R] : Matrix J J R →* Matrix Y Y R
  map_rep {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix J J R) :
    (rep M).map φ = rep (M.map φ)
  degree (i j : Y) : (rep (vars J) i j).totalDegree ≤ D
  small {R : Type} [SeminormedCommRing R] [NormOneClass R]
    {M : Matrix J J R} {a : ℝ} (ha : 0 ≤ a) (h : MatSmall a M) :
    MatSmall (D * (1+a)) (rep M)
  card : Fintype.card Y ≤ exp D

namespace Amp

variable {J Y : Type} [DecidableEq J] [Fintype J] [DecidableEq Y] [Fintype Y] {D : ℕ}
  (W : Amp J Y D)

lemma taylor {x : ℂ} {F : ℂ → Matrix J J ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun z => F z i j) x) (i j : Y) :
    AnalyticAt ℂ (fun z => W.rep (F z) i j) x ∧
    taylorSeries x (fun z => W.rep (F z) i j) =
      W.rep (Matrix.of (fun i j => taylorSeries x (fun z => F z i j))) i j := by
  let A := analyticAtSubalgebra x
  let M : Matrix J J A := Matrix.of fun i j => ⟨_, h i j⟩
  have hrep : (fun z => W.rep (F z) i j) = (W.rep M i j).val := by
    funext z
    exact congrFun (congrFun (W.map_rep
      ((Pi.evalRingHom (fun _ : ℂ => ℂ) z).comp A.val.toRingHom) M).symm i) j
  rw [hrep]
  exact ⟨(W.rep M i j).property,
    congrFun (congrFun (W.map_rep (taylorSeriesHom x).toRingHom M) i) j⟩

variable {P : Finset ℂ}

def system (S : System P J) : System P Y where
  T p := W.rep (S.T p)
  refl x := by rw [S.refl, map_one]
  trans p q := by rw [S.trans, map_mul]
  analytic x i j := (W.taylor (S.analytic x) i j).1
  analytic_rev x i j := (W.taylor (S.analytic_rev x) i j).1

lemma system_H (S : System P J) (x) :
    (W.system S).H x = W.rep (S.H x) :=
  Matrix.ext fun i j => (W.taylor (S.analytic x) i j).2

lemma system_I (S : System P J) (x) :
    (W.system S).I x = W.rep (S.I x) :=
  Matrix.ext fun i j => (W.taylor (S.analytic_rev x) i j).2

open Arith
open scoped PowerSeries MvPolynomialNorm

lemma height {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {F : Matrix J J K⟦X⟧} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, affineHeight (jetCoeffs n (Function.uncurry F)) ≤ C * (n+1))
    (n : ℕ) :
    affineHeight (jetCoeffs n (Function.uncurry (W.rep F))) ≤
      D + D + n + (D*C + C*n*(1+Real.log D)) := by
  let φ : MvPolynomial (J × J) ℤ →+* K⟦X⟧ :=
    (MvPolynomial.aeval (Function.uncurry F)).toRingHom
  have hf : (vars J).map φ = F := Matrix.ext fun i j => MvPolynomial.aeval_X ..
  rw [← hf, ← W.map_rep]
  refine affineHeight_jetCoeffs_aeval_linear n (x := Function.uncurry F)
    (p := Function.uncurry (W.rep (vars J))) hC
    (fun m _ => by linarith [h m]) (fun i => W.degree i.1 i.2) (by positivity) ?_
  have h0 : MatSmall 0 (vars J) := fun i j => by simp [vars]
  intro i
  simpa [Function.uncurry] using W.small le_rfl h0 i.1 i.2

end Amp

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
