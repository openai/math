module

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.Curves.Cover.RET
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Disk
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Topology.Homotopy.Lifting


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cover

open Continuation Kernel MatrixApprox Arith
open scoped Classical Kronecker

variable {k : Type} [Field k] {L : Line k} {A : Cover L}
variable {ρ : k →+* qbar} {x y : qbar}

/-- The type of basic step matrices from x to y: acts on jets of sheets,
order of coordinates as in `Continuation.System.fullG`. -/
abbrev StepMat (A : Cover L) (ρ : k →+* qbar) (x y : qbar) (m : ℕ) :=
  Matrix (A.Fiber ρ y × Fin m) (A.Fiber ρ x × Fin (len m 1)) qbar

/-- The sheet permutation given by monodromy along a path, labeling
the endpoint fibers algebraically via σ. -/
def stepPerm {φ : k →+* ℂ} {z w : U (L.poles φ)}
    (hc : IsCoveringMap (A.proj φ)) {σ : qbar →+* ℂ} (hσ : σ.comp ρ = φ)
    (hx : σ x = z) (hy : σ y = w) (p : πpath z w) :
    A.Fiber ρ x ≃ A.Fiber ρ y :=
  A.mapFiberOf σ hσ hx |>.trans (A.projFiber φ z).symm
    |>.trans (Equiv.ofBijective _ (hc.monodromy_bijective p))
    |>.trans (A.projFiber φ w)
    |>.trans (A.mapFiberOf σ hσ hy).symm

variable {m : ℕ}

/-- Archimedean description. At each embedding we can model the step,
modulo low rank, by full transfer in a moderate system of O(#sheets) size
whose underlying transport restricts between the endpoint fibers to
ordinary monodromy. No approximation in this description itself. -/
def StepModel (S : StepMat A ρ x y m) (r C : ℝ)
    (σ : qbar →+* ℂ) {φ : k →+* ℂ} (hc : IsCoveringMap (A.proj φ)) (hσ : σ.comp ρ = φ)
    (z : ℕ → U (L.poles φ)) (hx : σ x = z 0) (hy : σ y = z 1) : Prop :=
  ∃ (n : ℕ) (s : System (L.poles φ) (Fin n))
    (a : Matrix (Fin n) (A.Fiber ρ x) ℂ)
    (b : Matrix (A.Fiber ρ y) (Fin n) ℂ),
    n ≤ C * (A.deg : ℝ) ∧
    (∀ (p : πpath (z 0) (z 1)) i j,
      (b * s.T p * a) i j = if stepPerm hc hσ hx hy p j = i then 1 else 0) ∧
    MatSmall (C * Real.log (A.deg + 2)) a ∧
    MatSmall (C * Real.log (A.deg + 2)) b ∧
    (∀ {t u} (R : ℝ), 0 ≤ R → InCore (Real.exp R) t → InCore (Real.exp R) u →
      ∀ p : πpath t u, MatSmall (C * (Real.log (A.deg + 2) + R)) (s.T p)) ∧
    LowRank r (S.map σ - s.fullG m 1 z a b)

/-- Estimates for one step. The finite-place hypothesis spells out the relevant
disk (in use, the same disk for a whole chain). The disk matching equivalence exists
there by `DiskKit`, given the hypotheses in `StepKit`. -/
structure GoodStep (S : StepMat A ρ x y m) (g : ℕ) (r H C : ℝ) : Prop where
  height : affineHeight (fun t : _ × _ => S t.1 t.2) ≤ H
  arch (σ : qbar →+* ℂ) {φ : k →+* ℂ} (hc : IsCoveringMap (A.proj φ)) (hσ : σ.comp ρ = φ)
      (z : ℕ → U (L.poles φ)) (hx : σ x = z 0) (hy : σ y = z 1) :
    StepModel S r C σ hc hσ z hx hy
  disk {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
      [IsAlgClosed Ω] [CharZero Ω]
      {σ : qbar →+* Ω} {e : A.Fiber ρ x ≃ A.Fiber ρ y} (he : A.IsDiskEquiv σ e)
      (hg : ‖(g : Ω)‖ = 1) (hx : ‖σ x‖ ≤ 1)
      (hd : ∀ z, ‖z - σ x‖ < 1 → L.d.eval₂ (σ.comp ρ) z ≠ 0)
      {t : ℝ} (ht : 0 < t) (hy : ‖σ y - σ x‖ ≤ Real.exp (-t)) :
    Near r (-t * m) (S.map σ)
      ((Matrix.of fun i j => if e j = i then 1 else 0) ⊗ₖ
        translateMat m (len m 1) (σ y - σ x))


/-- Low-height sheet step. Fix the punctured line and a finite set Z of centers.
Constants do not depend on the cover, degree, length or ε. -/
class StepKit : Prop where
  steps {k : Type} [Field k] [CharZero k] (L : Line k) (ρ : k →+* qbar)
      (Z : Finset qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {A : Cover L} {T : Cover (L.map ρ)},
      0 < A.deg → (A.map ρ).SplitBy T → T.Regular →
      ∀ x ∈ Z, L.d.eval₂ ρ x ≠ 0 → ∀ y ∈ Z, L.d.eval₂ ρ y ≠ 0 →
      ∀ (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ S : StepMat A ρ x y m, GoodStep S T.deg (A.deg * (C + ε * m))
        (C * m * Real.log (A.deg + T.deg + 2) / ε) C

end OAI.NumberTheory.Transcendence.Curves.Cover
