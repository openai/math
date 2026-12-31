module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.LabBench
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
public import OAI.NumberTheory.Langlands.Probe.Model

/-!
# Criterion for recovery of fares by tilted phase losses
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG

variable {ι : Type} {L : Lab ι} {C D : DGCat.{0}} [Stable C] [Stable D]

structure Tilt (P : L.Chart C.triCat) (d : ℕ) (Q : Price D.triCat) (F : Strict C D)
    (z : ι → ℂ) (b : ι → ℝ) : Prop where
  mem : z ∈ L.ctube
  pos : L.Pos b
  charge (X) : Q.Z (F.obj X) = MvPolynomial.eval (-z) (P.χ X)
  ge {τ : ℂ} (hτ : 0 < τ.im) {p X} :
    (P.price (z + τ • rc b)).Ge p X → Q.Ge (p - d * Probe.angle τ 0) (F.obj X)
  low {τ : ℂ} (hτ : 0 < τ.im) {p X} :
    (P.price (z + τ • rc b)).Low p X → Q.Low (p + d * (1-Probe.angle τ 0)) (F.obj X)
  cost (c : ℝ) : 0 < c → ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℂ, 0 < τ.im → |τ.re| ≤ c * τ.im →
    ∀ X, Q.mass (F.obj X) ≤ K * (P.price (z + τ • rc b)).mass X

class TiltLaw : Prop where
  fare {ι : Type} [Finite ι] {L : Lab ι} {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : L.Chart C.triCat} {d e : ℕ} {Q : Price D.triCat} {F : Strict C D} {z b} :
    P.Bench d → Tilt P e Q F z b → ∀ X, Q.fare (F.obj X) = P.fare z X

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
