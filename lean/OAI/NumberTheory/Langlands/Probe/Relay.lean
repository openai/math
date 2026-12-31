module

public import OAI.NumberTheory.Langlands.Probe.Model
public import OAI.NumberTheory.Langlands.Price.MapBounded

/-!
# Relaying coefficient evaluation estimates
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

variable {ι : Type} {C D A B : TriCat.{0}}

/-- Relay estimates between two pricing situations of common dimensions.
Often the evaluations are intertwined by a fixed functor on coefficients,
and the bounds come directly from that functor. -/
structure Relay (Γ : (ι → ℚ) → C ⥤ A) (Δ : (ι → ℚ) → D ⥤ B)
    (P : Price A) (Q : Price B) (F : C ⥤ D) (a b : ℝ) : Prop where
  ge {x X p} : P.Ge p ((Γ x).obj X) → Q.Ge (p-a) ((Δ x).obj (F.obj X))
  low {x X p} : P.Low p ((Γ x).obj X) → Q.Low (p+b) ((Δ x).obj (F.obj X))
  mass (x) : ∃ K : ℝ, 0 < K ∧ ∀ X, Q.mass ((Δ x).obj (F.obj X)) ≤ K * P.mass ((Γ x).obj X)

/-- Consequence sought by comparison. -/
structure Reached (V : Price C) (W : Price D) (F : C ⥤ D) (a b : ℝ) : Prop where
  high {X p} : V.High p X → W.High (p-a) (F.obj X)
  low {X p} : V.Low p X → W.Low (p+b) (F.obj X)
  mass : ∃ K : ℝ, ∀ X, W.mass (F.obj X) ≤ K * V.mass X

end OAI.NumberTheory.Langlands.Probe
