module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rig
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData
public import OAI.Analysis.PermutationMatrix

/-!
# Taylor gates en famille

*Arithmetic estimates* H.4, K.3. TR.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric TopologicalSpace Equiv Filter Topology

variable {I : Type}
  {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → U}

/-- Family of Taylor gates, allowing moving endpoints with the given limits.
A common badge witnesses uniformity for the frames.
`d` is the mode count; intermediate truncation length is `c₁` times this. -/
def Written (m : ValuedScale I) (A : Safe m) (r : Roof p) (x y : r.T)
    (d : I → ℕ) (c₁ : ℕ) (ρ : deck r.b → ∀ i, Perm (A i))
    (M : ∀ i, Matrix (A i × Fin (d i)) (A i × Fin (d i)) ℂ) : Prop :=
  ∃ (b : Badge r) (normed : Bool) (x' y' : I → r.T),
    Tendsto x' m.U (𝓝 x) ∧ Tendsto y' m.U (𝓝 y) ∧ ∀ᶠ i in m.U,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (F : r.T → Matrix (A i) V ℂ) (G : r.T → Matrix V (A i) ℂ),
        b.Covers (fun γ => (ρ γ i).pmat ℂ) F G ∧
        M i = step r (d i) (c₁ * d i) normed (x' i) (y' i) F G

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
