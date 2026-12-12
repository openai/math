module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Variation

/-!
# Additional calibrations for horizontal objects

Complex total space over a disk; convergence reflecting strictness;
empty sum and tensor product.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

open AlgebraicGeometry CategoryTheory Topology

namespace Family

variable {d : ℕ} (F : Family qbar d) (σ : qbar →+* ℂ)

abbrev ground := Sp.map (algebraMap qbar F.R)

/-- Base, complex fiber via σ. -/
abbrev BasePoints := F.ground.An (Sp.pt σ)

/-- Variety, complex fiber via σ. -/
abbrev ComplexPoints := (F.space.π ≫ F.ground).An (Sp.pt σ)

def parameter (x : F.BasePoints σ) := x.val.toRingHom F.u

def parameterOf (x : F.ComplexPoints σ) := (F.space.π.pt x.val).toRingHom F.u

structure ProbePicture : Prop where
  range : Set.range (F.parameter σ) = {z | F.D.eval₂ σ z ≠ 0}
  chart : IsOpenEmbedding (F.parameter σ)
  continuous : Continuous (F.parameterOf σ)
  picture (U : Set ℂ) (p : F.Probe σ U) :
    ∃ e : ((SFT.anProbe p.probe).obj F.space) ≃ₜ
        {x : F.ComplexPoints σ // F.parameterOf σ x ∈ U},
      ∀ x, (e x).val.val = x.val.1 ∧ F.parameterOf σ (e x).val = x.val.2.val

end Family

open PowerSeries

/-- Additional calibrations. -/
structure Links : Prop where
  probe {d : ℕ} (F : Family qbar d) (σ : qbar →+* ℂ) : F.ProbePicture σ
  disk (p : ℕ) [Fact p.Prime] (i : qbar →+* PadicAlgCl p) (a : PowerSeries qbar) :
    Strict i a → ∃ r : ℝ, 1 < r ∧ ∀ z, ‖z‖ ≤ r →
      HasSum (fun k => i (coeff k a) * z ^ k) (sval i a z)
  zero (O : Openings) : O.Valid → O.packs (1 : Pack Empty)
  one (O : Openings) : O.packs (1 : Pack Unit)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Law

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

lemma identity_chart (σ : qbar →+* ℂ) (z : ℂ) :
    Chart (n := n) ⟨1,0⟩ 1 σ z (fun _ => 1) := by
  refine ⟨?_, fun _ _ => analyticAt_const, ?_, ?_⟩
  · simp [ordinary]
  · simp
  · exact Filter.Eventually.of_forall fun _ => ⟨1, by simp⟩

lemma identity_law : Accepts (n := n) ⟨1,0⟩ 1 :=
  ⟨one_ne_zero,fun σ z _ => ⟨_, identity_chart σ z⟩⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Law
