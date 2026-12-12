module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreLength
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Averages

/-!
# Length under barycenter (compare D.Averages)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateBarycenter

variable [CoreLaw] [CloseLaw] [LengthLaw] [UniformLengthLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

open MeasureTheory SurfaceEnergy

lemma length_bary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {u : Ω → StateSpace A t ι} (hu : SurfaceEnergy.IsL1 μ u) {a : Bond} {S : ℝ}
      (h : ∀ᵐ z ∂μ, (u z).Close a S) :
    (SurfaceEnergy.bary μ u).Close a S ∧ Integrable (fun z => (u z).length) μ ∧
    (SurfaceEnergy.bary μ u).length = ∫ z, (u z).length ∂μ := by
  have i := (integral_length h fun _ =>
    Arena.integrable_length (hu.map (lipschitz_restrict _))).1
  obtain ⟨k,e⟩ := hu.jensen i (fun x y => x.Close a S ∧ x.length = y)
    (((isClosed_close a S).preimage continuous_fst).isClosed_eq
      ((continuousOn_length a S).comp continuous_fst.continuousOn (fun _ => id))
      continuous_snd.continuousOn)
    (by
      rintro x _ y _ ⟨p,rfl⟩ ⟨q,rfl⟩ t
      exact ⟨geoconvex_close a S p q t, length_chord p.localized q.localized _⟩)
    (h.mono fun _ hz => ⟨hz,rfl⟩)
  exact ⟨k,i,e⟩

end StateBarycenter

theorem BaryLaw.of_prerequisites [CoreLaw] [CloseLaw] [LengthLaw] [UniformLengthLaw] : BaryLaw where
  length_bary := StateBarycenter.length_bary
  length_bary1 := StateBarycenter.length_bary

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
