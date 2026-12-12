module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.WeightProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.SplitTateProfiles
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.PermutationRepresentations

/-!
# Monodromy and geometric approximation

Transport the split Tate state along the path. The final comparison preserves the
measurements invariant under the indicated monodromy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit TorusPaths MatrixModels Matrix OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts]

namespace ModelComparison
section
variable {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}

/-- Geometric word view. -/
abbrev view (s : MeasurementStage j) (L : ℕ) (sh : Polylogarithm.Shape) : PermutationRepresentation s L sh where
  X := s.words sh.Wire
  act m b :=
    { toFun := fun g => Equiv.arrowCongr (.refl _) (fly g)
      map_one' := by rw [map_one]; rfl
      map_mul' := by intros; rw [map_mul]; rfl }

variable {s : MeasurementStage j} {L : ℕ} {sh : Polylogarithm.Shape} (b : MeasurementData s) (w : WidthProfile)

/-- Attach cold modes. -/
abbrev coach (X : Rack) (y : b.Strip X) : b.Strip (w.rack.prod X) :=
  fun i => StateLimit.cold (b.engine i) (w.rack.post _ _) ⊠ y i

lemma run_turn (y : b.Strip (s.words sh.Wire)) (i g) :
    run ((view s L sh).toEndomorphisms w i g) (coach b w _ y i) =
      StateLimit.cold (b.engine i) (w.rack.post _ _) ⊠
      run (MeasurementData.rename (s.wordsBase sh.Wire) (s.wordsBase sh.Wire) _ _ (fly g)) (y i) := by
  rw [PermutationRepresentation.toEndomorphisms_eq_parallel, coach, run_par, run_id]
  rfl

end

open Filter Calibration

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [Fact L.Prime]
variable {s : MeasurementStage (P.job d.d)}

/-- Monodromy invariance at the last switch. -/
def Fixed (g : TwoStageEncoding B d) (x : Register s.batch s.band d.shape.Wire) : Prop :=
  ∀ h : ∀ i, GL d.shape.Wire (R L (s.band i)),
    (∀ᶠ i in s.f.V, h i ∈ d.shape.returns (g.code (s.f.n i) true) .w _) →
    LimitState.relabel (fun i => fly (h i)) x = x

variable [Recenter.Laws]

structure MonodromyApproximation (b : MeasurementData s) (g : TwoStageEncoding B d) (E : ℕ)
    (F : Sprite g.preset s) {w : WidthProfile} (y : TransportFamily (view s L d.shape) w) (U ε : ℝ) : Prop where
  thin : w.ScaleBounded (P.job d.d)
  sized : (P.job d.d).plan.Sized w.rack
  carries (arc) :
    ∀ z, b.Records (s.wordsBase _) (KummerComparison.geometricTateProfile s (d.shape.weight E) d.shape.grade) z →
    ∀ z', b.Records (s.wordsBase _) (s.m.x (g.profile E F arc)) z' →
      ∀ᶠ i in s.f.V, dist (run (y.total arc i) (coach b w _ z i)) (coach b w _ z' i) ≤ ε
  still : ∀ x, Fixed g x →
    ∀ z, b.RecordsWithin (s.wordsBase _) U x z →
      ∀ᶠ i in s.f.V, dist (run (y.last i) (coach b w _ z i)) (coach b w _ z i) ≤ ε

end ModelComparison
end OAI.NumberTheory.Transcendence.PadicSchanuel
