module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Pair
public import OAI.NumberTheory.Langlands.ScoreRep
public import OAI.NumberTheory.Langlands.Tits.TPair
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Upstream results for velocities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Filter MeasureTheory GaloisReciprocity GaloisReciprocity.Gr
open scoped Topology

/-- Package a measure for weak convergence. -/
def asFinite {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    FiniteMeasure α := ⟨μ, inferInstance⟩

section

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
  {U : UFrame I}

/-- Strong-representative rules at a lattice ultralimit with unit scale. -/
structure RepLaws (R : RankLimit U L 1 M) : Prop where
  has {D : ∀ i, Score2 (L i)} : Bins.Approx U D → ∃ F, R.Rep D F
  add {D E F G} : R.Rep D F → R.Rep E G → R.Rep (D + E) (F + G)
  pair {D E F G} : R.Rep D F → R.Rep E G →
    Tendsto (fun i => (D i).pair (E i)) U.f (𝓝 (F.pair G))
  dist {D E F G} : R.Rep D F → R.Rep E G →
    Tendsto (fun i => dist (D i) (E i)) U.f (𝓝 (dist F G))
  law {D F} : R.Rep D F →
    Tendsto (fun i => asFinite (D i).law)
      U.f (𝓝 (asFinite F.law))
  pairLaw {D E F G} : R.Rep D F → R.Rep E G →
    Tendsto (fun i => asFinite ((D i).pairLaw (E i)))
      U.f (𝓝 (asFinite (F.pairLaw G)))

end

/-- Modular interface; proof via upstream results. -/
class VelocityKit : Prop where
  rep {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
      [∀ i, CutOK (L i)] {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
      {U : UFrame I}
      (R : RankLimit U L 1 M) : RepLaws R
  tangent {X : Type} [MetricSpace X] [CAT0 X] (p : X) (ξ η : Tits X) :
    Tendsto (fun t => -ξ.busemann p (η.ray p t) / t) (𝓝[>] 0) (𝓝 (ξ.tpair η p)) ∧
    ∃ d, Tendsto (fun t => dist (ξ.ray p t) (η.ray p t) / t) (𝓝[>] 0) (𝓝 d) ∧
      d ^ 2 = dist ξ 0 ^ 2 + dist η 0 ^ 2 - 2 * ξ.tpair η p
  upper {X : Type} [CompleteLattice X] [Ranked X] [CutOK X] {Y : Score2 X}
      {b : Bins} {t : ℝ} (hm : rk (⊤ : X) = 1) (fit : b.Fits Y.toScore) (ht : 0 < t)
      (D E : Score2 X) :
    b.grDist Y D E ≤ Bins.rayDist Y D E t + 2 * b.mesh / t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
