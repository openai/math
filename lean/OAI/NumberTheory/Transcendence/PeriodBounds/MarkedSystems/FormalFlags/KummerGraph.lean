module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.KummerFamily
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Graphs

/-!
# Kummer family supplement to graph lemma

*Arithmetic estimates* L19601–2: the scalars as log ratios in a family of Kummer extensions.
Here pin the family itself (hedging this phrase of the proof summary).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

namespace KummerGraph

open GeometricFamilies Module OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer Groups Filter
open scoped _root_.Topology

variable {K : IntermediateField ℚ ℂ} {H : Hall}

/-- Series of the difference z−z₀ along a holomorphic arc at a marking. -/
def Played (z : C(H.Mark, ℂ)) (s : H.Mark) (t : K⟦X⟧) : Prop :=
  ∃ (v : ℂ → H.Mark), v 0 = s ∧
    (∀ᶠ w in 𝓝 (0 : ℂ),
      ContinuousAt v w ∧ ∀ r, AnalyticAt ℂ (fun a => H.eval (v a) r) w) ∧
    AnalyticAt ℂ (fun a => z (v a) - z s) 0 ∧
    taylorSeries 0 (fun a => z (v a) - z s) =
      PowerSeries.map (algebraMap K ℂ) t

def Extension (M : Panel 2 H (Fin 2)) : Prop :=
  ∃ (j : (Panel.tate 2 H 0).Map M) (p : M.Map (Panel.tate 2 H (-1))),
    j.Mono ∧ Function.Exact j.β.mulVec p.β.mulVec ∧ p.Epi

def Family (K : IntermediateField ℚ ℂ) (S : Set K⟦X⟧) : Prop :=
  ∃ (H : Hall) (y : H.Aˣ) (z : C(H.Mark, ℂ)) (M : Panel 2 H (Fin 2)), ∃ m d,
    IsUnit ((y : H.A) - 1) ∧
    Source (Global.pair y) ∧ M.Presented ∧
    KummerRealization y z M m d ∧
    (∀ s, PeriodLemmas.Kummer.Log (H.seat (H.loc s)) y (z s)) ∧
    Extension M ∧
    ∃ (s : H.Mark) (r : ℚ), z s = r * tatePeriod ∧
    ∃ t : K⟦X⟧, t ≠ 0 ∧ Played z s t ∧ ∀ a ∈ S, Played z s (a * t)

def Supply (liberal : Bool) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ S, GraphSet liberal S ∧ FromLogRatios S ∧ Family K S

end KummerGraph

/-- `Graphs.supply` with the actual family of Kummer extensions. -/
class KummerGraph : Prop where
  supply (liberal : Bool) (K : IntermediateField ℚ ℂ) [IsAlgClosed K]
      (h : Algebra.trdeg ℚ K < Cardinal.aleph0) :
    KummerGraph.Supply liberal K

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
