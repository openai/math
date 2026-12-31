module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Parallel
public import OAI.NumberTheory.Langlands.EN.Lift
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI

/-!
# Passive recorders from thick lifts, generic only
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight
open EN

/-- At any positive passive rate, any resizing of a thick lifted stage
has a generic recorder. -/
class ParallelBase : Prop where
  recorder
    {V : Type} {n : V → ℝ}
    {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS.Stage C n}
    {W : World Thick.kit V} [WorldLaw W] {F}
    (L : Lift W S F)
    {Gs : ℕ → Geo finiteKit} [∀ j, IsCone (Gs j)]
    (m : GeoUL Thick.family.lens thickDiv Gs W.gen)
    (rate : ∀ j A, (Gs j).rate A = logCard A)
    {k : ℝ} (f : LMS.Resize (S := S.G) 0 k T.G)
    (hd : ∀ {A} (x : S.G A), S.ht.d x = 0 → T.ht.d (f x) = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Nonempty (Recorder T ρ)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
