module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pennant
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.High
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PennantProof

/-!
# Altitude runway

At a rank-one shape, high ordnance can realize all fans.
On each solid fort, all the peak stages have both the weak
lift property and the pennant equation. As elsewhere, we
need the threshold uniform in the fan.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Tangent

variable {R : Roster} {S : Shape R}

structure Ordnance.Runway (A : Ordnance S) : Prop where
  epoch {ν} : A.D.Average ν → Nonempty A.Epoch
  fort (f) : ∃ F : A.Fort f, F.Solid
  lift {f} {F : A.Fort f} : F.Solid → ∀ i, (F.X i).Lift
  pennant {f} {F : A.Fort f} : F.Solid → ∀ i, (F.X i).Pennant

lemma Shape.eventually_runway
    {r : Reservoir} (flows : r.Flows)
    (law : CotangentLaw) (rule : CoordinateRule R.k)
    (rise : RiseHeightAPI S) (fort : FortAPI S) (h : S.RankOne) :
    ∀ᶠ A in S.ordHigh, A.Runway := by
  obtain ⟨n,L⟩ := rise.high h
  obtain ⟨m,F⟩ := fort.high
  filter_upwards [S.eventually_ge (r.min S), S.eventually_ge n, S.eventually_ge m]
    with A d dl df
  exact {
    epoch := fun a => (flows.issue A _ h d a).nonempty
    fort := F A df
    lift := fun g i => L dl _ (g.dorsal i)
    pennant := fun g i => Ordnance.PeakBody.pennant _ law rule h (g.coordinates i) }

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
