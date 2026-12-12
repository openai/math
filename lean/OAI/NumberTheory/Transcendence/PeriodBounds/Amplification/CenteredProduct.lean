module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Center

/-!
# The product rule applied to centered tensor products

For data in two whole amplifications, the hole fee is additive
under tensor product (even assuming centering only on the left).
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole
open Supply SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Presentation ThermalPrice

class Tips : Prop where
  wet : InterpolationSystem
  add [InterpolationSystem] {ι : Type} {b : ChargeScale ι} {s : ι → Side} {e : ∀ i, Thermal (b.t i)}
    {S : Mask (Safe b.arch)} [Mask.Full S]
    {L : Nook (.arch b s e) S} {d : CentroidCosts.Centroid (Hall (.arch b s e))} {p : Centers L d}
    (cp : Centering p)
    {I J K : L.D → Type 1} {f : Rename I K} {g : Rename J K} (t : Separate f g)
    {A B : Safe b.arch}
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {H : Type} [Finite H] {P : H → Port T} (legal : Legal P)
    (x : H → Whole (.arch b s e) L I A) (y : H → Whole (.arch b s e) L J B)
    (left : ∀ i, p.cen (x i) = 0) :
    fee P (fun i => (table (.arch b s e) L).tensor t (x i) (y i)) = fee P x + fee P y

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole
