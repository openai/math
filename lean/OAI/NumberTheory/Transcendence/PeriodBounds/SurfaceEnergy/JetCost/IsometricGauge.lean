module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Stability


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation CAT Circuit SurfaceEnergy.JetCost GateCosts

variable {ι : Type} {b : ChargeScale ι}
variable [InterpolationSystem] {s : ι → Side} {p : ∀ i, Thermal (b.t i)}

private lemma whirr {X : Safe b.arch → Type 1}
    [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
    (e : ∀ A, X A → Stable (Cell (b.env s p)) A.post)
    (he : ∀ A, Hosted (e A))
    (hr : ∀ A (g : A ⇝ A) (x : X A), e A (run g x) = run g.toDoor (e A x)) :
    Measured X where
  major {A} f hf g hg x y c h := by
    let v : C(Circle, Stable (Cell (b.env s p)) A.post) :=
      ⟨_, (he A).isometry.continuous.comp x.continuous⟩
    let u : C(Circle, Stable (Cell (b.env s p)) A.post) :=
      ⟨_, (he A).isometry.continuous.comp y.continuous⟩
    rw [← (he A).isometry.dist_eq, hr, (he A).wMap.map x v (fun _ => rfl),
      (he A).wMap.map y u (fun _ => rfl)]
    refine Disk.Gauge.major f hf (fun z => (g z).toDoor) hg v u c fun z q k => ?_
    change dist (run _ (e A (x q))) (e A (y q)) ≤ _
    rw [← hr, (he A).isometry.dist_eq]
    exact h z q k

variable {S : Mask (Safe b.arch)} [Mask.Full S]

instance : Measured (AuxiliaryCompletion (.arch b s p) S) :=
  whirr (fun _ => AuxiliaryCompletion.cell) (fun _ => AuxiliaryCompletion.hosted) (fun _ => AuxiliaryCompletion.cell_run)

instance : Measured (Dome (.arch b s p) S) :=
  whirr (fun _ x => AuxiliaryCompletion.cell x.val) (fun _ => Dome.hosted) (fun _ _ _ => rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds
