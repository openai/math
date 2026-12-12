module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedDefect

/-!
# MeshGluing consequences for defects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u

structure Records (X : Type u) [MetricSpace X] [WSpace X] [Space X] : Prop where
  owed {ι : Type} [Finite ι] {p : Scroll X ι}
    (h : p.Sewn) {L} (hf : FaceLip L p.f) : ∃ d, p.Owes d
  bound {ι : Type} [Finite ι] {p : Scroll X ι}
    {d : ℝ} (h : p.Owes d) :
    |d| ≤ ∑' i, mapArea (p.f i) patch
  unique {ι : Type} [Finite ι] {p : Scroll X ι}
    {a b : ℝ} (ha : p.Owes a) (hb : p.Owes b) : a = b
  rev {ι : Type} [Finite ι] {p : Scroll X ι}
    {d : ℝ} (h : p.Owes d) : p.rev.Owes (-d)
  comp {ι κ : Type} [Finite ι] [Finite κ] {p : Scroll X ι}
    {d : ℝ} (h : p.Owes d) (k : κ ≃ ι) : (p.comp k).Owes d
  plus {ι κ : Type} [Finite ι] [Finite κ] {p : Scroll X ι} {q : Scroll X κ}
    {a b : ℝ} (ha : p.Owes a) (hb : q.Owes b) :
    (p.plus q).Owes (a + b)

class Register : Prop where
  records (X : Type u) [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] : Records X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
