module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceConvergence

/-!
# Further stability pins

*Arithmetic estimates* §C.9.

* The actual costs converge on strong approximations.
  Use on either orientation to compare both at once.
* Suppose a primitive has the formula on the limit
  even in this very weak sense — on each triangle
  there is just *some* strong approximation (even for just
  one choice of test metric for that map) giving its value.
  Then it really is the ultralimit primitive;
  thus no extra hypothesis hidden when we assume
  later the formula in the full strength of `WeakStability`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

def SingleTest {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
    {U : Ultrafilter κ} {o : ∀ i, X i}
    (B : ∀ i, Form (X i)) (D : Form (UL U o)) : Prop :=
  ∀ ⦃f : ℂ → UL U o⦄ ⦃L : ℝ≥0⦄, LipschitzOnWith L f patch →
    ∃ (g : ℂ → Op) (A : ∀ i, ℂ → X i), Good g ∧ Tow A f ∧
      Tendsto (fun i => energy g (A i) patch) U (𝓝 (energy g f patch)) ∧
      Tendsto (fun i => (B i).total (A i) patch) U (𝓝 (D.total f patch))

class Flash : Prop where
  cost_limit
      {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
      {U : Ultrafilter κ} {o : ∀ i, X i}
      {B : ∀ i, Form (X i)} {D : Form (UL U o)} (h : WeakStability B D)
      {ι : Type} [Finite ι] (M : Mesh ι)
      {g : Cloth ι} (hg : Cloth.Smooth g)
      {A : ∀ i, ι → ℂ → X i} {f : ι → ℂ → UL U o} (he : Ends A f)
      (ht : Tendsto (fun i => ∑' j, energy (g j) (A i j) patch)
        U (𝓝 (∑' j, energy (g j) (f j) patch))) :
      Tendsto (fun i => (B i).meshJ M g (A i)) U (𝓝 (D.meshJ M g f))
  identify
      {κ : Type u} {X : κ → Type v}
      [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
      [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
      {B : ∀ i, Form (X i)} (hB : ∀ i, (B i).Valid)
      {U : Ultrafilter κ} {o : ∀ i, X i} [WSpace (UL U o)] (hU : Agrees U o)
      {D : Form (UL U o)} (hD : D.Valid) :
      SingleTest B D → LimitBounds B D

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
