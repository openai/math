module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedPieces
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# Stability of primitives

*Arithmetic estimates* §C.9.

`WeakStability`: identifying the limit primitive by the formula on strong
(facewise) approximations. For all triangulated pieces; even for independent
face data without any compatibility conditions. In particular applies to
fields with monodromy.

`LimitBounds`: also lower semicontinuity of oriented cost (and existence
of the limit on the right hand side), and invariance under ultralimits
of primitive-preserving isometries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh Filter
open scoped Topology NNReal

universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}

/-- Approximating maps, uniformly Lipschitz.
Pointwise convergence suffices (equivalent to uniform on each face). -/
structure Ends {ι : Type} (A : ∀ i, ι → ℂ → X i) (f : ι → ℂ → UL U o) : Prop where
  lip : ∃ L : ℝ≥0, ∀ᶠ i in U, FaceLip L (A i)
  point (j) (z) (hz : z ∈ patch) : UL.Lim (fun i => A i j z) (f j z)

def WeakStability (B : ∀ i, Form (X i)) (D : Form (UL U o)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (M : Mesh ι) ⦃g : Cloth ι⦄ ⦃A : ∀ i, ι → ℂ → X i⦄
    ⦃f : ι → ℂ → UL U o⦄, Cloth.Smooth g → Ends A f →
    Tendsto (fun i => ∑' j, energy (g j) (A i j) patch)
      U (𝓝 (∑' j, energy (g j) (f j) patch)) →
    Tendsto (fun i => signed (B i) M (A i)) U (𝓝 (signed D M f))

structure LimitBounds (B : ∀ i, Form (X i)) (D : Form (UL U o)) : Prop where
  smolders : WeakStability B D
  lsc
    {ι : Type} [Finite ι] (M : Mesh ι) {g : Cloth ι} (hg : Cloth.Smooth g)
    {A : ∀ i, ι → ℂ → X i} {f : ι → ℂ → UL U o} (hf : Ends A f) :
    ∃ r, D.meshJ M g f ≤ r ∧ Tendsto (fun i => (B i).meshJ M g (A i)) U (𝓝 r)
  preserves
    {a : ∀ i, X i → X i} {b : UL U o → UL U o}
    (ha : ∀ i, Isometry (a i)) (h : ∀ i, (B i).MapsTo (B i) (a i))
    (hb : ∀ x y, UL.Lim x y → UL.Lim (fun i => a i (x i)) (b y)) :
    D.MapsTo D b

class Flame : Prop where
  light
    {κ : Type u} {X : κ → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
    {B : ∀ i, Form (X i)} (hB : ∀ i, (B i).Valid)
    {U : Ultrafilter κ} {o : ∀ i, X i} [WSpace (UL U o)] (hU : Agrees U o) :
    ∃ D : Form (UL U o), D.Valid ∧ LimitBounds B D ∧
      (∀ D' : Form (UL U o), D'.Valid → (WeakStability B D' ↔ D.MapsTo D' id))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
