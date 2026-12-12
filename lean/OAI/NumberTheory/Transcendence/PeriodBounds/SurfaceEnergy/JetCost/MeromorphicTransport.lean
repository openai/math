module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.MovingCenters

/-!
# Meromorphic transport, statement API (*Arithmetic estimates* C.29)

We use the stronger, upstairs-only formulation enabled by `MovingCenters`
(MeromorphicJets): no assumptions on monodromy are needed in the inequality,
just meromorphic extensions with the correct correspondence of
coefficients between sheets (also in the translated coordinates).

We phrase here in spaces realized in the ample part of stable cloud.
`Y` allows in particular relevant full *finite-stage* targets
(e.g., AuxiliaryCompletion). The inequality is also intended
for passage to completions of directed unions (separate API).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology Matrix
open scoped Kronecker

universe u
variable {ι J : Type}

section
variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]

structure Hosted {Y : Type u} [MetricSpace Y] [WSpace Y]
    {W : Env ι} {X : ThermalReg W.thermalScale}
    (loc : Y → LocusState W X) : Prop where
  ample (x : Y) : Ample (loc x)
  isometry : Isometry loc
  wMap : WMap loc

end

section
variable {w : ThermalScale ι}

/-- Mode register. -/
abbrev pmodes (w : ThermalScale ι) (l : ι → ℕ+) : ThermalReg w :=
  (Reg.mkOf fun i => Fin (l i)).post w

/-- Scaled length. -/
def widthOf (w : ThermalScale ι) (l : ι → ℕ+) : ℝ :=
  limUnder w.U (fun i => w.temp i * ↑(l i).val)

/-- Length on the 1/temperature scale. -/
def Sized (w : ThermalScale ι) (l : ι → ℕ+) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ᶠ i in w.U, w.temp i * ↑(l i).val ∈ Set.Icc a b

abbrev TransferMatrix (X : ThermalReg w) (l m : ι → ℕ+) :=
  PMat (X ◇ pmodes w m) (X ◇ pmodes w l)

def Rotates {X : ThermalReg w} (g : X ⇝ X) : Prop :=
  ∀ i, g.mat i * (g.mat i)ᴴ = 1

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Data for applying meromorphic transport. -/
structure Passage (P : J ⊕ J → Port S) {X : ThermalReg w} (U V : J → X ⇝ X)
    {l m : ι → ℕ+} (T : TransferMatrix X l m) : Prop where
  legal : Legal P
  input (j : J) : Rotates (U j)
  output (j : J) : Rotates (V j)
  left : Sized w l
  right : Sized w m
  norm : ∃ r, Fare w T r
  realizes : ∃ (D : S → ℕ) (δ η : ι → ℂ),
    MeromorphicJets.Away P D ∧ Tendsto δ w.U (𝓝 0) ∧ Tendsto η w.U (𝓝 0) ∧
    ∀ᶠ i in w.U, MeromorphicJets.MovingCenters P D (δ i) (η i)
      (fun j => (U j).mat i) (fun j => (V j).mat i) (T i)

end

/-- Data induced in the frame upstairs. -/
def lifted {R : Type*} [GateSystem R] {X : R}
    {L : R → Type*} [Wires L] (U V : J → X ⇝ X) (x y : L X) :
    J ⊕ J → L X :=
  Sum.elim (fun j => run (U j) x) (fun j => run (V j) y)

section
variable {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}]

/-- Include a mode register, *before* existing spectators. -/
def showModes {X Z : ThermalReg W.thermalScale} (x : LocusState W (X ◇ Z)) (l : ι → ℕ+) :
    LocusState W ((X ◇ pmodes W.thermalScale l) ◇ Z) :=
  -- Circuit.wakeG
  run (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) (x ⊠ sOrigin W _)

variable [HasInterchange] [Window.Supports]
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

structure TransportRule (P : J ⊕ J → Port S) {X : ThermalReg W.thermalScale}
    (U V : J → X ⇝ X)
    {l m : ι → ℕ+} (T : TransferMatrix X l m) : Prop where
  pos : 0 < widthOf W.thermalScale m
  width : Tendsto (fun i => W.t i * ↑(m i).val) W.U (𝓝 (widthOf W.thermalScale m))
  easy : Easy (X ◇ pmodes W.thermalScale l) (X ◇ pmodes W.thermalScale m) T
  bound {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
    {loc : Y → LocusState W X} (host : Hosted loc)
    {x y : LocusState W X} (hx : Ample x) (hy : Ample y)
    {a : J ⊕ J → Y} (ha : loc ∘ a = lifted U V x y) :
    2 * Real.pi * widthOf W.thermalScale m *
      sLeak (x ⊠ sOrigin W (pmodes W.thermalScale l)) (y ⊠ sOrigin W (pmodes W.thermalScale m)) T ≤
      fee P a / Nat.card J
  amplify {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
    {Z : ThermalReg W.thermalScale}
    {loc : Y → LocusState W (X ◇ Z)} (host : Hosted loc)
    {x y : LocusState W (X ◇ Z)} (hx : Ample x) (hy : Ample y)
    {a : J ⊕ J → Y}
    (ha : loc ∘ a = lifted (fun j => U j ⨷ idG) (fun j => V j ⨷ idG) x y) :
    2 * Real.pi * widthOf W.thermalScale m *
      sLeak (showModes x l) (showModes y m) (fun i => T i ⊗ₖ 1) ≤
      fee P a / Nat.card J

end

/-- C12 leakage inequality for meromorphic transport. -/
class Ferry : Prop where
  stock : Stock
  rule {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}] [HasInterchange] [Window.Supports]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {J : Type} [Finite J] [Nonempty J] {P : J ⊕ J → Port S} {X : ThermalReg W.thermalScale}
    {U V : J → X ⇝ X} {l m : ι → ℕ+} {T : TransferMatrix X l m}
    (h : Passage P U V T) : TransportRule.{u} (W := W) P U V T

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
