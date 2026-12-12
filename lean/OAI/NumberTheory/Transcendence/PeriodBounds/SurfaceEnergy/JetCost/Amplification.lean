module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.RawLoss
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TotalLoss

/-!
# Leak on completion, amplification and errors

Statement API (*Arithmetic estimates* C12, H). Here the ambient space is the ample
part of the stabilization. The formulas in particular apply to its
subspaces. No boundedness/clipping hypotheses except for the quantitative
`bound` by explicit clips.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology Matrix
open scoped Kronecker

/-- Supplies five class hypotheses for venue/hole results. -/
def Stock : Prop :=
  Sound ∧ HasCellAction ∧ Stabilize.{1,1} ∧ HasInterchange ∧ Window.Supports

section
variable {ι : Type} [Sound] [HasCellAction] [Stabilize.{1,1}]

structure AmpLaw {W : Env ι} {X Y : ThermalReg W.thermalScale} {M : PMat Y X}
    (hm : Easy X Y M) : Prop where
  -- Linking
  spill {d} (x : Cell W X) (y : Cell W Y) (p : W.Fits Y.bulk d) :
    (JetCost.spill x y M).plate p = (x.plate (hm.peer.fits.trans p)).merge (y.plate p) M
  link {d} (x : Cell W X) (y : Cell W Y) (p : W.Fits Y.bulk d) :
    liftH (dLeak d x y M) = loss (x.plate (hm.peer.fits.trans p)) (y.plate p) M
  raw (x : Cell W X) (y : Cell W Y) :
    sLeak (Stable.pure x) (Stable.pure y) M = leak x y M
  sent (x : Cell W X) (y : Cell W Y) :
    leak x y M = 0 ↔ Sends x y M
  pack0 (x : Cell W X) (y : Cell W Y) {Z} (z : Cell W Z) :
    JetCost.spill (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) = JetCost.spill x y M ⊠ z

abbrev LocusState (W : Env ι) (X : ThermalReg W.thermalScale) := Stable (Cell W) X

/-- Laws with fixed ample source and target. -/
structure AmplificationEstimate {W : Env ι} {X Y : ThermalReg W.thermalScale} (M : PMat Y X)
    (x : LocusState W X) (y : LocusState W Y) : Prop where
  nonneg : 0 ≤ sLeak x y M
  change {x' : LocusState W X} {y' : LocusState W Y} (hx' : Ample x') (hy' : Ample y') :
    sLeak x y M ≤ sLeak x' y' M + W.ratio X.bulk Y.bulk * gap x x' + gap y' y
  lipschitz {x' : LocusState W X} {y' : LocusState W Y} (hx' : Ample x') (hy' : Ample y') :
    |sLeak x y M - sLeak x' y' M| ≤ W.ratio X.bulk Y.bulk * dist x x' + dist y y'
  add {N : PMat Y X} (hn : Easy X Y N) :
    sLeak x y (M + N) ≤ sLeak x y M + sLeak x y N
  mul {Z : ThermalReg W.thermalScale} {z : LocusState W Z} (hz : Ample z)
    {N : PMat Z Y} (hn : Easy Y Z N) :
    sLeak x z (fun i => N i * M i) ≤ wideLeak Z.bulk x y M + sLeak y z N
  simultaneous (r) : sLeak (shift x r) (shift y r) M = sLeak x y M
  -- Amplification
  seat {A} {x' : Cell W (X ◇ A)} {y' : Cell W (Y ◇ A)}
    (hx : Seat A x x') (hy : Seat A y y') :
    sLeak x y M = leak x' y' (fun i => M i ⊗ₖ 1)
  pack {Z : ThermalReg W.thermalScale} {z : LocusState W Z} (hz : Ample z) :
    sLeak (x ⊠ z) (y ⊠ z) (fun i => M i ⊗ₖ 1) = sLeak x y M
  packLeft {Z : ThermalReg W.thermalScale} {z : LocusState W Z} (hz : Ample z) :
    sLeak (z ⊠ x) (z ⊠ y) (fun i => 1 ⊗ₖ M i) = sLeak x y M
  -- Errors
  bound {r s t σ : ℝ} (hr : Fare W M r)
    (hx : x ≤ shift (sOrigin W X) s) (hy : shift (sOrigin W Y) t ≤ y)
    (hs : ∀ b > σ, ∀ᶠ i in W.U, ((M i).rank : ℝ) / Y.dim i ≤ b) :
    sLeak x y M ≤ max (r + s - t) 0 * σ
  lowRank (hs : Tendsto (fun i => ((M i).rank : ℝ) / Y.dim i) W.U (𝓝 0)) :
    sLeak x y M = 0
  negligible (h : ∀ r, Fare W M r) :
    sLeak x y M = 0

structure Amp (W : Env ι) : Prop where
  ample {X} (x : Cell W X) : Ample (Stable.pure x)
  closed (X : ThermalReg W.thermalScale) : IsClosed {x : LocusState W X | Ample x}
  pack {X Y} {x : LocusState W X} {y : LocusState W Y} (hx : Ample x) (hy : Ample y) : Ample (x ⊠ y)
  gate {X Y} {x : LocusState W X} (hx : Ample x) (g : X ⇝ Y) : Ample (run g x)
  gateLeak {X Y} {x : LocusState W X} {y : LocusState W Y}
    (hx : Ample x) (hy : Ample y) (g : X ⇝ Y) :
    Easy X Y g.mat → sLeak x y g.mat = gap (run g x) y
  scalar {X Y Z} {M : PMat Y X} {r} (p : ComparableDims W.thermalScale X Y) (h : Fare W M r)
    {z : LocusState W Z} (hz : Ample z) :
    sLeak (z ⊠ sOrigin W X) (z ⊠ sOrigin W Y) (fun i => 1 ⊗ₖ M i) ≤ max r 0
  ampEasy {X Y} {M : PMat Y X} (h : Easy X Y M) (Z : ThermalReg W.thermalScale) :
    Easy (X ◇ Z) (Y ◇ Z) (fun i => M i ⊗ₖ 1) ∧
    Easy (Z ◇ X) (Z ◇ Y) (fun i => 1 ⊗ₖ M i)
  law {X Y : ThermalReg W.thermalScale} {M : PMat Y X} (h : Easy X Y M) : AmpLaw h
  rule {X Y} {M : PMat Y X} (h : Easy X Y M)
    {x : LocusState W X} {y : LocusState W Y} (hx : Ample x) (hy : Ample y) : AmplificationEstimate M x y

end

def Amplification : Prop :=
  ∃ (_ : Sound) (_ : HasCellAction) (_ : Stabilize.{1,1}), ∀ {ι : Type} (W : Env ι), Amp W

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
