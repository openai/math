module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-!
# Total leak — statement of *Arithmetic estimates* C.28
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation OAI.Analysis ShiftedLattice Matrix

variable {ι : Type} {X Y : Frame ι}

/-- Total leak at normalization scale `d`. -/
def loss [Sound] {W : Env ι} {d : Bulk ι}
    (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : RealGerm W.U :=
  vol (x.merge y M) - vol y

structure LossEstimates [Sound] (W : Env ι) (d : Bulk ι) : Prop where
  total {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    loss p.lat q.lat M = (p.merge q M).vol - q.vol
  nonneg {X Y : Frame ι} (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    0 ≤ loss x y M
  comp {X Y Z : Frame ι} (x : Lat W d X) (y : Lat W d Y) (z : Lat W d Z)
    (M : Mats Y X) (N : Mats Z Y) :
    loss x z (fun i => N i * M i) ≤ loss x y M + loss y z N
  add {X Y : Frame ι} (x : Lat W d X) (y : Lat W d Y) (M N : Mats Y X) :
    loss x y (M + N) ≤ loss x y M + loss x y N
  change {X Y : Frame ι} (x x' : Lat W d X) (y y' : Lat W d Y) (M : Mats Y X) :
    loss x y M ≤ loss x' y' M + gap x x' + gap y' y
  sum {X Y X' Y' : Frame ι} (x : Lat W d X) (y : Lat W d Y)
    (x' : Lat W d X') (y' : Lat W d Y') (M : Mats Y X) (M' : Mats Y' X') :
    loss (x.sum x') (y.sum y') (fun i => fromBlocks (M i) 0 0 (M' i)) =
      loss x y M + loss x' y' M'

def TotalLossEstimates : Prop :=
  ∃ _ : Sound, ∀ {ι : Type} (W : Env ι) (d : Bulk ι), LossEstimates W d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
