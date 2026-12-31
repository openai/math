module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activate

/-!
# Vertical reading credentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

namespace Ordnance

open Sampling

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {A : Ordnance S} (X : A.Rig)
  (C : Scene S F) (t : unitBall F.K)

def Rig.fee : VDivR X.farm.param →ₗ[ℝ] Charge A.D C Empty where
  toFun d s x _ := X.M.read X.r t x.strings s d
  map_add' _ _ := by funext _ _ _; exact map_add ..
  map_smul' _ _ := by funext _ _ _; exact map_smul ..

def Rig.fees : Tariff X.M.deck A.D C :=
  fun α V => ∃ d, α = X.farm.cl d ∧ V = X.fee C t d

variable (R) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]

class Ordinary : Prop where
  legible {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      {A : Ordnance S} {t} (h : A.Active C t) (X : A.Rig) [NeZero X.O.level]
      (cal : X.M.Calibrated X.r t C) (s d) :
    C.Legible (fun x => X.M.read X.r t x s d)
  powered : ∃ skill, Service R skill ∧
    ∀ {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
      {A : Ordnance S} {t} (h : A.Active C t) (X : A.Rig) [NeZero X.O.level]
      (cal : X.M.Calibrated X.r t C),
    skill.Empowers (h.play X cal) (X.fees C t)

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
