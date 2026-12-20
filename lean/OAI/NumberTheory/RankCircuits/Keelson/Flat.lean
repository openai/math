module
public import OAI.NumberTheory.RankCircuits.Crystal.Maneuver
public import OAI.NumberTheory.RankCircuits.Flags.UI
public import OAI.NumberTheory.RankCircuits.Mac.Ignition

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.HighSeas
open NSA Growth ScaleSeq Crystal.Deck Arena.Pt

def Temperate (c : Clocks) : Prop := ifst c ≼ 1 ∧ isnd c ≼ 1
@[internal] def halfway (c d : Clocks) : Clocks :=
  ipair ((ifst c + ifst d)/2) ((isnd c + isnd d)/2)
@[internal] def separation (c d : Clocks) : ℝˢ :=
  (ifst c-ifst d)^2+(isnd c-isnd d)^2

variable {A : Arena topS} {V : A.Obj}

structure Flat (T : Clocks → V.Pt) : Prop where
  distance {c d} : Temperate c → Temperate d →
    ((T c).d (T d)).val^2 =ₐ[2] separation c d
  defect {c d} : Temperate c → Temperate d →
    let m := halfway c d
    2*(((T c).d (T m)).val^2 + ((T m).d (T d)).val^2) - ((T c).d (T d)).val^2 ≺ (U^1834)⁻¹
  ui {c d} : Temperate c → Temperate d → (T c).UI (T d)
  anti (x : ℝ) :
    (T (ipair 0 0)).tail (T (ipair (-1) 1)) (topS.ofReal x)
      =ₐ[2] topS.ofReal (Normal.tail (Real.sqrt 2) x)

end Igneous.HighSeas
end OAI.NumberTheory.RankCircuits
