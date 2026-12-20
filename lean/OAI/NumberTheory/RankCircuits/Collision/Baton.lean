/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Mark
public import OAI.NumberTheory.RankCircuits.Window.Cell.Tests
public import OAI.NumberTheory.RankCircuits.Collision.Dye.Dye

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square Igneous Freeze VF ScaleSeq Pas Prism Assembly Collision
set_option synthInstance.maxSize 4096

namespace Collision

def pairPerm {N : ℕ} (b : Bool) : Equiv.Perm (Fin N × Bool) :=
  Function.Involutive.toPerm (fun i => (i.1,b ^^ i.2)) (by intro i; cases b <;> simp)

def baton (b : Bool) : HPerm lane := ★(pairPerm b)

def pass (b : Bool) : Stage.Reindex :=
  ★(fun i => (i.1,b ^^ i.2))

open Classical in
def active (χ : Window.Color) : Bool := decide (χ ≠ Window.clear)

def Allowed (z : Archive) (χ : Window.Color) : Prop :=
  χ = Window.clear ∨ χ = z.E.flip

@[simp] theorem active_clear : active Window.clear = false := by simp [active]

end Collision

namespace Assembly.Cab
variable [PlaceAPI]
variable {z : Archive} (F : Cab z)

def batonZ (b : Bool) := hpInf F.air.mix (zRot (baton b))
def batonMat (b : Bool) := z.hawser.map (F.batonZ b)

def ink (χ : Window.Color) : z.main.branch :=
  dye z (F.batonMat (active χ))

def twist (χ : Window.Color) (s : Slot) : (z.main.X s).Aut :=
  z.main.pilot s (F.ink χ)

@[legal] theorem legal_twist (χ) : Legal (F.twist χ) := by unfold twist; legal

end Assembly.Cab
end OAI.NumberTheory.RankCircuits
