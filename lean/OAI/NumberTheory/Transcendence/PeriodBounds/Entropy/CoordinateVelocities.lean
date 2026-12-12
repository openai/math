module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.FlatVelocity

/-!
# Velocities of coordinate readings

Used on X,Y,Z and their partitions. The velocities in this flat
are evident coordinates, including the identities in §D3:
`velX + velY = velXY`, `velXZ + velYZ = velZ + velXYZ`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval NNReal

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [MetricSpace X]

namespace MetricFlow

abbrev Vec := (ℝ × ℝ) × ℝ

def velX : Vec := ((1, 0), 0)
def velY : Vec := ((0, 1), 0)
def velZ : Vec := ((0, 0), 1)
def velXY : Vec := ((1, 1), 0)
def velXZ : Vec := ((1, 0), 1)
def velYZ : Vec := ((0, 1), 1)
def velXYZ : Vec := ((1, 1), 1)

lemma vel_pair : velX + velY = velXY := by simp [velX, velY, velXY]
lemma vel_total : velXZ + velYZ = velZ + velXYZ := by simp [velXZ, velYZ, velZ, velXYZ]

structure CoordinateSpeeds (g : MetricFlow Vec X) (r s t rs rt st : Ray X) (a : Line X) : Prop where
  line : g.line velXYZ = a
  r : r = (g.line velX).pos
  s : s = (g.line velY).pos
  t : t = (g.line velZ).pos
  rs : rs = (g.line velXY).pos
  rt : rt = (g.line velXZ).pos
  st : st = (g.line velYZ).pos

def trio {R : Type*} [GateSystem R] {S : R → Type*} [∀ a, MetricSpace (S a)] [Wires S] [Nice S]
    {a b c : R} (x : Line (S a)) (y : Line (S b)) (z : Line (S c)) :
    MetricFlow Vec (S ((a ◇ b) ◇ c)) :=
  ((axis x).pack (axis y)).pack (axis z)

lemma trio_line {R : Type*} [GateSystem R] {S : R → Type*} [∀ a, MetricSpace (S a)] [Wires S] [Nice S]
    {a b c : R} (x : Line (S a)) (y : Line (S b)) (z : Line (S c))
    (u v w t : ℝ) :
    (trio x y z).line ((u,v),w) t = ((x (t*u) ⊠ y (t*v)) ⊠ z (t*w)) := rfl

end MetricFlow
end OAI.NumberTheory.Transcendence.PeriodBounds
