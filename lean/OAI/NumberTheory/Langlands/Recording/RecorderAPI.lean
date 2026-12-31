module

public import OAI.NumberTheory.Langlands.Recording.RoomParity
public import OAI.NumberTheory.Langlands.Recording.Model
public import OAI.NumberTheory.Langlands.Recording.Wire
public import OAI.NumberTheory.Langlands.Recording.Record.RecordWeight
public import OAI.NumberTheory.Langlands.HeadMean

/-!
# Recording theorem interfaces

For the mechanics part of SymPowers §7.1. We only aim at a sector
mean estimate here; from it will follow the versions of width
preservation we need.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

section
variable {C : Ac.{0}} [Tensor C]
variable {S I : Type}

def Motion.divide (m : Motion I C) (d : ℝ) : Motion I C where
  cost A f := m.cost A f / d

namespace Record

variable [Finite I] [Finite S] {L R : Type} [Finite L] [LinearOrder L] [Fintype R] [LinearOrder R]
  {r : Label S I L R}

@[instance_reducible] def Ordered.order (hr : Ordered r) (o : LinearOrder S) (z : R) : LinearOrder (Fiber r z) :=
  LinearOrder.lift' _ (hr.fiber_inj z)

variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C] {X : S → C}
  (p : S → Equiv.Perm I) {A : Room I C} (P : A.PairLayers L)
  (hr : Ordered r) (F : Score (Sb (bipro X)))

def error (o : LinearOrder S) (z : R) (a : Fiber r z) :=
  (grade p P r F z).headMean (hr.order o z) a - F.headMean o a.1.1

def Drift (ε : ℝ) : Prop :=
  ∀ [∀ z, Fintype (Fiber r z)] (o : LinearOrder S),
    ∑ z, weight X p P r z *
      ∑ a, bipro.share (out X p P r z) a * (error p P hr F o z a)^2 ≤ ε^2

end Record
end

open Record

/-- Mechanics: motion part. -/
class HasMatchMotion : Prop where
  good {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
      [LengthComplete C] [QLinear C] {S I : Type} [Finite S] [Fintype I]
      {X : S → C} {p : S → Equiv.Perm I} {F : Score (Sb (bipro X))}
      {K d B δ : ℝ}
      (hf : F.L2) (hx : 0 < len C (bipro X)) (hl : EventLoss F p K)
      (hk : 0 ≤ K) (hd : 0 < d)
      (hB : 2 * K * √(Fintype.card I) ≤ B * d)
      (hb : 2 * bitCost F p ≤ δ * d) :
    ((matchMotion p F).divide d).Good B δ

/-- Mechanics: parity part, split case. -/
class HasLocalRecorder : Prop where
  drift {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
      [LengthComplete C] [QLinear C] {S I : Type} [Finite S] [Fintype I]
      {X : S → C} {p : S → Equiv.Perm I} {F : Score (Sb (bipro X))}
      {L R : Type} [Finite L] [LinearOrder L] [Fintype R] [LinearOrder R]
      {r : Label S I L R} {A : Room I C} {P : A.PairLayers L} {d ε : ℝ}
      (hf : F.L2) (hx : 0 < len C (bipro X)) (ha : A.Pos)
      (hp : ∀ i j, (P i j).Valid) (hr : Ordered r)
      (hd : 0 < d) (he : 0 ≤ ε)
      (hc : Room.Cheap P p r ((matchMotion p F).divide d) ε) :
    Drift p P hr F (2 * ε * d)

end OAI.NumberTheory.Langlands.Recording
