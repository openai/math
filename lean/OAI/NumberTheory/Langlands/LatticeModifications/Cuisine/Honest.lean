module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sailing

/-!
# Honest sailing

Reading earnings, either on full packets or with a static packet.
This records also passage rights through earnings: edict traffic is
paid; in the null case, it kills the cut.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply
open scoped Ac

variable {I : Type} {M : Machine I} {D ι : Type}

/-- The wage pose domain as seen through this watch; modify only
liveness, not heading labels. -/
def Watch.face (a : Watch M) (pose : Qty → ℚ → Prop)
    (h : Heading D ι) (pay : D → ℚ) : Heading D ι where
  label := h.label
  cone := h.cone
  eff := h.eff
  live x b := h.live x b ∧ pose (a.width x) (pay b)

variable [Serre.Available.{0}] {U : UFrame I}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

def Watch.turn (U : UFrame I) (v : Viewer M) (a : Watch M) {b c} (f : MX M b c) :
    Mor (meal U v.lamp (a.box b)) (meal U v.lamp (a.box c)) :=
  mealMap U v.lamp (a.tape (f.tape v.mask))

namespace Wage

def Tick {p : Lamps M} (w : Wage U p Z) (k : Bool)
    (x : Qty) (b : ℚ) (x' : Qty) (b' : ℚ) {a a'}
    (f : Mor (meal U p a) (meal U p a')) :=
  w.Accord x b x' b' f ∧ (k = true → f.push (w.cut x b a) = ⊥)


variable (v : Viewer M) (w : Wage U v.lamp Z) (a : Watch M) (pay : D → ℚ)

def receipts : Passage M D where
  pass k p q f := w.Tick k (a.width p.tag.width) (pay p.tag.yaw)
    (a.width q.tag.width) (pay q.tag.yaw) (a.turn U v f)

variable [AddCommGroup D] (e : Edict M D ι) (t : Stamp M)

/-- Wage reader sails, with paid traffic license. -/
structure Honest : Prop where
  permit : (w.receipts v a pay).PermissionAt e (a.face w.pose e.head pay) t
  sailing (z) : (w.reader v z a pay).Sailing e (a.face w.pose e.head pay) t

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
