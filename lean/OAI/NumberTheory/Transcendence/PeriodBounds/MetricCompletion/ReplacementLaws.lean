module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Passive
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.CoordinateChanges

/-!
# Replacement laws and centered action

Contract ('JarMoves').
Includes all active changes (in particular Mov).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

namespace ReplicaFields

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]

structure Laws (C : PriceSystem ι) (S : Mask (Safe C.mood)) : Prop where
  hatch {X Y : Safe C.mood} (k : X ⇝ Y) : k.twist.SupportedAction C k 0
  seq {X Y Z} {g : Twist X Y} {h : Twist Y Z} {k l s t} :
    g.SupportedAction C k s → h.SupportedAction C l t → (g.seq h).SupportedAction C (k ⨟ l) (s+t)
  inv {X Y} {g : Twist X Y} {k s} :
    g.SupportedAction C k s → g.inv.SupportedAction C (invG k) (-s)
  par {X Y Z V} {g : Twist X Y} {h : Twist Z V} {k l s t} :
    g.SupportedAction C k s → h.SupportedAction C l t → (g.par h).SupportedAction C (k ⨷ l) (s+t)
  unique {X Y} {g : Twist X Y} {k l s t} :
    g.SupportedAction C k s → g.SupportedAction C l t → s = t ∧ RunSame (Dome C S) k l
  level {X Y} {g : Twist X Y} {k s} (a : g.SupportedAction C k s) :
    vol (g.act C a.active (hallO C X)) = s
  sal {X Y} {g : Twist X Y} {k s} (a : g.SupportedAction C k s) (x : AuxiliaryCompletion C S X) :
    g.sal C a.active x = shift (run k x) s
  put {X Y} (g : Twist X Y) (a : g.Active C) (x : Hall C X) :
    g.sal C a (AuxiliaryCompletion.put S x) = AuxiliaryCompletion.put S (g.act C a x)
  iso {X Y} (g : Twist X Y) (a : g.Active C) :
    Isometry (g.sal C a (S := S))
  sal_hatch {X Y : Safe C.mood} (k : X ⇝ Y) (a : k.twist.Active C) (x : AuxiliaryCompletion C S X) :
    k.twist.sal C a x = run k x
  sal_par {X Y Z V} (g : Twist X Y) (h : Twist Z V) (a : g.Active C) (b : h.Active C)
      (c : (g.par h).Active C) (x : AuxiliaryCompletion C S X) (y : AuxiliaryCompletion C S Z) :
    (g.par h).sal C c (x ⊠ y) = g.sal C a x ⊠ h.sal C b y
  center {X Y} {g : Twist X Y} {k s} (a : g.SupportedAction C k s) (x : Dome C S X) :
    shift (g.sal C a.active x.val) (-s) = (run k x).val
  mov {X Y} (g : Mov X Y) :
    ∃ a : g.Active C, ∀ x : AuxiliaryCompletion C S X, g.sal C x = g.toTwist.sal C a x

end ReplicaFields

/-- Active-gate backing for D1 and *p-adic Schanuel*. -/
def ReplicaFields : Prop :=
  ∃ (_ : OperatorBounds) (_ : Stabilize.{1,1}) (_ : ExtendsActions),
    ∀ {ι : Type} (C : PriceSystem ι) S, ReplicaFields.Laws C S

end OAI.NumberTheory.Transcendence.PeriodBounds
