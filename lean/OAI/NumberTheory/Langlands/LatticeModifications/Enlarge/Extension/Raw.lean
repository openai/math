module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.BridgeCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Boost
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.TightArmor

/-!
# Boosting a rank lamp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
open scoped Ac

variable {M N : Ac} [Tensor M] [Tensor N] {S : Store}

variable {W : Stock M S} (e : Extension W) (t : TFun N M)

theorem pull_wr {X Y : N} (f : (W.pull t).arr X Y) (Z : N) :
    e.push.map ((W.pull t).A.wr f Z) = (e.V.pull t).A.wr (e.push.map f) Z := by
  apply (e.V.F.iso (t.mul X Z)).hom_epic.cancel.mp
  have h := congrArg e.push.map (W.pull_wr t f Z)
  rw [e.push.map_seq, e.push_wr, e.push.map_seq] at h
  exact h.symm.trans (e.V.pull_wr t _ Z)

@[implicit_reducible]
def pull : Extension (W.pull t) where
  T := e.T
  seed := e.seed
  H := e.H
  push := e.push
  scales := e.scales
  port := (e.V.pull t).port
  ctrl := (e.V.pull t).ctrl
  whisker := e.pull_wr t
  supports h := (e.V.supports_pull_transport ..).mpr
    (e.supports_seed ((W.supports_pull_transport ..).mp h))

theorem marked_pull {r s : S.Region} (hr : e.Marked r s) : (e.pull t).Marked r s :=
  fun d _ _ _ h => (e.V.supports_pull_transport ..).mpr
    (hr d ((W.supports_pull_transport ..).mp h))

variable [QLinear N] [(W.pull t).Sound] (h : (W.pull t).Prepared)

/-- Boost of the rank lamp for wires restricted along `t`. -/
@[implicit_reducible]
def rankBoost : Boost (((W.pull t).armor h).lamp ()) where
  H := e.H
  push := e.push
  active := (e.V.pull t).A
  scales := e.scales
  push_wr := (e.pull t).push_wr
  covers r s _ _ f := (e.pull t).Permits r s f
  old g := (e.pull t).permits_old g
  commute g k d := g.2 d k

theorem rankBoost_covers {r s : S.Region} (hr : e.Marked r s) {X Y : N}
    (f : e.V.arr (t X) (t Y)) :
    (e.rankBoost t h).covers r s f ↔ e.V.stored.Supports (e.seed r) f :=
  ((e.pull t).permits_iff (e.marked_pull t hr) f).trans (e.V.supports_pull_transport ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
