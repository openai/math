module

public import OAI.NumberTheory.Langlands.CloudTurn
public import OAI.NumberTheory.Langlands.Active.Rote
import OAI.NumberTheory.Langlands.Porthole.Emb.Temper
import OAI.NumberTheory.Langlands.Active.Plucks.Pluck
import OAI.NumberTheory.Langlands.Active.Retro

/-!
# Negative armor inherits positive-window admissibility
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac

private lemma matchRight {N C : Ac} [Tensor N] {F : AF N C} (a b : Active F)
    (h : ∀ {x y} (f : Mor (F x) (F y)) z, a.wr f z = b.wr f z) :
    a = b := by
  cases a
  cases b
  congr
  funext _ _ f z
  exact h f z

namespace Cloud

variable [Wires.ExtensionKit.{0,0}] (A : Cloud)
  (d : {x : ℝ // 0 < x})
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

private theorem wears [QLinear A.C] [TensorMeasured N]
    (G : TFun N A.N) (h : (A.R.port d.property).active.Rote G) :
    (A.armor.eye d).active.Rote (G.seq A.armorInner.incl) := by
  have e : (A.armor.port d).active = (A.armor.eye d).active :=
    matchRight _ _ (A.armor.socket d).fit.wr
  rw [← e]
  have w : (A.armor.port d).active.Plucks A.armorInner.incl (A.armorPullback d).active :=
    fun {_ _} f z => (A.armor.port d).pull_wr _ f z
  refine w.extendRote A.armorInner.bij.2 ((A.armorCompare d).reflectRote h ?_)
  intro t ht
  simp_rw [A.R.port_rank]
  exact Wires.Rich.has_rank t ht

private theorem act : (A.R.port d.property).active = A.R.activeAt d :=
  matchRight _ _ (fun f => A.R.tpp_wr f)

variable [A.Central] [Abel A.C.op] [QLinear A.op.C]
  [Abel N.op] [TensorMeasured N.op]

public theorem wearsNeg (G : TFun N A.N) (h : (A.R.port d.property).active.Rote G) :
    (A.op.armor.eye d).active.Rote (A.turnWire G) := by
  rw [A.act] at h
  apply wears A.op d G.op
  rw [A.op.act]
  exact h.retro

end Cloud
end OAI.NumberTheory.Langlands
