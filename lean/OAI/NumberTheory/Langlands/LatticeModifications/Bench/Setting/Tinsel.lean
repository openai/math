module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
public import OAI.NumberTheory.Langlands.ActionA.ModData.Zipped

/-! # Active coefficients for an actor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting

open scoped Ac
open Thread

variable {I : Type} {U : UFrame I} {B : I → Bench}
  [Serre.Available.{0}]

structure Tinsel (s : Setting U B) (A : Ac.{0}) [Tensor A] where
  rank : A → ℝ
  F : AF A s.E
  action : ActionA s.E A
  zip : (ActionA.regular A).ModData action F
  active : Active F
  vault : active.Vault (rooms U B)
  render : Renderer U B F
  tie (x) : IsoA (s.see x) (F (render.via x))

variable {s : Setting U B} {A : Ac.{0}} [Tensor A]

namespace Tinsel

variable (c : s.Tinsel A)

abbrev via := c.render.via
abbrev renderArr {x y} (f : Thread.Arr x y) := c.render.showArr f

structure Good : Prop where
  clear : c.render.Clear c.vault c.rank
  tie {x y} (f : Thread.Arr x y) :
    s.arr f ≫ₐ (c.tie y).hom = (c.tie x).hom ≫ₐ c.renderArr f
  active : c.zip.active = c.active
  scales (a) : (c.action.right a).Scales (c.rank a)

end Tinsel
end OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting

