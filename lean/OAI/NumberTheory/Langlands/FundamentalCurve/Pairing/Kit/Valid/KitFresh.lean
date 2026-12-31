module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fresh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GameDiffuse
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.FreshPencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-! # Fresh parameters in the game -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit
open Forms Shadow

variable {k : Type} [Field k] {n : ℕ} [NeZero n]
  {K : Kit k} (v : K.Valid) (b : Bunch K.G.Z n)
include v

theorem Valid.fresh [K.g.model.Pencils] (hd : K.g.model.HasDiffuse K.s) : K.Fresh b := by
  have := v.play
  have : NeZero b.c.n := ⟨by have := (b.rep 0).isLt; omega⟩
  intro I
  obtain ⟨j,hj,x,hx⟩ := v.op.spark b.c hd I (Pool.finite_small I)
  have hdis : Disjoint ({j} : Finset _) I := Finset.disjoint_singleton_left.mpr hj
  have main (y : K.A b) (hy : ∀ p z, K.g.model.Diffuse {j} (v.op.eye p z y)) :
      FreshUnit (K.wordIncl b I) y := by
    intro i u hu
    exact v.op.unit_eye (fun p z => fresh_eval (K.wordIncl b I)
      (v.op.eye p z).toRingHom (fun a => v.op.eye_word a.2 _ _) (hy p z) hdis hu)
  have h := main x (hx.diffuse_eye v.op)
  refine ⟨x, unit_of_fresh h, fun p => ?_, h, main (x+1) (fun p z => ?_)⟩
  · rw [zero_mul]; exact (hx.clear _).ht.le
  · rw [map_add,map_one]; exact diff_plus (hx.diffuse_eye v.op p z)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit
