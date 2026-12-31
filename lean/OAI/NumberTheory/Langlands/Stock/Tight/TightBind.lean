module

public import OAI.NumberTheory.Langlands.TightArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Binding

/-! # Tight rank binding -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Stock

open LatticeModifications
open scoped Ac

variable {A K : Ac.{0}} [Tensor A] [Tensor K] {S : Store}
    {W : Stock A S} {t : TFun K A} [QLinear K]
    [W.Sound]

variable (v : W.Tight t)

namespace Tight

@[instance_reducible]
def bind : v.armor.B.Bind W where
  eye := v.armor.eye ()
  t := t.contract
  iso _ := IsoA.refl _

lemma arr_bind {x y} (f : v.armor.B.Arr x y) : v.bind.arr f = f := by
  exact (Mor.aid_seq _).trans (Mor.seq_aid f)

lemma fits : v.bind.Fits where
  one := v.armor.scale ()
  onto f := ⟨f,rfl⟩
  move f m := by
    rw [arr_bind,arr_bind]
    exact W.pull_move t.contract f m
  passive f := by
    rw [arr_bind]
    rfl
  wr f y := by
    rw [arr_bind,arr_bind]
    exact W.pull_wr t.contract f y

end Tight
end OAI.NumberTheory.Langlands.Stock
