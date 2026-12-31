module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Component
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.Cup.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Langlands.AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}

lemma shelterAPI_of_land (S : Shape R) [LandAPI S] [ChartedAPI R.k] : ShelterAPI S where
  valid _ hy hs := ⟨hy.layer, hy.charted.red hs.isLocallyClosed,
    (hy.charted.red_proper hs).comp hy.proper⟩
  component {O Y s} hy hs := by
    have hc := isClosed_of_mem_irreducibleComponents _ hs
    have hf : Y.gd.Fresh := LandAPI.fresh Y.act
    have sq : (Cup.redMap Y.gd s).Cart := Cup.cart_red hy.charted hf.toAiry hc
      (Cup.stable_of_imp (hf.stable_component hy.charted hs))
    intro A x a h
    let y : Y.gd.arr A := ⟨x.1, a, h⟩
    obtain ⟨u, e, -⟩ := sq.sq.exists_app y x rfl
    change (Y.space.red s).mem (Y.gd.tgt.app y)
    rw [← e, GD.Map.tgt]
    exact ((Cup.red Y.gd s).tgt.app u).2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
