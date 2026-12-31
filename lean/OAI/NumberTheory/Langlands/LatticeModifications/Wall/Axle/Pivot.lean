module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Summon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

/-!
# Deep alignment supplies pivots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


open Filter

theorem pivotLaw [OrbitLaw S] : PivotLaw S where
  eventually a X L := by
    obtain ⟨n,align⟩ := OrbitLaw.align a.b (max L X.level)
    refine eventually_atTop.mpr ⟨n,fun m high b' eq => ?_⟩
    have eq' := congrArg (S.forget (show (n : ℕ∞) ≤ m by exact_mod_cast high)).app eq
    rw [Badge.forget_low,Badge.forget_low] at eq'
    obtain ⟨c,hc,e,low⟩ := align b'.data eq'
    refine ⟨_,hc.inv,low_inv low (le_max_left ..),low_inv low (le_max_right ..),?_⟩
    rw [Badge.act_data,← e]
    exact (S.atlasAct _).act_inv

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
