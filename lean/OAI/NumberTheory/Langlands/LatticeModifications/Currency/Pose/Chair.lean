module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chair
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pose

/-! Unit spectator identification. See `../../Chair`. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open scoped Ac

set_option autoImplicit false

variable {R S E : Ac.{0}}
  [Tensor S] [Abel S] [Measured S]
  [Tensor R] [Abel R] [Measured R]
  [Abel E] [Measured E]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

theorem Pose.first_eq {v : Venue d r} {t : Tax R S} (x : Pose t v) (i : x.shape.Label) :
    (x.station.first i).hom =
    (x.twist i).hom ≫ₐ (v.stage.first (x.idx i)).hom ≫ₐ
      (v.stage.view (x.idx i)).map (v.stage.w.map t.unit.hom) :=
  v.first_change _ t _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
