module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Track.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tariff
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss

/-!
Vertical motion for assays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Track

open Supply Cube Tariff Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {m : I → Marker} {A B X Y : I → Tokens}

abbrev liftB (p : Lamps M) (E : Battery M) (A B : I → Tokens) (f : Coins M Y) :=
  fun i => (p i).eye.active.wr (insertMap p A B f i) (E i)

variable {k : Kite.Provider M} {E : Battery M} {f : Coins M Y}

theorem Pass.liftB_mobile {P : Plate p} {r t} {x : Qty}
    (e : Pass s m A B f) (w : Anchor s p k)
    (e₁ : RankOne M s.U E) (a : Site s x A m) (b : Site s x B m)
    (g : Protected s k x P) (v : Auth s A r) (u : Auth s B t) :
    (stampGauge s p m).Mobile (liftB p E A B f) (payNote P E A r) (payNote P E B t) := by
  have h := e.mobile w a b g v u
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change Small s p m _
    refine Tendsto.congr' ?_ (show Small s p m _ from h.clear.1)
    filter_upwards [e₁] with i n
    unfold liftB insertMap
    symm
    rw [← Bench.Eye.map_wr,(w.full i).toGood.ν_ker_wr,n,mul_one]
  · change Small s p m _
    refine Tendsto.congr' ?_ (show Small s p m _ from h.clear.2)
    filter_upwards [e₁] with i n
    unfold liftB insertMap
    symm
    rw [← Bench.Eye.map_wr,(w.full i).toGood.ν_coker_wr,n,mul_one]
  · change Ble s p m _ _
    refine Tendsto.congr' ?_ (show Ble s p m _ _ from h.forward)
    filter_upwards [e₁] with i n
    unfold liftB payNote Plate.signedWr
    symm
    rw [← (w.full i).bright.wr_push,(w.full i).toGood.ν_defect_wr,n,mul_one]
  · change Ble s p m _ _
    refine Tendsto.congr' ?_ (show Ble s p m _ _ from h.backward)
    filter_upwards [e₁] with i n
    unfold liftB payNote Plate.signedWr
    symm
    rw [← (w.full i).bright.wr_push,(w.full i).toGood.ν_defect_wr,n,mul_one]

private theorem blade_eq (p : Lamps M) (g : Op X E) (A B : I → Tokens) (i) :
    blade p g A B i = Tariff.act (A i) (B i) ((p i).eye.map (g.val i)) :=
  (act_map ..).symm

theorem Pass.square {C D : I → Tokens} (e : Pass s m A B f) (e' : Pass s m C D f)
    (x : ∀ᶠ i in s.U.f, deg (A i) + deg (X i) = deg (C i))
    (y : ∀ᶠ i in s.U.f, deg (B i) + deg (X i) = deg (D i))
    (p : Lamps M) (g : StepOp X E) :
    ∀ᶠ i in s.U.f,
      blade p (Op.ofStep g) A C i ≫ₐ liftB p E C D f i =
        liftB p E A B f i ≫ₐ blade p (Op.ofStep g) B D i := by
  filter_upwards [e.gains,e'.gains,x,y] with i a b x y
  rw [blade_eq,blade_eq]
  refine (fee ?_ a y x b).symm
  unfold Op.val Op.ofStep
  erw [Bench.Eye.map_passive]
  exact Active.Commute.passive_right ..

end Track

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
