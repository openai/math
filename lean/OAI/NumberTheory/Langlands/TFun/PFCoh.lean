module

public import OAI.NumberTheory.Langlands.TFun.PF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure

/-! PF coherence -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac} [Tensor C] {R : Arith}
    {X Y Z W : C} (F : TFun C R.G)

variable (L : Form (F X)) (M : Form (F Y)) (N : Form (F Z))

theorem pf_swap :
    (F.pfBip L M).reframe (F.iso (bip.swap ..)) = F.pfBip M L :=
  ((F.inFrame L).bip (F.inFrame M)).change_frame ((F.inFrame M).bip (F.inFrame L))
    (F.atMor_swap ..) (L.reframe_swap M)

theorem pf_assoc :
    (F.pfBip (F.pfBip L M) N).reframe (F.iso (bip.assoc ..)) = F.pfBip L (F.pfBip M N) :=
  (((F.inFrame L).bip (F.inFrame M)).bip (F.inFrame N)).change_frame
    ((F.inFrame L).bip ((F.inFrame M).bip (F.inFrame N)))
    (F.atMor_assoc ..) (L.reframe_assoc M N)

theorem pf_lunit :
    (F.pfMul F.pfUnit L).reframe (F.iso (tLUnit ..)) = L :=
  (F.unit_inFrame.mul (F.inFrame L)).change_frame (F.inFrame L)
    (F.atMor_tLUnit ..) L.reframe_tLUnit

theorem pf_runit :
    (F.pfMul L F.pfUnit).reframe (F.iso (tRUnit ..)) = L :=
  ((F.inFrame L).mul F.unit_inFrame).change_frame (F.inFrame L)
    (F.atMor_tRUnit ..) L.reframe_tRUnit

theorem pf_braid :
    (F.pfMul L M).reframe (F.iso (tBraid ..)) = F.pfMul M L :=
  ((F.inFrame L).mul (F.inFrame M)).change_frame ((F.inFrame M).mul (F.inFrame L))
    (F.atMor_tBraid ..) (L.reframe_tBraid M)

theorem pf_tassoc :
    (F.pfMul (F.pfMul L M) N).reframe (F.iso (tAssoc ..)) = F.pfMul L (F.pfMul M N) :=
  (((F.inFrame L).mul (F.inFrame M)).mul (F.inFrame N)).change_frame
    ((F.inFrame L).mul ((F.inFrame M).mul (F.inFrame N)))
    (F.atMor_tAssoc ..) (L.reframe_tAssoc M N)

theorem pf_distrib :
    (F.pfMul (F.pfBip L M) N).reframe (F.iso ((tRight _).bipIso ..)) =
      F.pfBip (F.pfMul L N) (F.pfMul M N) :=
  (((F.inFrame L).bip (F.inFrame M)).mul (F.inFrame N)).change_frame
    (((F.inFrame L).mul (F.inFrame N)).bip ((F.inFrame M).mul (F.inFrame N)))
    (F.atMor_distrib ..) (L.reframe_bipTensor M N)

theorem pf_bip (i : IsoA X Z) (j : IsoA Y W) :
    (F.pfBip L M).reframe (F.iso (bip.iso i j)) =
      F.pfBip (L.reframe (F.iso i)) (M.reframe (F.iso j)) :=
  ((F.inFrame L).bip (F.inFrame M)).change_frame ((F.inFrame _).bip (F.inFrame _))
    (by change F.atMor _ _ (bip.map ..) = _; rw [AF.atMor_bip_map]; simp [bip.iso])
    (L.bip_reframe M (F.iso i) (F.iso j)).symm

theorem pf_mul (i : IsoA X Z) (j : IsoA Y W) :
    (F.pfMul L M).reframe (F.iso (i.tensor j)) =
      F.pfMul (L.reframe (F.iso i)) (M.reframe (F.iso j)) :=
  ((F.inFrame L).mul (F.inFrame M)).change_frame ((F.inFrame _).mul (F.inFrame _))
    (by change F.atMor _ _ (_ ⊗ₐ _) = _; rw [STFun.atMor_tMap]; simp [IsoA.tensor])
    (L.tensor_reframe M (F.iso i) (F.iso j)).symm

end OAI.NumberTheory.Langlands.TFun
