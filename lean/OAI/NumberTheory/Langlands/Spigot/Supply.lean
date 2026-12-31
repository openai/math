module

public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.UFrame.SeqDiagonal
public import OAI.NumberTheory.Langlands.EMeasuredRetract
public import OAI.NumberTheory.Langlands.TensorOp
import OAI.NumberTheory.Langlands.ETFun.Retracts.ERetractsStage
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Spigot.WakeFrame
import OAI.NumberTheory.Langlands.Spigot.SpinStock

/-! # Primitive supply by sequence limit and germ return -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Spigot
open Filter
open scoped Ac

variable {B C : Ac.{0}} [Abel B] [Tensor B] [Measured B]
  [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

public theorem len_isRank (C : Ac) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] :
    IsRank (len C) where
  nonneg := (len C).nonneg
  iso := (len C).iso
  bip := (len C).bip
  tensor := len_tObj

public theorem len_isRank_op (C : Ac) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] :
    IsRank (fun X : C.op => len C X.unop) where
  nonneg _ := (len C).nonneg _
  iso e := ((len C).iso e.unop).symm
  bip _ _ := (len C).bip _ _
  tensor _ _ := len_tObj _ _

private abbrev Pool (U : UFrame ℕ) (C : Ac.{0}) [Abel C] [Measured C] :
    FullSub (Ac.pi (fun _ : ℕ => C.op)) where
  mem := (U.seqSub (fun _ => C)).mem
  zero := (U.seqSub (fun _ => C)).zero
  add := (U.seqSub (fun _ => C)).add

variable {U : UFrame ℕ}

local instance : (Pool U C).MulClosed :=
  ⟨FullSub.MulClosed.mul (P := U.seqSub (fun _ => C))⟩
local instance : (Pool U C).UnitClosed :=
  ⟨FullSub.UnitClosed.unit (P := U.seqSub (fun _ => C))⟩

public theorem supply_of_return
    (sizes : ∀ c : ℝ, 0 < c → ∃ X, len C X = c)
    (F : TFun (U.SeqCat (fun _ => C)) B)
    (D : TFun C B) (a : ∀ X, IsoA (F (U.diagT C X)) (D X))
    (h : D.HasEMeasuredRetract)
    (bat : ∀ X, (∀ n, len C (X.1 n) = 1) → len B (F X) = 1)
    (tail : ∀ {X Y} (f g : Mor X Y),
      (∀ᶠ i in atTop, ((U.seqEval (fun _ => C) i).map f) =
        (U.seqEval (fun _ => C) i).map g) → F.map f = F.map g) :
    Supply (len C) ∧ Supply (fun X : C.op => len C X.unop) := by
  obtain ⟨I, l, _, _, ⟨r⟩⟩ := h
  constructor
  · intro X
    have rotor : ∃ v : Spigot (D X), v.Rotor (len B) := by
      refine rotor_of_return F.toSTFun id (fun _ => len_isRank C)
        (fun _ => sizes) (fun _ h => ⟨1, Eventually.of_forall h⟩) bat ?_ (a X)
      exact fun k he => tail _ _ ((eventually_gt_atTop k).mono he)
    obtain ⟨v, hv⟩ := rotor
    obtain ⟨i, hot, ri⟩ := (((wake r.g).hot (Y' := fun _ => X) (r.ret.anchor X) hv.hot).and
      (r.length v.carrier)).exists
    exact ⟨_, hot, ri.trans hv.rank⟩
  · intro X
    have rotor : ∃ v : Spigot (D X.unop).op,
        v.Rotor (fun Y : B.op => len B Y.unop) := by
      let Y : (Pool U C).cat := U.diagT C X.unop
      refine rotor_of_return (P := Pool U C) (Y := Y) (N := B.op) F.op.toSTFun id
        (fun _ => len_isRank_op C) (fun _ => sizes)
        (fun _ h => ⟨1, Eventually.of_forall h⟩) bat ?_ (a X.unop).symm.op
      intro _ _ f g k he
      exact tail _ _ ((eventually_gt_atTop k).mono he)
    obtain ⟨v, hv⟩ := rotor
    obtain ⟨i, hot, ri⟩ := (((wakeOp r.g).hot (Y := (D X.unop).op) (Y' := fun _ => X)
      (r.ret.anchor X.unop) hv.hot).and (r.length v.carrier.unop)).exists
    exact ⟨_, hot, ri.trans hv.rank⟩

end OAI.NumberTheory.Langlands.Spigot
