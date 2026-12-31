module

public import OAI.NumberTheory.Langlands.WinOp
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-! # Flipping formal bundles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac WindowOp

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

theorem up_winComp {d e : ℝ} (h : d ≤ e) (A B : FB C) :
    winComp d (win d A) (win d B) ≫ₐ up A h ⋆ₐ up B h =
      up (A ⊗ₒ B) h ≫ₐ winComp e (win e A) (win e B) := by
  refine (epic_down (A ⊗ₒ B) h).cancel.mp ?_
  erw [← Mor.seq_assoc _ (up _ _), down_up]
  change down A h ⊗ₐ down B h ≫ₐ _ = tau _ (win e A ⊗ₒ win e B) ≫ₐ _
  rw [← wr_seq_wl, Mor.seq_assoc, ← swl_seq_swr]
  rw [← Mor.seq_assoc (winComp ..), ← Mor.seq_assoc (_ ◁ₐ _),
      winComp_subdivide h (killed_win d A) (killed_win e B) (killed_win d B)
        (epic_down _ _) (monic_up _ _) (down_up ..),
      winComp_nat ((killed_win d A).mono h) (killed_win e B)
        (killed_win _ _) (killed_win _ _),
      ← Mor.seq_assoc, ← wr_seq,down_up,tau_tensor_right]

namespace FB
variable [Abel C.op]

@[instance_reducible] def flipS : STFun (FB C).op (FB C.op) where
  toAF := onOp
  mul X Y := FB.mkIso (fun d => (winOp d).mul X Y)
    (fun h => congrArg Mor.op (up_winComp h X.unop Y.unop))
  mul_nat f g := FB.ext (fun d => (winOp d).mul_nat f g)
  assoc X Y Z := FB.ext (fun d => (winOp d).assoc X Y Z)
  braid X Y := FB.ext (fun d => (winOp d).braid X Y)

theorem flipR (X : (FB C).op) :
    ((flipS).mul X (tUnit _)).hom ≫ₐ flipS.map (tRUnit X).hom =
      (tRUnit (flipS X)).hom := by
  apply (tRUnit (flipS X)).inv_isIso.cancel_left.mp
  rw [IsoA.inv_hom]
  apply FB.ext
  intro d
  have e := winComp_unit (killed_win d X.unop)
  rw [← Mor.seq_assoc] at e
  exact congrArg Mor.op e

/-- Duality on formal bundles of an opposite local model. -/
@[instance_reducible] def flip : TFun (FB C).op (FB C.op) where
  toSTFun := flipS
  unit := IsoA.refl _
  runit X := by
    erw [IsoA.refl_hom,tMap_aid,Mor.aid_seq]
    exact flipR _
  lunit X := by
    erw [IsoA.refl_hom,tMap_aid,Mor.aid_seq]
    erw [← tBraid_tRUnit, AF.map_seq, ← Mor.seq_assoc,STFun.braid,Mor.seq_assoc,flipR,
      tBraid_tRUnit]


local instance : Abel C.op.op := inferInstanceAs (Abel C)

@[instance_reducible] def unflipS : STFun (FB C.op).op (FB C) :=
  flipS (C := C.op)

def toUnflip (X : FB C) : IsoA X (unflipS (flip X.op).op) :=
  FB.mkIso (fun _ => IsoA.refl _) (fun h => by
    erw [IsoA.refl_hom, Mor.seq_aid,Mor.aid_seq]
    exact cong h)
where
  cong {a b} (h : a ≤ b) := congrArg Mor.unop (up_onOp X h).symm

@[instance_reducible] def unflip : TFun (FB C.op).op (FB C) where
  toSTFun := unflipS
  unit := toUnflip (tUnit _)
  runit X := by
    apply FB.ext
    intro d
    have e := congrArg ((win d).map) ((flip (C := C.op)).runit X)
    exact e
  lunit X := by
    apply FB.ext
    intro d
    have e := congrArg ((win d).map) ((flip (C := C.op)).lunit X)
    exact e

@[instance_reducible] def bothFlips : TFun (FB C) (FB C) :=
  (flip (C := C)).op.seq unflip

theorem win_both_mul (X Y : FB C) (d : ℝ) :
    (win d).map (bothFlips.mul X Y).hom = aid (win d X ⊗ₒ win d Y) :=
  congrArg Mor.unop ((winOp d).mul X.op Y.op).inv_hom

theorem win_both_unit (d : ℝ) :
    (win d).map (bothFlips (C := C)).unit.hom = aid (win d (tUnit _)) :=
  Mor.aid_seq (aid (win d (tUnit (FB C))))

theorem toUnflip_nat {X Y : FB C} (f : Mor X Y) :
    (toUnflip X).hom ≫ₐ bothFlips.map f = f ≫ₐ (toUnflip Y).hom :=
  FB.ext fun d ↦ (Mor.aid_seq ((win d).map f)).trans (Mor.seq_aid _).symm

end FB
end OAI.NumberTheory.Langlands
