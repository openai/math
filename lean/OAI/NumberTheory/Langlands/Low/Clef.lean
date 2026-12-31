module

public import OAI.NumberTheory.Langlands.Low.Gear
public import OAI.NumberTheory.Langlands.LowFlip
public import OAI.NumberTheory.Langlands.LatticeModifications.Tone.Clef

/-!
# Clef on actual windows

Compatibility of the tail rectangle test on opposite wires with the prefix
test uses the comparison isomorphism for windows of formal bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open LatticeModifications
open scoped Ac WindowOp

variable {C M N : Ac.{0}} [Tensor M] [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] [Abel C.op]
  (F : TFun N (FB C.op))

local notation "J" => unflip F

theorem unflip_comp (d : ℝ) (X Y : N) :
    (win d).map ((J).mul X.op Y.op).inv ≫ₐ
      winComp d (win d (J X.op)) (win d (J Y.op)) =
      ((win d).map (F.mul X Y).hom).unop := by
  let e := (win d).iso ((J).mul X.op Y.op)
  let g := (win d).iso (F.mul X Y)
  have h : e.hom = winComp d (win d (J X.op)) (win d (J Y.op)) ≫ₐ g.inv.unop := rfl
  change e.inv ≫ₐ _ = g.hom.unop
  apply e.hom_isIso.cancel_left.mp
  erw [← Mor.seq_assoc, e.hom_inv, h, Mor.seq_assoc]
  erw [← Mor.unop_seq, g.hom_inv]
  exact (Mor.aid_seq _).trans (Mor.seq_aid _).symm

theorem unflip_pref (d : ℝ) {X Y Z : N} (f : Mor (X ⊗ₒ Y) Z) :
    prefArrow d ((J).map f.op ≫ₐ ((J).mul X.op Y.op).inv) =
      ((win d).map (F.map f)).unop ≫ₐ ((win d).map (F.mul X Y).hom).unop := by
  erw [prefArrow, AF.map_seq, Mor.seq_assoc, unflip_comp F d X Y]
  rfl

private theorem fence_eq {X Y : C} (a : Sb X) (b : Sb Y) :
    (a.op.tensor b.op).unop = a.fence b := by
  erw [a.op_eq_range, b.op_eq_range, ← Mor.range_tensor, Sb.unop_range]
  rfl

private theorem gap_flip {D : Ac} [Abel D] [Measured D] [Abel D.op]
    {X : D} (a b : Sb X) : gap b a = gap a.op b.op := by
  rw [gap_eq, gap, ← Sb.op_sup]
  change (len D).sb _ - (len D).sb _ = (len D.op).sb _ - (len D.op).sb _
  rw [len_sb_op, len_sb_op, sup_comm]
  abel

private theorem fence_eq' {X Y : C.op} (a : Sb X) (b : Sb Y) :
    (a.tensor b).unop = a.unop.fence b.unop := by
  erw [← fence_eq, Sb.op_unop, Sb.op_unop]
  rfl

variable [Subsingleton (Eval C)]
  {d : ℝ} (hd : 0 < d)

/-- Clef of a gear on opposite formal bundles. -/
@[instance_reducible]
def clef : Tone.Clef (gear F hd) C where
  «J» := J
  ramp _ := Sb.unopOrderIso _
  cost {X} a b := by
    change Sb (win d (F X)) at a b
    change gap b.unop a.unop = gap a b
    erw [gap_flip, Sb.op_unop, Sb.op_unop]
    rfl
  back {X} t a := Sb.unop_pull _ _
  spectator {X} a Y := by
    change Sb (win d (F X)) at a
    change (((win d).map (F.mul X Y).hom).push (a.tensor ⊤)).unop =
      ((win d).map ((J).mul X.op Y.op).hom).push (a.unop.tensor ⊤)
    erw [Sb.unop_push, ← unflip_comp F d X Y, Mor.seq_pull]
    let s : Sb (win d (J X.op)) := a.unop
    have h := winComp_pull_tensor_top (killed_win ..) s (J Y.op)
    have k : s.op = a := Sb.op_unop a
    erw [k] at h
    erw [h]
    exact (((win d).iso ((J).mul X.op Y.op)).push_eq_pull _).symm
  leads {X Y Z} f a b c := by
    change Sb (win d (F X)) at a
    change Sb (win d (F Y)) at b
    change Sb (win d (F Z)) at c
    change ((win d).map (F.map f)).push
        (((win d).map (F.mul X Y).hom).push (a.tensor b)) ≤ c ↔
      c.unop ≤ (prefArrow d ((J).map f.op ≫ₐ ((J).mul X.op Y.op).inv)).pull
        (a.unop.fence b.unop)
    erw [← Sb.unop_le_unop, Sb.unop_push, Sb.unop_push, fence_eq', ← Mor.seq_pull,
      unflip_pref F d f]
    rfl

theorem clef_restrict (G : TFun M (FB C)) (W : TFun M.op N)
    (h : flip G = W.seq F) :
    W.op.seq (clef F hd).J = (G : TFun M.op.op (FB C)) := by
  change W.op.seq (unflip F) = G
  rw [← unflip_seq, ← h, unflip_flip]

end OAI.NumberTheory.Langlands.Low
