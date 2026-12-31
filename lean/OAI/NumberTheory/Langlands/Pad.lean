module

public import OAI.NumberTheory.Langlands.LMS.CenterGeo
public import OAI.NumberTheory.Langlands.EN.SwapDefs
public import OAI.NumberTheory.Langlands.PadDefs
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Pad descent from ambient points to centered geometry -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped SG

namespace SGFun

open GA
variable {G H : SG}

private def pad (X Y : G) : GA ((X ⋄₉ Y) ⋄₉ Y) ((X ⋄₉ Y) ⋄₉ Y) :=
  .assoc X Y Y ≫₉ (.id X ⊗₉ .braid Y Y) ≫₉ (GA.assoc X Y Y).inv

private theorem pad_nat (F : SGFun G H) (X Y : G) :
    F.mul X Y ⊗₉ .id (F Y) ≫₉ F.mul _ _ ≫₉ F.map (pad X Y) =
      pad (F X) (F Y) ≫₉ F.mul X Y ⊗₉ .id (F Y) ≫₉ F.mul _ _ := by
  rw [← cancel_right (F.map (.assoc X Y Y))]
  simp only [pad,map_seq,map_inv,seq_assoc,inv_seq,seq_id]
  rw [ra₉% F.assoc,F.assoc]
  simp only [inv_seq_assoc]
  rw [← F.mul_nat_right, ← ra₉% id_tensor_seq, F.braid,id_tensor_seq,seq_assoc]

end SGFun

namespace LMS

open EN

variable {K : LabelKit} {D : Ac.{0}} [Tensor D] [Rows D]
    (S : LMS D) (F : SGFun K.groupoid (Row.core D))

private theorem pad_iso (A B : Lab K) :
    (((F.mulIso A B).mul (.refl (F.row B))).trans (F.mulIso (A.prod B) B)).trans
      (F.iso (swapPad A B)) =
    Row.Iso.trans (.padFlip (F.row A) (F.row B))
      (((F.mulIso A B).mul (.refl (F.row B))).trans (F.mulIso (A.prod B) B)) :=
  (GA.seq_assoc ..).trans (F.pad_nat A B)

theorem center_padDescend [CenterAPI.{0}] (hp : ∀ A B, S.Pad (F.row A) (F.row B)) :
    PadDescend (S.centerGeo F) := by
  intro A B x hx
  let z := S.act (F.mulIso A B).symm (S.unCenter F x)
  have he : S.act (F.mulIso A B) z = S.unCenter F x := by
    unfold z
    rw [ ← act_trans,Row.Iso.symm_trans_self,act_refl]
  let e := ((F.mulIso A B).mul (.refl (F.row B))).trans (F.mulIso (A.prod B) B)
  have hm : S.act e (S.mul z 0) = S.unCenter F (x ⊗ₑ 0) := by
    rw [act_trans,S.act_mul,he,act_refl]
    rfl
  have hs : S.act (.padFlip (F.row A) (F.row B)) (S.mul z 0) = S.mul z 0 := by
    apply S.act_injective e
    rw [← S.act_trans, ← pad_iso F A B,S.act_trans,hm,← unCenter_push,hx]
  obtain ⟨y,hy⟩ := hp A B z hs
  have hc : S.Centered y := by
    have hz : S.Centered z := (S.centered_unCenter F x).act _
    rw [hy,S.centered_iff,S.cross_mul_left,S.cross_zero_left,add_zero] at hz
    rw [S.centered_iff]
    rwa [cross_comm,cross_mul_left,cross_zero_left,add_zero] at hz
  rw [hy] at he
  exact ⟨S.asCenter F y hc, S.unCenter_injective F he.symm⟩

end LMS
end OAI.NumberTheory.Langlands
