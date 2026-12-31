module

public import OAI.NumberTheory.Langlands.FBLMS
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Knife
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.BL.BLIntervalTensor
import OAI.NumberTheory.Langlands.LocalFlare
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Window lattice display of generic cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open FB
open scoped Ac

section
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

variable (A B : Row (FB C)) {d : ℝ}

/-- Window lattice (the `BL.ofSb` interval). -/
def slot (X : Sb (win d A.obj)) : system C A :=
  A.point (BL.ofSb X)

section
omit [GenericKit] [LengthComplete C]

lemma slot_top : slot A (d := d) ⊤ = 0 := by simp [slot]

lemma slot_le (X : Sb (win d A.obj)) : slot A X ≤ 0 := by
  rw [slot,← A.point_base,A.point_le_point]
  exact BL.ofSb_le _

lemma slot_ge (hd : 0 ≤ d) (X : Sb (win d A.obj)) : shift 0 (-d) ≤ slot A X := by
  rw [slot,← A.point_base,← A.point_shift,A.point_le_point]
  exact BL.le_ofSb hd _

lemma slot_mono : Monotone (slot A (d := d)) :=
  fun _ _ h => A.point_le_point.mpr (BL.ofSb_le_ofSb.mpr h)

lemma slot_rank (hd : 0 ≤ d) (X : Sb (win d A.obj)) :
    rk (slot A X) = rk X / A.dim - d := by
  rw [slot,A.rk_point,BL.rk_ofSb hd]
  change A.dim⁻¹ * (rk X - A.dim * d) = _
  rw [mul_sub,inv_mul_cancel_left₀ A.dim_ne_zero,div_eq_inv_mul]

lemma slot_sup (hd : 0 ≤ d) (X Y : Sb (win d A.obj)) :
    slot A (X ⊔ Y) = slot A X ⊔ slot A Y := by
  rw [slot,BL.ofSb_sup hd,A.point_sup]; rfl

lemma slot_mul (hd : 0 ≤ d) (X : Sb (win d A.obj)) (Y : Sb (win d B.obj)) :
    slot (A * B) (d := d) (X.tensor Y) =
      (system C).mul (slot A X) (slot B Y) ⊔ shift 0 (-d) := by
  unfold slot
  rw [← Row.point_tensor,← (A*B).point_base,← Row.point_shift,← Row.point_sup]
  exact congrArg _ (BL.ofSb_tensor hd _ _)

lemma slot_act (hd : 0 ≤ d) (e : A.Iso B) (X : Sb (win d A.obj)) :
    slot B (((win d).map e.hom).push X) = (system C).act e (slot A X) := by
  rw [slot,slot,← Row.point_act,BL.ofSb_push hd]
  congr 1
  let g := (bd C).iso e.toIsoA
  have h : (BL.base B.obj).move (-d) ≤ BF.act g (BL.ofSb X) := by
    rw [← BF.act_bd_base e.toIsoA,← BF.act_move]
    exact (BF.act g).monotone (BL.le_ofSb hd _)
  apply eq_of_forall_ge_iff
  intro Y
  rw [BF.push_le]
  exact ⟨fun k => (BF.act_le g).mpr k.1, fun k => ⟨(BF.act_le g).mp k,h.trans k⟩⟩

end

abbrev Cut := Sb (gen C A.obj)

def coin (d : ℝ) (s : Cut A) := slot A (genRed d s)

lemma coin_mono : Monotone (coin A d) := (slot_mono A).comp (genRed_mono d)

lemma coin_top : coin A d ⊤ = 0 := by rw [coin,genRed_top,slot_top]

lemma coin_mul (hd : 0 ≤ d) (s : Cut A) (t : Cut B) :
    coin (A * B) d (s.tensor t) =
      (system C).mul (coin A d s) (coin B d t) ⊔ shift 0 (-d) := by
  rw [coin,coin,coin,← slot_mul A B hd]
  exact congrArg _ (genRed_tensor ..)

def sale (s : Cut A) := rk s / A.dim

lemma coin_clip (s : Cut A) {e} (hd : 0 ≤ d) (h : d ≤ e) :
    coin A e s ⊔ shift 0 (-d) = coin A d s := by
  unfold coin slot
  rw [← A.point_base,← A.point_shift,← A.point_sup,← genRed_down s h,
    BL.ofSb_push_down hd]; rfl

lemma coin_rank (hd : 0 ≤ d) (s : Cut A) :
    rk (coin A d s) = d * sale A s - d := by
  rw [coin,slot_rank A hd,rk_genRed,max_eq_left hd,sale,mul_div_assoc]

lemma coupon (hd : 0 ≤ d) (s : Cut A) :
    Coupon d (sale A s) 0 (coin A d s) where
  top := slot_le ..
  base := slot_ge A hd _
  rate ht := by
    rw [gap_eq,coin_clip A s ht.1 ht.2,coin_rank _ ht.1,
      BT.rk_shift,LMS.mass,LMS.rk_zero]
    ring

omit [LMS.CompletionTheory] in
lemma sale_mul [Subsingleton (Eval C)] (s : Cut A) (t : Cut B) :
    sale (A * B) (s.tensor t) = sale A s * sale B t := by
  unfold sale
  rw [Row.dim_mul,div_mul_div_comm]
  exact congrArg₂ _ (Sb.rk_tensor ..) rfl

variable {A B}

def along (e : A.Iso B) : Cut A ≃o Cut B :=
  ((gen C).iso e.toIsoA).sub

lemma coin_along (hd : 0 ≤ d) (e : A.Iso B) (s : Cut A) :
    coin B d (along e s) = (system C).act e (coin A d s) := by
  change slot B (genRed d (((gen C).map e.hom).push s)) = _
  rw [genRed_push e.hom_isIso.strictMono,slot_act _ _ hd]; rfl

omit [LMS.CompletionTheory] in
lemma sale_along (e : A.Iso B) (s : Cut A) :
    sale B (along e s) = sale A s :=
  congrArg₂ _ ((len (FG C)).sb_push_monic ((gen C).iso e.toIsoA).hom_monic s)
    e.dim_eq.symm

omit [LMS.CompletionTheory] in
lemma sale_top (A : Row (FB C)) : sale A ⊤ = 1 := by
  unfold sale
  rw [Sb.rk_top,len_gen]
  exact div_self A.dim_ne_zero

end

lemma Coupon.pad {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
    {d p} {o x : S A} (h : Coupon d p o x) (b : S B) :
    Coupon d p (S.mul o b) (S.mul x b) where
  top := S.mul_mono h.top le_rfl
  base := by rw [← S.shift_mul]; exact S.mul_mono h.base le_rfl
  rate ht := by rw [← S.shift_mul,S.gap_mul_left,h.rate ht]

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
