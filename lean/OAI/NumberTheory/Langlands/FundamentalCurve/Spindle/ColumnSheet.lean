module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CellCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Rect
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeValue

/-!
# Sheet copied across columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

omit [Tensor C] in
lemma lenCol [Measured C] (c : Col) (X : C) :
    len C (c.eval X) = Fintype.card c.pos * len C X := by
  induction c with
  | zero => simp [n_zero,Col.eval]
  | one => simp [n_one,Col.eval]
  | plus a b ih jh => rw [Col.eval,Length.bip,ih,jh,n_plus,Nat.cast_add,add_mul]

variable {X : C} {s : Sheet S X} (hs : s.Valid)
include hs

lemma splitCol (c : Col) : (s.col c).r.Split := by
  obtain ⟨π,p,q⟩ := hs.split
  refine ⟨fun i => c.map (π i),fun i => ?_,fun {i j} h => ?_⟩
  · change c.map (s.r.enter i) ≫ₐ c.map (π i) = aid _
    unfold Col.map
    erw [Pack.map_seq,p,Pack.map_id]
  · change c.map (s.r.enter i) ≫ₐ c.map (π j) = 0
    unfold Col.map
    rw [Pack.map_seq,q h]
    apply (c.pack _).ext_out
    simp

section
variable [TensorExact C]

lemma rangeCol_le (c : Col) : (s.col c).inc.range ≤ S.carrier (s.col c).r := by
  rw [← Sb.ker_proj (S.carrier (s.col c).r),Mor.range_le_ker_iff]
  apply (c.pack X).ext_out
  intro j
  rw [← Mor.seq_assoc,Mor.seq_zero,← Mor.range_le_ker_iff,Sb.ker_proj]
  change (_ ≫ₐ seat s c).range ≤ _
  rw [seat_leg,Mor.range_seq]
  let f := (c.pack s.E).inc j
  change (S.move s.w f).push s.inc.range ≤ _
  erw [hs.range,Mor.push_le_iff]
  refine Finset.sup_le fun i _ => Mor.push_le_iff.mp
    (le_trans ?_ (Finset.le_sup (f := S.sector (s.col c).r) (Finset.mem_univ i)))
  change ((aid _) ⊗ₐ S.amp.map f).push ((S.matched (s.r.mat i)).tensor
      (S.amp.map (s.r.enter i)).range) ≤
    (S.matched (s.r.mat i)).tensor (S.amp.map (c.map (s.r.enter i))).range
  have e : s.r.enter i ≫ₐ f = (c.pack _).inc j ≫ₐ c.map (s.r.enter i) :=
    (Pack.inc_map ..).symm
  rw [Sb.push_tensor,Mor.aid_push,← Mor.range_seq,← AF.map_seq,e,AF.map_seq]
  exact Sb.tensor_mono le_rfl (Mor.range_seq_le ..)

end


omit hs [Tensor C] in
lemma sum_rk_sup [Measured C] {ι : Type} (u : Finset ι) (f : ι → Sb X) :
    rk (u.sup f) ≤ ∑ i ∈ u, rk (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [Sb.rk_bot]
  | insert i u h ih =>
    rw [Finset.sup_insert,Finset.sum_insert h]
    have nn : 0 ≤ rk (f i ⊓ u.sup f) := (len C).nonneg _
    linarith [rk_sup_add_rk_inf (f i) (u.sup f)]

variable [Measured C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

omit hs in
lemma sizeSector {s : Sheet S X} (h : s.r.Split) (i) :
    rk (S.sector s.r i) = rk (S.matched (s.r.mat i)) * len N (s.r.p i) := by
  obtain ⟨π,p,_⟩ := h
  have m : (S.amp.map (s.r.enter i)).Monic :=
    .of_seq (g := S.amp.map (π i)) (by rw [← AF.map_seq,p,AF.map_aid]; intro x y; simp)
  have a : rk (S.amp.map (s.r.enter i)).range = _ :=
    (len C).rk_monic m
  rw [Stage.sector,sizeTensor,a,Booth.laws.amp.len_eq]

lemma sizeSectorCol (c : Col) (i) :
    rk (S.sector (s.col c).r i) = Fintype.card c.pos * rk (S.sector s.r i) := by
  erw [sizeSector (splitCol hs c),sizeSector hs.split]
  change rk (S.matched (s.r.mat i)) * len N (c.eval (s.r.p i)) = _
  rw [lenCol,mul_left_comm]

lemma sheetCol (c : Col) : (s.col c).Valid := by
  have hs' : Board s := ⟨hs.monic,hs.reg_top Booth.laws⟩
  have mon := (hs'.col c).monic
  refine ⟨hs.inhabited,splitCol hs c,mon,?_⟩
  by_contra e
  have h := rk_strictMono ((rangeCol_le hs c).lt_of_ne e)
  have a : rk (s.col c).inc.range = _ := (len C).rk_monic mon
  rw [a,lenCol] at h
  refine h.not_ge ((sum_rk_sup _ _).trans ?_)
  rw [← hs.sum_sector,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by erw [sizeSectorCol hs, ← hs.push_sector,
    hs'.rkPush]

lemma eulerCol (c : Col) (P Q : M.Sq s.slot) :
    (s.col c).euler P Q = Fintype.card c.pos * s.euler P Q := by
  unfold Sheet.euler Stage.euler
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Sb.rk_eq,sizeSectorCol hs,mul_assoc]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
