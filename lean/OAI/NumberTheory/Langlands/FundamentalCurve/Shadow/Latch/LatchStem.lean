module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.Grip
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # Amplified restriction retaining maximal rank -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac
open Transverse

variable {C S K : Ac.{0}} [Tensor C] [Tensor S] [Tensor K]
variable {r : C → ℝ} {X Y W : C}

def Enters (r : C → ℝ) (p : Mor (Y ⊗ₒ W) (X ⊗ₒ W)) : Prop :=
  r W = 1 ∧ Projects (fun U : C.op => r U.unop) (X := X.op) p.op (r Y) 0

theorem enters (h : Strong (fun U : C.op => r U.unop)) (X Y : C) :
    ∃ (W : C) (p : Mor (Y ⊗ₒ W) (X ⊗ₒ W)), Enters r p :=
  let ⟨W,p,k⟩ := h.project X.op Y.op
  ⟨W.unop,p.unop,k⟩

def stem (p : Mor (Y ⊗ₒ W) (X ⊗ₒ W)) (j : TFun C S)
    {D} (q : Mor (j X) D) : Mor (j (Y ⊗ₒ W)) (D ⊗ₒ j W) :=
  j.map p ≫ₐ (j.mul X W).inv ≫ₐ q ▷ₐ j W

variable {p : Mor (Y ⊗ₒ W) (X ⊗ₒ W)}

theorem stem_seq (j : TFun C S) {D E} (q : Mor (j X) D) (g : Mor D E) :
    stem p j (q ≫ₐ g) = stem p j q ≫ₐ g ▷ₐ j W := by
  simp only [stem,wr_seq,Mor.seq_assoc]

theorem stem_map [Abel K] (j : TFun C S) (i : TFun S K) {D} (q : Mor (j X) D) :
    stem p (j.seq i) (i.map q) = i.map (stem p j q) ≫ₐ (i.mul D (j W)).inv := by
  apply (i.mul D (j W)).hom_monic.cancel.mp
  unfold stem
  simp only [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  erw [i.mul_nat_right]
  rw [AF.map_seq,AF.map_seq]
  congr 1
  change (i.map (j.mul X W).inv ≫ₐ (i.mul (j X) (j W)).inv) ≫ₐ _ = _
  simp

theorem stem_rank {R : Arith} (h : Enters r p)
    (x : Point R) (j : TFun C R.C) (hm : ∀ Z, x (j Z) = r Z)
    {D} {q : Mor (j X) D} (hq : q.Epic) :
    (len x.rep.D).rk (x.rep.F.map (stem p j q)) = min (x D) (r Y) := by
  have m : ∀ Z, len _ (x.rep.F (j Z)) = r Z := fun Z => (x.len_rep _).trans (hm _)
  have g := Winch.rank_before j x.rep.F m h.1 h.2 q
  rw [(len _).rk_epic (x.rep.rightExact.map_epic hq),x.len_rep] at g
  change (len _).rk (x.rep.F.map ((((j.mul Y W).hom ≫ₐ j.map p) ≫ₐ
    (j.mul X W).inv) ≫ₐ _)) = _ at g
  erw [Mor.seq_assoc,Mor.seq_assoc,AF.map_seq,
    (len _).rk_epic_seq (x.rep.rightExact.map_epic (j.mul _ _).hom_epic)] at g
  exact g

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

