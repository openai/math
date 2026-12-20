/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Margin

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I A : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A}
variable {w : ℝˢ} {D : topS.R}

open Pattern IPred

/-- Trial table. -/
abbrev Selection (A : NSA.Obj.{0}) := Tab A Trials

instance : Nonempty (Selection A) :=
  ⟨iconst A (Classical.ofNonempty)⟩

@[internal] def boxOrder {E : EC.Env} (P : Pool E I) (a : QPack E I A)
    (l : Selection A) : A ⟶ᵢ ℕˢ :=
  opack fun i => slot (P.line (a i)) (hval (l i))

omit [z.Ukulele] in
lemma boxOrder_apply (P : Pool z.E I) (a : QPack z.E I A)
    (l : Selection A) (i) :
    boxOrder P a l i = slot (P.line (a i)) (hval (l i)) := by standardize; rfl

omit [z.Ukulele] in
lemma safe_order (P : Pool z.E I) (a : QPack z.E I A) (l : Selection A) (i) :
    z.Safe (P.line (a i)) (boxOrder P a l i) := by
  rw [z.boxOrder_apply]
  exact z.safe_slot _ (by standardize; exact (l i).isLt)

variable [topS.Small A]

def cartHaul (P : Pool z.E I) (X : z.Z.Pt) (a : QPack z.E I A)
    (s) (l : Selection A) :=
  z.rake X (P.lines a) (boxOrder P a l) s

@[legal] lemma legal_cartHaul : Legal (z.cartHaul (I:=I) (A:=A)) := by unfold cartHaul; legal

lemma cartHaul_more (P : Pool z.E I) (X : z.Z.Pt) (a : QPack z.E I A)
    {s} (l) {i} (hi : i ∉ s) (b : ℕˢ) (lt : b < Trials) :
    ∃ l', z.cartHaul P X a (plus i s) l' =
      z.cartHaul P X a s l ⊔ z.spit X (frac (P.line (a i)) (slot (P.line (a i)) b)) := by
  classical
  obtain ⟨j,e⟩ : ∃ j : HFin Trials, hval j = b := by
    standardize with lt; exact ⟨⟨b,lt⟩,rfl⟩
  refine ⟨set l i j,?_⟩
  unfold cartHaul
  rw [rake_plus, z.boxOrder_apply,set_apply,ite_eq_left rfl,e,lines_apply]
  congr 1
  apply z.rake_congr
  intro k hk
  rw [z.boxOrder_apply,z.boxOrder_apply,set_apply,ite_eq_right (show k ≠ i by rintro rfl; contradiction)]

variable {z}

namespace Bid

variable (e : z.Bid g P X w a D)
include e

lemma cartHaul_bound (s) (l) :
    (((z.cartHaul P X a s l).tr - X.tr) / topS.res w : topS.R) ≤ₐ[g.v] D := by
  have h : ((z.cartHaul P X a s l).tr - X.tr) / topS.res w ≤
      z.scoreRoll P X a (boxOrder P a l) / topS.res w := by
    unfold cartHaul scoreRoll windfall
    rw [← rake_full]
    exact div_le_div_of_nonneg_right (sub_le_sub (Pt.tr_mono (z.rake_mono s)) le_rfl)
      (by rtrop only [e.price])
  rtrop only [h,e.bound _ (z.safe_order P a l),e.price]

lemma cartHaul_one (l i) :
    ((z.cartHaul P X a (plus i emptyP) l).tr - X.tr) / topS.res w =
      z.width w (a i) * z.plunk P (a i) X := by
  rw [cartHaul,rake_plus,rake_empty, sup_eq_right.mpr z.le_spit,
    spit_windfall, lines_apply, (z.safe_order P a l i).cost (e.clear i).soft e.stage.gentle,
    z.plunk_width (e.clear i) e.price]

lemma cartHaul_mod (s l) :
    g.Mod (((z.cartHaul P X a s l).tr - X.tr) / topS.res w).val := by
  have h : X.tr ≤ (z.cartHaul P X a s l).tr := Pt.tr_mono (z.le_rake s)
  rtrop only [e.cartHaul_bound s l,e.price,e.mod,h]

end Bid

end OAI.NumberTheory.RankCircuits.Archive
