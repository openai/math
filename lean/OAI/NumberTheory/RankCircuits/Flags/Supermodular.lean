/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Apartment

/-!
# Lifting supermodular functions
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open HX NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Intersection first. -/
def Supermodular {α β : Type*} [Lattice α] [Add β] [LE β] (h : α → β) : Prop :=
  ∀ a b, h a + h b ≤ h (a ⊓ b) + h (a ⊔ b)

/-- Intersection first. -/
def Submodular {α β : Type*} [Lattice α] [Add β] [LE β] (h : α → β) : Prop :=
  ∀ a b, h (a ⊓ b) + h (a ⊔ b) ≤ h a + h b

namespace HX.Obj.Flag

variable (X Y : V.Flag) (h : V.Sub → G.R)

theorem lift_nonneg (k : ∀ a, 0 ≤ h a) (bot : h ⊥ = 0) (top : h ⊤ = 0)
    (l : Legal h := by legal) : 0 ≤ X.lift h := by
  layer t; rw [cut_zero]; split <;> simpa [bot,top] using k (X.cut t)

theorem lift_scale (a) (ma : G.Mod a := by score_mod) (l : Legal h := by legal) :
    (X.scale a ma).lift h = max (G.res a) 0 * X.lift h := by
  obtain ⟨_,x,o⟩ := X.ordered_frame
  rw [(o.scale a ma).lift h,o.lift h]
  focus_sum
  intro; rw [Frame.Code.res_scale,mul_assoc]

theorem lift_shift (a) (ma : G.Mod a := by score_mod) (l : Legal h := by legal) :
    (X.shift a ma).lift h = X.lift h + G.res a * (h ⊤ - h ⊥) := by
  obtain ⟨F,x,o⟩ := X.ordered_frame
  rw [(o.shift a ma).lift h,o.lift h,← F.sum_step h]
  focus_sum
  intro; rw [Frame.Code.res_shift,add_mul]

@[simp] theorem tr_shift (a ma) :
    (X.shift a ma).tr = X.tr + G.res a * V.dim := by
  rw [tr,X.lift_shift Sub.dim a ma,Sub.dim_bot,sub_zero]
  rfl

@[simp] theorem tr_scale (a ma) : (X.scale a ma).tr = max (G.res a) 0 * X.tr :=
  X.lift_scale Sub.dim a ma

@[simp] theorem tr_add : (X + Y).tr = X.tr + Y.tr := by
  obtain ⟨_,x,y,_⟩ := X.frame Y
  rw [(x.add y).tr,x.tr,y.tr]
  focus_sum
  intro; rw [Frame.Code.res_add,add_mul]

end HX.Obj.Flag

variable {h : V.Sub → G.R}

theorem Submodular.neg (s : Submodular h) : Supermodular (fun a => -h a) :=
  fun a b => by linarith [s a b]
theorem Supermodular.neg (s : Supermodular h) : Submodular (fun a => -h a) :=
  fun a b => by linarith [s a b]

theorem Supermodular.lift (s : Supermodular h) (l : Legal h := by legal) :
    Supermodular (fun X : V.Flag => X.lift h) := by
  intro X Y; layer t; simp only [Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]

theorem Submodular.lift (s : Submodular h) (l : Legal h := by legal) :
    Submodular (fun X : V.Flag => X.lift h) := by
  intro X Y; layer t; simp only [Obj.Flag.cut_inf,Obj.Flag.cut_sup]
  linarith [s (X.cut t) (Y.cut t)]

theorem Supermodular.defect (s : Supermodular h) (F : V.Frame) (a)
    (l : Legal h := by legal) : 0 ≤ F.defect h a := by
  unfold Obj.Frame.defect; focus_sum
  intro i; unfold Obj.Frame.gap
  linarith [s (F.pre i) (F.post i ⊓ a)]

theorem Supermodular.lift_add (s : Supermodular h) (X Y : V.Flag)
    (l : Legal h := by legal) :
    X.lift h + Y.lift h ≤ (X+Y).lift h := by
  obtain ⟨F,x,y,o⟩ := X.frame Y
  have p (Z : V.Flag) : 0 ≤ Z.lift (F.defect h) :=
    Z.lift_nonneg _ (fun a => s.defect F a) (F.defect_bot h) (F.defect_top h)
  rw [x.lift_add y o h]; linarith [p X,p Y]

theorem Submodular.lift_add (s : Submodular h) (X Y : V.Flag)
    (l : Legal h := by legal) :
    (X+Y).lift h ≤ X.lift h + Y.lift h := by
  simpa only [Obj.Flag.lift_neg _ _ l,← neg_add,neg_le_neg_iff] using s.neg.lift_add X Y

theorem Supermodular.lift_seg (s : Supermodular h) (X Y : V.Flag) {t : ℝˢ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (l : Legal h := by legal) :
    (1 - G.res t) * X.lift h + G.res t * Y.lift h ≤ (X.seg Y t).lift h := by
  unfold Obj.Flag.seg
  refine le_trans ?_ (s.lift_add _ _)
  rw [X.lift_scale h _ _,Y.lift_scale h _ _,max_eq_left lo,min_eq_left hi,
    show max (G.res (1-t)) 0 = 1-G.res t by rtrop,
    max_eq_left (show 0 ≤ G.res t by rtrop)]

theorem Submodular.lift_seg (s : Submodular h) (X Y : V.Flag) {t : ℝˢ}
    (lo : 0 ≤ t) (hi : t ≤ 1) (l : Legal h := by legal) :
    (X.seg Y t).lift h ≤ (1 - G.res t) * X.lift h + G.res t * Y.lift h := by
  simpa only [Obj.Flag.lift_neg _ _ l,mul_neg,← neg_add,neg_le_neg_iff]
    using s.neg.lift_seg X Y lo hi

end OAI.NumberTheory.RankCircuits
