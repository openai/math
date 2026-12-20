/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Frame

/-!
# Reading flags in a frame
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Frame
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Coordinates on a frame. We only use these statically, not as a legal
type: legality of scores applies over the internal frame index. -/
structure Code (F : V.Frame) (X : V.Flag) where
  val : F.index → ℝˢ
  mod (i) : G.Mod (val i)
  legal_val : Legal val
  low (i) : F.low i ≤ X.cut (val i)
  high {i t} : val i < t → X.cut t ≤ F.high i

namespace Code
attribute [legal] legal_val
attribute [trop_trigger val] mod

variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

def res (i) := G.res' (x.val i) (x.mod i)

@[legal] theorem legal_res : Legal x.res := by unfold res; legal

theorem marks (t) : F.Marks (X.cut t) (fun i => t ≤ x.val i) :=
  ⟨by legal,fun h => (x.low _).trans (X.antitone h), fun h => x.high (not_le.mp h)⟩

theorem le_iff : X ≤ Y ↔ ∀ i, 0 < F.mass i → x.val i ≤ y.val i :=
  ⟨fun h i w => ((x.marks _).le_iff (y.marks _)).mp (h (x.val i)) i w le_rfl,
   fun h t => ((x.marks t).le_iff (y.marks t)).mpr (fun i w k => le_trans k (h i w))⟩

theorem eq_iff : X = Y ↔ ∀ i, 0 < F.mass i → x.val i = y.val i := by
  rw [le_antisymm_iff,x.le_iff y,y.le_iff x]
  simp only [le_antisymm_iff,forall_and]

theorem within_iff (a b) :
    X.Within a b ↔ ∀ i, 0 < F.mass i → a ≤ x.val i ∧ x.val i ≤ b := by
  constructor
  · intro h i w
    refine ⟨(F.marks_top.le_iff (x.marks a)).mp (h.low le_rfl).ge i w trivial, ?_⟩
    exact le_of_not_gt fun k =>
      ((x.marks _).le_iff F.marks_bot).mp (h.high k).le i w le_rfl
  · intro h
    constructor
    · intro t ht
      exact top_unique ((F.marks_top.le_iff (x.marks t)).mpr fun i w _ => ht.trans (h i w).1)
    · intro t ht
      exact bot_unique (((x.marks t).le_iff F.marks_bot).mpr fun i w =>
        not_le.mpr ((h i w).2.trans_lt ht))

theorem box_iff (b) : X.box b ↔ ∀ i, 0 < F.mass i → |x.val i| ≤ b := by
  simp only [Flag.box,x.within_iff,abs_le]

/-- A code with all cumulative steps included. -/
def Ordered := ∀ i, F.post i ≤ X.cut (x.val i)

end Code

def const (F : V.Frame) (a) (ma : G.Mod a := by score_mod) : F.Code (V.const a ma) where
  val _ := a
  mod _ := ma
  legal_val := by legal
  low _ := by simp
  high k := by simp [not_le.mpr k]

def zero (F : V.Frame) : F.Code 0 := F.const 0

namespace Code
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

def inf : F.Code (X ⊓ Y) where
  val i := min (x.val i) (y.val i)
  mod i := (x.mod i).min (y.mod i)
  legal_val := by legal
  low i := ((x.marks _).inf (y.marks _)).yes ⟨min_le_left ..,min_le_right ..⟩
  high k := ((x.marks _).inf (y.marks _)).no (mt le_min_iff.mpr (not_le.mpr k))

def sup : F.Code (X ⊔ Y) where
  val i := max (x.val i) (y.val i)
  mod i := (x.mod i).max (y.mod i)
  legal_val := by legal
  low i := ((x.marks _).sup (y.marks _)).yes (le_max_iff.mp le_rfl)
  high k := ((x.marks _).sup (y.marks _)).no (mt le_max_iff.mpr (not_le.mpr k))

def combine (f) (h : Flag.CanCombine G f) : F.Code (X.combine Y f h) where
  val i := f (x.val i) (y.val i)
  mod i := h.mod (x.mod i) (y.mod i)
  legal_val := by have l : Legal f := h.legal; legal
  low i := (le_inf (x.low i) (y.low i)).trans (Flag.le_cut_combine le_rfl)
  high k := Flag.cut_combine_le.mpr fun a b w =>
    ((x.marks a).inf (y.marks b)).no fun ⟨e,d⟩ => not_le.mpr k (w.trans (h.mono e d))

def rescore (f m b) (l : Legal f := by legal) : F.Code (X.rescore f m b l) :=
  x.combine x _ _
def add : F.Code (X + Y) := x.combine y _ _

def shift (a) (ma : G.Mod a := by score_mod) : F.Code (X.shift a ma) :=
  x.rescore _ _ _ _
def scale (a) (ma : G.Mod a := by score_mod) : F.Code (X.scale a ma) :=
  x.rescore _ _ _ _
def seg (t) : F.Code (X.seg Y t) :=
  (x.scale _ _).add (y.scale _ _)
def clamp (a b) (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    F.Code (X.clamp a b ma mb) :=
  (x.sup (F.const a ma)).inf (F.const b mb)
def clip (b) (mb : G.Mod b := by score_mod) : F.Code (X.clip b mb) :=
  x.clamp _ _ _ _

@[simp] theorem val_seg (t i) : (x.seg y t).val i =
    (1 - min (max t 0) 1) * x.val i + min (max t 0) 1 * y.val i := by
  let s := min (max t 0) 1
  change max (1-s) 0 * _ + max s 0 * _ = _
  rw [max_eq_left (by unfold s; trop : 0 ≤ 1-s), max_eq_left (by unfold s; trop : 0 ≤ s)]

theorem res_eq (i) : x.res i = G.res (x.val i) := rfl

@[simp] theorem val_zero (i) : (F.zero).val i = 0 := rfl
@[simp] theorem val_const (a ma i) : (F.const a ma).val i = a := rfl
@[simp] theorem val_inf (i) : (x.inf y).val i = min (x.val i) (y.val i) := rfl
@[simp] theorem val_sup (i) : (x.sup y).val i = max (x.val i) (y.val i) := rfl
@[simp] theorem val_add (i) : (x.add y).val i = x.val i + y.val i := rfl
@[simp] theorem val_shift (a ma i) : (x.shift a ma).val i = x.val i + a := rfl
@[simp] theorem val_scale (a ma i) : (x.scale a ma).val i = max a 0 * x.val i := rfl
@[simp] theorem val_clamp (a b ma mb i) : (x.clamp a b ma mb).val i = min (max (x.val i) a) b :=
  rfl
@[simp] theorem val_clip (b mb i) : (x.clip b mb).val i = min (max (x.val i) (-b)) b := rfl
@[simp] theorem val_combine (f h i) : (x.combine y f h).val i = f (x.val i) (y.val i) := rfl
@[simp] theorem val_rescore (f m b l i) : (x.rescore f m b l).val i = f (x.val i) := rfl

@[simp] theorem res_zero (i) : (F.zero).res i = 0 := Scale.res_zero
@[simp] theorem res_const (a ma i) : (F.const a ma).res i = (G.res a) := rfl
@[simp] theorem res_inf (i) : (x.inf y).res i = min (x.res i) (y.res i) :=
  Scale.res_min (x.mod i) (y.mod i)
@[simp] theorem res_sup (i) : (x.sup y).res i = max (x.res i) (y.res i) :=
  Scale.res_max (x.mod i) (y.mod i)
@[simp] theorem res_add (i) : (x.add y).res i = x.res i + y.res i :=
  Scale.res_add (x.mod i) (y.mod i)
@[simp] theorem res_shift (a ma i) : (x.shift a ma).res i = x.res i + (G.res a) :=
  Scale.res_add (x.mod i) ma
@[simp] theorem res_scale (a ma i) : (x.scale a ma).res i = max (G.res a) 0 * x.res i := by
  rw [res_eq,val_scale,Scale.res_mul (ma.max G.mod_zero) (x.mod i),
    Scale.res_max ma G.mod_zero,Scale.res_zero,res_eq]
@[simp] theorem res_clamp (a b ma mb i) :
    (x.clamp a b ma mb).res i = min (max (x.res i) (G.res a)) (G.res b) := by
  simp [clamp,Flag.clamp]
@[simp] theorem res_clip (b mb i) :
    (x.clip b mb).res i = min (max (x.res i) (-G.res b)) (G.res b) := by
  simp [clip,Flag.clip,Scale.res_neg]

@[simp] theorem res_seg (t i) : (x.seg y t).res i =
    (1 - G.res (min (max t 0) 1)) * x.res i + G.res (min (max t 0) 1) * y.res i := by
  let s := min (max t 0) 1
  have m : G.Mod s := by unfold s; trop
  simp only [res_eq,val_seg]
  rw [Scale.res_add ((G.mod_one.sub m).mul (x.mod i)) (m.mul (y.mod i)),
    Scale.res_mul (G.mod_one.sub m) (x.mod i),Scale.res_mul m (y.mod i),
    Scale.res_sub G.mod_one m,Scale.res_one]

variable {x}
theorem Ordered.rescore (o : x.Ordered) (f m b l) : (x.rescore f m b l).Ordered :=
  fun i => (o i).trans (Flag.le_cut_rescore le_rfl)
theorem Ordered.scale (o : x.Ordered) (a) (ma : G.Mod a := by score_mod) :
    (x.scale a ma).Ordered := o.rescore _ _ _ _
theorem Ordered.shift (o : x.Ordered) (a) (ma : G.Mod a := by score_mod) :
    (x.shift a ma).Ordered := o.rescore _ _ _ _

open Tally

theorem Ordered.defect_zero (o : x.Ordered) (h : V.Sub → G.R) (t)
    (l : Legal h := by legal) : F.defect h (X.cut t) = 0 := by
  unfold defect; focus_sum
  intro i
  rcases le_or_gt t (x.val i) with e|e
  · rw [inf_of_le_left ((o i).trans (X.antitone e))]
    exact gap_of_le _ (F.pre_le_post i)
  · exact gap_of_ge _ (F.outside (x.high e))

variable (x)

/-- A function additive on marked sets lifts by the usual score formula. -/
theorem lift_eq (h : V.Sub → G.R) (w : F.index → G.R)
    (e : ∀ {a p} [DecidablePred p], F.Marks a p →
      h a - h ⊥ = Scale.sum (fun i => if p i then w i else 0))
    (lh : Legal h := by legal) (lw : Legal w := by legal) :
    X.lift h = Scale.sum (fun i => x.res i * w i) := by
  have eq : (fun i => x.res i * w i) =
      fun i => (Piece.stair (x.val i) (x.mod i) (w i)).integral :=
    funext fun i => (Piece.integral_stair ..).symm
  rw [eq]; layer t
  rw [← sub_sub_sub_cancel_right _ _ (h ⊥),e (x.marks t),e (F.zero.marks t)]
  focus_sum
  intro; rfl

theorem lift_defect (h : V.Sub → G.R) (l : Legal h := by legal) :
    X.lift h + X.lift (F.defect h) = Scale.sum (fun i => x.res i * F.step h i) := by
  rw [← Flag.lift_add _ _ _]
  refine x.lift_eq _ _ ?_
  intro a p _ m
  rw [← m.formula h, F.defect_bot h]
  ring

theorem Ordered.lift {x : F.Code X} (o : x.Ordered)
    (h : V.Sub → G.R) (l : Legal h := by legal) :
    X.lift h = Scale.sum (fun i => x.res i * F.step h i) := by
  rw [← x.lift_defect h,left_eq_add]
  layer t
  rw [o.defect_zero h,Flag.cut_zero]
  split <;> simp [F.defect_bot h,F.defect_top h]

theorem lift_add (o : (x.add y).Ordered)
    (h : V.Sub → G.R) (l : Legal h := by legal) :
    (X+Y).lift h =
      (X.lift h + X.lift (F.defect h)) + (Y.lift h + Y.lift (F.defect h)) := by
  rw [o.lift h,x.lift_defect h,y.lift_defect h]
  focus_sum
  intro; rw [res_add,add_mul]

theorem tr : X.tr = Scale.sum (fun i => x.res i * F.mass i) := by
  refine x.lift_eq Sub.dim F.mass ?_
  intro _ _ _ m
  rw [Sub.dim_bot,sub_zero,m.dim]

end Code

end OAI.NumberTheory.RankCircuits.HX.Obj.Frame
