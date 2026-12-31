module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat

/-!
# Isomorphism calculus for sheet frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k l : Type} [Field k] [Field l] {D : Display k} {E : Display l}
variable {S T U : Type} {P : Sheet D S} {Q : Sheet D T} {R : Sheet D U}
variable {ι j n : Type} [Fintype ι] [Fintype j] [Fintype n]
  [DecidableEq ι] [DecidableEq j] [DecidableEq n]

/-- Sheet isomorphism. -/
structure Knot (P : Sheet D S) (Q : Sheet D T) extends SheetMap P Q where
  bij (X x) : Function.Bijective (val X x)

namespace Knot
variable (u : Knot P Q)

abbrev refl (P : Sheet D S) : Knot P P := ⟨.id P,fun _ _ => Function.bijective_id⟩

abbrev trans (g : Knot Q R) : Knot P R :=
  ⟨g.toSheetMap.comp u.toSheetMap, fun X x => (g.bij X x).comp (u.bij X x)⟩

def symm : Knot Q P where
  val X x := (Equiv.ofBijective _ (u.bij X x)).symm
  bij X x := Equiv.bijective _
  locally X := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    refine ((u.locally X).eventually_eq x).mono fun y h => ?_
    simp only [h]
  natural {X Y} f x t := (u.bij X x).1 (by
    rw [u.natural]
    have h X x s : u.val X x ((Equiv.ofBijective _ (u.bij X x)).symm s) = s :=
      (Equiv.ofBijective _ (u.bij X x)).apply_symm_apply _
    rw [h,h])
@[simp] theorem symm_val_val (X x s) : u.symm.val X x (u.val X x s) = s :=
  (Equiv.ofBijective _ (u.bij X x)).symm_apply_apply s

@[simp] theorem val_symm_val (X x t) : u.val X x (u.symm.val X x t) = t :=
  (Equiv.ofBijective _ (u.bij X x)).apply_symm_apply t

abbrev view {e : Retag l k} (a : View e E D) : Knot (P.view a) (Q.view a) where
  val X := u.val (a.obj X)
  bij _ _ := u.bij _ _
  locally _ := u.locally _
  natural f x s := by
    have h := u.natural (a.map f) x s
    rw [a.locMap_map] at h
    exact h
end Knot

abbrev transport {e : Retag l k} (a : View e E D) (B : SheetBundle P ι) :
    SheetBundle (P.view a) ι where
  mat f := B.mat (a.map f)
  mat_id _ _ _ := by rw [a.map_id, B.mat_id]
  mat_comp _ _ _ _ := by rw [a.map_comp, B.mat_comp, a.locMap_map]; rfl
open SheetBundle

/-- Bundles are isomorphic (matrices of continuous functions). -/
def Alike (B : SheetBundle P ι) (C : SheetBundle P j) : Prop :=
  ∃ (f : B.Hom C) (g : C.Hom B), g.comp f = .id B ∧ f.comp g = .id C

namespace Alike

variable {B : SheetBundle P ι} {C : SheetBundle P j} {A : SheetBundle P n}

theorem refl (B : SheetBundle P ι) : Alike B B :=
  ⟨.id _,.id _,by simp⟩

theorem symm : Alike B C → Alike C B
  | ⟨f,g,h,j⟩ => ⟨g,f,j,h⟩

theorem trans : Alike B C → Alike C A → Alike B A := by
  rintro ⟨f,g,h,a⟩ ⟨p,q,s,t⟩
  exact ⟨p.comp f,g.comp q,
    by rw [Hom.assoc,← Hom.assoc q,s,Hom.id_comp,h],
    by rw [Hom.assoc,← Hom.assoc f,a,Hom.id_comp,t]⟩

theorem of_gauge {A : SheetBundle P ι} (f : B.Gauge A) : Alike B A := ⟨_,_,f.iso⟩

theorem relabel (h : Alike B C) (v : SheetMap Q P) :
    Alike (B.reindex v) (C.reindex v) := by
  obtain ⟨f,g,a,b⟩ := h
  exact ⟨f.reindex v,g.reindex v,congrArg (Hom.reindex · v) a,congrArg (Hom.reindex · v) b⟩
variable {e : Retag l k} (v : View e E D)

private def shift (f : B.Hom C) : (transport v B).Hom (transport v C) where
  val X := f.val (v.obj X)
  natural g x s := by
    have h := f.natural (v.map g) x s
    rw [v.locMap_map] at h
    exact h

theorem move (h : Alike B C) : Alike (transport v B) (transport v C) := by
  obtain ⟨f,g,a,b⟩ := h
  exact ⟨shift v f,shift v g,congrArg (shift v) a,congrArg (shift v) b⟩

theorem flatten [Fintype S] [DecidableEq S] (h : Alike B C) :
    Alike B.flat.single C.flat.single := by
  obtain ⟨f,g,a,b⟩ := h
  exact ⟨f.flat,g.flat,
    by rw [← Hom.comp_flat,a,Hom.id_flat],
    by rw [← Hom.comp_flat,b,Hom.id_flat]⟩

end Alike

theorem bundle_ext {B A : SheetBundle P ι}
    (h : ∀ {X Y} (f : X ⟶ Y) x s, B.mat f x s = A.mat f x s) : B = A := by
  have : @B.mat = @A.mat := by
    funext X Y f
    exact ContinuousMap.ext fun _ => funext (h f _)
  cases B; cases A; cases this; rfl

/-- Isomorphic over a sheet isomorphism. -/
def Aligned (u : Knot P Q) (B : SheetBundle P ι) (C : SheetBundle Q j) : Prop :=
  Alike B (C.reindex u.toSheetMap)
namespace Aligned

variable {B : SheetBundle P ι} {C : SheetBundle Q j} {A : SheetBundle R n}
variable {u : Knot P Q} {v : Knot Q R}

theorem refl (B : SheetBundle P ι) : Aligned (.refl _) B B := Alike.refl B

theorem trans (h : Aligned u B C) (g : Aligned v C A) :
    Aligned (u.trans v) B A :=
  Alike.trans h (Alike.relabel g _)

theorem view {e : Retag l k} (w : View e E D) (h : Aligned u B C) :
    Aligned (u.view w) (transport w B) (transport w C) := by
  have : (transport w C).reindex (u.view w).toSheetMap =
      transport w (C.reindex u.toSheetMap) :=
    bundle_ext (by simp [reindex])
  rw [Aligned,this]
  exact Alike.move w h

-- change along a vertical cell
end Aligned

namespace Cell

variable {e : Retag l k} {a b : View e E D}
variable (d : Cell a b)

open Opposite

@[simp] theorem local_app (X x) : locMap (d.app X) x = x := by
  unfold locMap
  rw [base]; rfl

abbrev knot (P : Sheet D S) : Knot (P.view b) (P.view a) where
  val X x := P.trans (d.app X) x
  locally X := (locallyDiscrete (P.trans (d.app X)).continuous).comp (fun p => ⇑p)
  bij _ _ := Equiv.bijective (Shuffle.toPerm _)
  natural f x s := by
    have h := congrArg (fun g => P.trans g x s) (d.natural f)
    dsimp only at h
    erw [P.trans_comp,P.trans_comp,local_app,a.locMap_map] at h
    exact h
theorem aligned (B : SheetBundle P ι) :
    Aligned (d.knot P) (transport b B) (transport a B) :=
  Alike.of_gauge {
    val X := B.mat (d.app X)
    natural f x s := by
      have h := congrArg (fun g => B.mat g x s) (d.natural f)
      dsimp only at h
      erw [B.mat_comp,B.mat_comp,local_app,a.locMap_map] at h
      exact h }

end Cell

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

namespace Knot

variable (u : Knot P Q) (C : SheetBundle Q ι)

/-- Invertibility of replication along a sheet iso. -/
theorem alike_flat :
    Alike C.flat.single (C.reindex u.toSheetMap).flat.single := by
  let B := C.reindex u.toSheetMap
  have e : B.reindex u.symm.toSheetMap = C :=
    bundle_ext (by simp [reindex,B])
  obtain ⟨g,hg⟩ : ∃ g : B.flat.single.Hom C.flat.single,
      ∀ X x s, g.val X x s = copies ι (u.symm.val X x) := by
    rw [← e]
    exact ⟨B.replicate _,fun _ _ _ => rfl⟩
  refine ⟨C.replicate _,g,?_,?_⟩
  all_goals
    apply Hom.ext
    funext X
    refine ContinuousMap.ext fun x => funext fun t => ?_
    rw [Hom.comp_val,Hom.id_val,hg]
    simp only [replicate,ContinuousMap.coe_mk,copies_mul,Function.comp_def,
      symm_val_val,val_symm_val]
    exact route_one

end Knot

theorem Aligned.flat {u : Knot P Q} {B : SheetBundle P ι} {C : SheetBundle Q j}
    (h : Aligned u B C) : Alike B.flat.single C.flat.single :=
  (Alike.flatten h).trans (u.alike_flat C).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
