module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Heddle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frames

/-!
# Passing to simultaneous frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {ι j n : Type}

open scoped Matrix
open Pre

variable {S : Type} {P : Sheet D S}

variable {A B : (Slice P).Test} [Fintype ι] [DecidableEq ι]


variable (T : Torsor (Slice P) (FrameGL ι))

abbrev tp : Pre (Slice P) := ⟨T.obj,T.res,T.res_id,T.res_comp⟩

/-- All frames with an ordering. -/
@[ext] structure Beam (X : D.Test) where
  ord : C(X.base.space, Shuffle S)
  fam : (Fam (tp T)).obj X

def packets : Pre D where
  obj := Beam T
  res f p := ⟨P.twist (.left _) f p.ord, (Fam _).res f p.fam⟩
  res_id p := Beam.ext ((cloth P (.left _)).res_id p.ord) ((Fam _).res_id _)
  res_comp f g p :=
    Beam.ext ((cloth P (.left _)).res_comp f g p.ord) ((Fam _).res_comp ..)

theorem packets_sheafy [IsSite D] : (packets T).Sheafy := by
  refine inside (cloth_sheafy P (.left _))
    (fam_sheafy (F := tp T) T.isSheaf)
    (fun _ => Beam.ord) (fun _ => Beam.fam)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Beam.ext)
    (fun y z _ => ⟨⟨y,z⟩,rfl,rfl⟩)

namespace Beam

variable {T}

def run (p : Beam T X) (A : (Slice P).Test) (f : (base P).obj A ⟶ X) :
    T.obj A := Op.run p.fam f ()


theorem natural (p : Beam T X) (g : A ⟶ B) (f : (base P).obj B ⟶ X) :
    T.res g (p.run B f) = p.run A ((base P).map g ≫ f) :=
  Op.natural p.fam g f ()

theorem ext_run {p q : Beam T X} (ord : p.ord = q.ord)
    (run : ∀ A f, p.run A f = q.run A f) : p = q := by
  refine Beam.ext ord (Op.ext ?_)
  funext A f _
  exact run A f

variable (p : Beam T X) (a b : C(X.base.space, Cabin S ι))

def order : C(X.base.space, Shuffle S) :=
  ⟨fun x => p.ord x * (a x).perm,
    p.ord.continuous.mul (Cabin.continuous_perm.comp a.continuous)⟩

def factor (A : (Slice P).Test) (f : (base P).obj A ⟶ X) :
    C(A.base.space, FrameGL ι) :=
  ⟨fun x => (a (locMap f x)).mat ((order p a (locMap f x))⁻¹ (dye A f x)),
    continuous_read (Cabin.continuous_mat.comp (a.comp (locMap f)).continuous)
      (((locallyDiscrete (((order p a).comp (locMap f)).continuous)).prodMk (lc_dye A f)).comp
        (fun z => z.1⁻¹ z.2))⟩

theorem factor_eq (A) (f : (base P).obj A ⟶ X) (x) :
    factor p a A f x = (a (locMap f x)).mat
      ((p.ord (locMap f x) * (a (locMap f x)).perm)⁻¹ (dye A f x)) := rfl


def act : Beam T X := by
  refine ⟨order p a, ⟨fun {A} f _ => T.act (p.run A f) (factor p a A f), ?_⟩⟩
  intro A B g f _
  change T.res g (T.act _ _) = _
  rw [T.res_act,natural]
  refine congrArg _ (ContinuousMap.ext fun x => ?_)
  rw [ContinuousMap.comp_apply, factor_eq, factor_eq, dye_map, locMap_comp]
  rfl

theorem act_ord (x) : (act p a).ord x = p.ord x * (a x).perm := rfl

theorem act_run (A) (f : (base P).obj A ⟶ X) :
    (act p a).run A f = T.act (p.run A f) (factor p a A f) := rfl

theorem actOne : act p 1 = p := by
  refine ext_run (ContinuousMap.ext fun x => mul_one _) fun A f => ?_
  exact T.act_one _

theorem actMul : act p (a*b) = act (act p a) b := by
  refine ext_run (ContinuousMap.ext fun x => (mul_assoc ..).symm) fun A f => ?_
  rw [act_run,act_run,act_run, ← T.act_mul]
  refine congrArg _ (ContinuousMap.ext fun x => ?_)
  simp [factor_eq,act_ord]


abbrev pull (h : Y ⟶ X) (p : Beam T X) : Beam T Y :=
  (packets T).res h p

theorem pull_ord (h : Y ⟶ X) x :
    (pull h p).ord x = P.trans h x * p.ord (locMap h x) := rfl

theorem pull_run (h : Y ⟶ X) (A) (f : (base P).obj A ⟶ Y) :
    (pull h p).run A f = p.run A (f ≫ h) := rfl

theorem act_nat (h : Y ⟶ X) : pull h (act p a) = act (pull h p) (a.comp (locMap h)) := by
  refine ext_run (ContinuousMap.ext fun x => (mul_assoc ..).symm) fun A f => ?_
  rw [pull_run,act_run,act_run,pull_run]
  refine congrArg _ (ContinuousMap.ext fun x => ?_)
  simp [factor_eq,pull_ord,dye_comp]

variable (q : Beam T X)

def diff (s : S) : C(X.base.space, FrameGL ι) :=
  T.coord (p.run (plain P X s) (𝟙 X)) (q.run (plain P X s) (𝟙 X))

def change : C(X.base.space, Cabin S ι) :=
  ⟨fun x => .mk ((p.ord x)⁻¹ * q.ord x) (fun t => diff p q (q.ord x t) x),
   Cabin.continuous_mk (p.ord.continuous.inv.mul q.ord.continuous)
     (continuous_pi fun t => continuous_read (continuous_pi fun s => (diff p q s).continuous)
       ((locallyDiscrete q.ord.continuous).comp (fun r => r t)))⟩


theorem change_act : change p (act p a) = a := by
  refine ContinuousMap.ext fun x => Cabin.ext (inv_mul_cancel_left ..) (funext fun t => ?_)
  let s := (act p a).ord x t
  change diff p (act p a) s x = (a x).mat t
  rw [diff, act_run,T.coord_act, factor_eq,dye_id,locMap_id]
  change (a x).mat (((act p a).ord x)⁻¹ s) = _
  rw [show s = (act p a).ord x t from rfl,Shuffle.inv_apply_apply]

variable [IsSite D]

theorem act_change : act p (change p q) = q := by
  refine ext_run (ContinuousMap.ext fun x => mul_inv_cancel_left ..) fun A f => ?_
  rw [act_run,T.act_eq_iff]
  apply ContinuousMap.ext
  intro x
  have e := one_dye (fun B g y => T.coord (p.run B g) (q.run B g) y)
    (by intro B C i g y; rw [← natural, ← natural,T.coord_res]; rfl) A f x
  rw [e,factor_eq]
  let y := locMap f x
  change diff p q (q.ord y ((p.ord y * ((p.ord y)⁻¹ * q.ord y))⁻¹ (dye A f x))) y = _
  rw [mul_inv_cancel_left,Shuffle.apply_inv_apply]
  rfl

theorem regular : Function.Bijective (act p) :=
  ⟨Function.LeftInverse.injective (change_act p), fun q => ⟨_,act_change p q⟩⟩


end Beam

def wreath [IsSite D] [Finite S] : SheetFrames P ι where
  torsor := {
    presheaf := (packets T).psh
    isSheaf := packets_sheafy T
    act := Beam.act
    act_one := Beam.actOne
    act_mul := Beam.actMul
    natural f p a := Beam.act_nat p a f
    regular p := Beam.regular p
    inhabit X := (fam_locally (F := tp T) T.isSheaf T.inhabit X).mono
      (fun _ _ ⟨w⟩ => ⟨⟨1,w⟩⟩)
  }
  order := Beam.ord
  order_act _ _ _ := rfl
  order_res _ _ _ := rfl


variable (V : SheetBundle P ι)

/-- The transition, reading sheet in the target. -/
def seam : TransLaw (Slice P) (FrameGL ι) where
  trans {A B} g :=
    ⟨fun x => V.mat ((base P).map g) x (color B (locMap g x)),
      continuous_read (V.mat ((base P).map g)).continuous
        ((lc_color B).comp_continuous (locMap g).continuous)⟩
  trans_id A x := V.mat_id ((base P).obj A) x _
  trans_comp := by
    intro A B C g h x
    simp only [DisplayMap.map_comp, locMap_comp, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk,V.mat_comp,locMap_map]
    rw [color_map h]

theorem dye_arr (g : A ⟶ B) (x) : dye A ((base P).map g) x = color B (locMap g x) := by
  rw [dye,color_map g,Shuffle.inv_apply_apply]

/-- Splitting back out a frame on slice tests. -/
def unwind [IsSite D] [Finite S] (w : (wreath T).Frame V) :
    T.Frame (seam V) where
  val A := Beam.run (w.frame.val _) A (𝟙 _)
  natural := by
    intro A B g
    let f := (base P).map g
    let p (X) : Beam T X := w.frame.val X
    have h : Beam.pull f (p _) = (p _).act (V.cabin.trans f) := w.frame.natural f
    have i := congrArg (fun q => Beam.run q A (𝟙 _)) h
    rw [Beam.pull_run,Category.id_comp,Beam.act_run] at i
    erw [Beam.natural,Category.comp_id,i]
    refine congrArg (T.act _) (ContinuousMap.ext fun x => ?_)
    rw [Beam.factor_eq,dye_id,locMap_id]
    change V.mat f x (((p ((base P).obj A)).ord x * P.trans f x)⁻¹ (color A x)) = _
    have one : (p ((base P).obj A)).ord x = 1 := w.aligned ((base P).obj A) x
    rw [one,one_mul,color_map g,Shuffle.inv_apply_apply]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
