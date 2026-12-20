/- Changed for OAI.NumberTheory.EllipticRank: rich plots. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Arena
public import OAI.NumberTheory.RankCircuits.Rich.Tuple
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

/-!
Batch product of an Arena for Activation:
for `V : A.Obj`, `V.batch I` has points legal families of points,
with pairings averaged over indices.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA

set_option synthInstance.maxSize 2048

variable {g : Scale} {A : Arena g} {V : A.Obj} {I : NSA.Obj.{0}}

namespace Batch

structure Arr (V : A.Obj) (I : NSA.Obj.{0}) where
  val : I → V.Pt
  legal : Legal val

instance : Law (Arr V I) ((internalSpace Dyn.{0}).hom A.ptSpace) := Law.pull Arr.val
instance : AllLegal (Arr V I) := ⟨fun x => x.legal⟩

@[legal] theorem legal_mk : Legal (fun (V : A.Obj) f h => (⟨f,h⟩ : Arr V I)) := by
  legal_intro α v _hv x hx h _hh
  exact hx

@[legal] theorem legal_val : Legal (fun (V : A.Obj) (x : Arr V I) => x.val) := by
  legal_intro α v _hv x hx
  exact hx

instance : Add (Arr V I) := ⟨fun x y => ⟨fun i => x.val i + y.val i, by legal⟩⟩
instance : SMul g.R (Arr V I) := ⟨fun a x => ⟨fun i => a • x.val i, by legal⟩⟩


instance : Max (Arr V I) := ⟨fun x y => ⟨fun i => x.val i ⊔ y.val i, by legal⟩⟩
instance : Min (Arr V I) := ⟨fun x y => ⟨fun i => x.val i ⊓ y.val i, by legal⟩⟩
instance : LE (Arr V I) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (Arr V I) := ⟨fun x y => x.val < y.val⟩

theorem val_inj : Function.Injective (fun x : Arr V I => x.val) := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

instance : Lattice (Arr V I) :=
  val_inj.lattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

def const (V : A.Obj) (a : g.R) : Arr V I := ⟨fun _ => V.const a, by legal⟩

variable [HFinite I] [Nonempty I] [g.Small I]

def pair (X Y : Arr V I) : g.R := ravg (fun i => (X.val i).pair (Y.val i))

def joint (X Y : Arr V I) : Joint V.mass (const V) pair X Y where
  Rep Z f := ∀ i, ((X.val i).joint (Y.val i)).Rep (Z.val i) f
  AE p := ∀ i, ((X.val i).joint (Y.val i)).AE p
  Stat a f := ∃ z : I → g.R, Legal z ∧ a = ravg z ∧
    ∀ i, ((X.val i).joint (Y.val i)).Stat (z i) f

  of_all h _ := Joint.of_all _ h
  mp hp hq i := Joint.mp _ (hp i) (hq i)
  rep_X _ := Joint.rep_X _
  rep_Y _ := Joint.rep_Y _
  rep_const t i := ((X.val i).joint (Y.val i)).rep_const t
  rep_inf hz hu i := Joint.rep_inf _ (hz i) (hu i)
  rep_sup hz hu i := Joint.rep_sup _ (hz i) (hu i)
  rep_add hz hu i := Joint.rep_add _ (hz i) (hu i)
  rep_smul t _ _ hz i := Joint.rep_smul _ t (hz i)
  rep_le hz hu := forall_congr' fun i => Joint.rep_le _ (hz i) (hu i)
  stat_pair hz hu := ⟨_,by legal,rfl,fun i => Joint.stat_pair _ (hz i) (hu i)⟩
  stat_mass := ⟨fun _ => V.mass,by legal,(ravg_const (I:=I) V.mass).symm,fun _ => Joint.stat_mass _⟩
  stat_add := by
    rintro _ _ _ _ ⟨x,lx,rfl,hx⟩ ⟨y,ly,rfl,hy⟩
    exact ⟨_,by legal,(ravg_add (I:=I) lx ly).symm,fun i => Joint.stat_add _ (hx i) (hy i)⟩
  stat_mul := by
    rintro a _ _ ⟨x,lx,rfl,hx⟩
    exact ⟨_,by legal,(ravg_mul (I:=I) _ lx).symm,fun i => Joint.stat_mul _ a (hx i)⟩
  stat_le := by
    rintro _ _ _ _ ⟨x,lx,rfl,hx⟩ ⟨y,ly,rfl,hy⟩ h
    apply ravg_mono lx ly
    intro i
    exact Joint.stat_le _ (hx i) (hy i) (h i)

  strict := by
    rintro _ _ _ _ ⟨x,lx,rfl,hx⟩ ⟨y,ly,rfl,hy⟩ h b i
    have q (j : I) : x j ≤ y j := Joint.stat_le _ (hx j) (hy j) (h j)
    exact Joint.strict _ (hx i) (hy i) (h i)
      (le_of_not_gt (fun f => b.not_gt (ravg_lt (I:=I) lx ly q ⟨i,f⟩)))

end Batch

instance : RLaw (Batch.Arr V I) A.rSpace.tuple := RLaw.pull Batch.Arr.val

section
variable {J : NSA.Obj.{3}} {v : J → A.Obj} {x : ∀ j, Batch.Arr (v j) I}

@[rich] theorem Batch.rich_val (hx : Richly x) : Richly (fun j => (x j).val) :=
  ⟨hx.legal,hx.live⟩

theorem Batch.rich_arr (hx : Richly (fun j => (x j).val)) : Richly x :=
  ⟨hx.legal,hx.live⟩
end

def batch (A : Arena g) (I : NSA.Obj.{0}) [HFinite I] [Nonempty I] [g.Small I] :
    Arena g where
  Obj := A.Obj
  Pt V := Batch.Arr V I
  objSpace := A.objSpace
  ptSpace := (internalSpace Dyn.{0}).hom A.ptSpace
  weight := A.weight
  constant := Batch.const
  pairing := Batch.pair
  legal_weight := A.legal_weight
  legal_constant := by unfold Batch.const; legal
  legal_pairing := by unfold Batch.pair; legal
  legal_sup := by
    change Legal (fun (V : A.Obj) (x y : Batch.Arr V I) i => x.val i ⊔ y.val i)
    legal
  legal_inf := by
    change Legal (fun (V : A.Obj) (x y : Batch.Arr V I) i => x.val i ⊓ y.val i)
    legal
  legal_add := by
    change Legal (fun (V : A.Obj) (x y : Batch.Arr V I) i => x.val i + y.val i)
    legal
  legal_smul := by
    change Legal (fun (V : A.Obj) (a : g.R) (x : Batch.Arr V I) i => a • x.val i)
    legal
  joint_nonempty x y := ⟨Batch.joint x y⟩
  add_mono h k i := A.add_mono (h i) (k i)
  superadd X Y Z := by
    unfold Batch.pair
    rw [← ravg_add (I:=I)]
    · refine ravg_mono (I:=I) (by legal) (by legal) (fun i => ?_)
      exact A.superadd ..
    all_goals legal


  sort_mono X Y Z U := by
    unfold Batch.pair
    rw [← ravg_add (I:=I), ← ravg_add (I:=I)]
    · refine ravg_mono (I:=I) (by legal) (by legal) (fun i => ?_)
      exact A.sort_mono ..
    all_goals legal
  rSpace := A.rSpace.tuple
  petit_ambient hx :=
    A.petit_ambient ((Batch.rich_val hx).eval (k := fun _ => (inferInstance : Nonempty I).some) (by rich))
  rich_petit {_ _ x} hv hx := by
    apply Batch.rich_arr
    change Richly (fun j k => (x j).val k); rich
  rich_add {_ _ x y} hx hy := by
    apply Batch.rich_arr
    change Richly (fun j k => (x j).val k + (y j).val k); rich
  rich_sup {_ _ x y} hx hy := by
    apply Batch.rich_arr
    change Richly (fun j k => (x j).val k ⊔ (y j).val k); rich
  rich_inf {_ _ x y} hx hy := by
    apply Batch.rich_arr
    change Richly (fun j k => (x j).val k ⊓ (y j).val k); rich
  rich_smul {_ _ x a} ha hx := by
    apply Batch.rich_arr
    change Richly (fun j k => a j • (x j).val k); rich
  twoway_pairing hx hy := by
    unfold Batch.pair ravg Pt.pair
    rich
  bounded := by
    intro P v X lv lx
    obtain ⟨b,p,h⟩ := Pt.bounded (v := fun k : (P ×ᵢ I) => v (ifst k))
      (x := fun k => (X (ifst k)).val (isnd k)) (by legal) (by legal)
    have t (j : P) (i : I) : ((X j).val i).box b := by
      specialize h (ipair j i)
      rwa [ifst_ipair,isnd_ipair] at h
    exact ⟨b,p,fun j => ⟨fun i => (t j i).1,fun i => (t j i).2⟩⟩


def Obj.batch (V : A.Obj) (I : NSA.Obj.{0}) [HFinite I] [Nonempty I] [g.Small I] :
    (A.batch I).Obj := V

variable [HFinite I] [Nonempty I] [g.Small I]

@[simp] theorem Obj.mass_batch : (V.batch I).mass = V.mass := rfl

def Pt.atIdx (X : (V.batch I).Pt) : I → V.Pt := Batch.Arr.val X

def Obj.pack (V : A.Obj) (Y : I → V.Pt) (h : Legal Y) : (V.batch I).Pt := ⟨Y,h⟩

@[legal] theorem Obj.legal_pack :
    Legal (fun (V : A.Obj) (Y : I → V.Pt) h => V.pack Y h) :=
  Batch.legal_mk

@[legal] theorem Obj.legal_batch : Legal (fun (V : A.Obj) => V.batch I) := by
  legal_intro p v hv
  exact hv

namespace Pt

@[legal] theorem legal_atIdx :
    Legal (fun (V : A.Obj) (X : (V.batch I).Pt) => X.atIdx) :=
  Batch.legal_val

section
variable {J : NSA.Obj.{3}} {v : J → A.Obj}

@[rich] theorem rich_atIdx {x : ∀ j, ((v j).batch I).Pt} (hx : Richly x) :
    Richly (fun j => (x j).atIdx) :=
  Batch.rich_val (x := x) hx

@[rich] theorem rich_pack {y : ∀ j, I → (v j).Pt}
    (hy : Richly (fun j k => y j k)) (h : ∀ j, Legal (y j)) :
    Richly (fun j => (v j).pack (y j) (h j)) :=
  ⟨hy.legal,hy.live⟩
end

@[simp] theorem atIdx_pack (Y : I → V.Pt) (h : Legal Y) :
    (V.pack Y h).atIdx = Y := rfl

variable (X Y : (V.batch I).Pt) (a : g.R) (i : I)

theorem batch_ext (h : ∀ i, X.atIdx i = Y.atIdx i) : X = Y :=
  Batch.val_inj (funext h)


@[simp] theorem atIdx_const : ((V.batch I).const a).atIdx i = V.const a := rfl
@[simp] theorem atIdx_zero : (0 : (V.batch I).Pt).atIdx i = 0 := rfl
@[simp] theorem atIdx_add : (X+Y).atIdx i = X.atIdx i + Y.atIdx i := rfl
@[simp] theorem atIdx_sup : (X ⊔ Y).atIdx i = X.atIdx i ⊔ Y.atIdx i := rfl
@[simp] theorem atIdx_inf : (X ⊓ Y).atIdx i = X.atIdx i ⊓ Y.atIdx i := rfl
@[simp] theorem atIdx_smul : (a • X).atIdx i = a • X.atIdx i := rfl
@[simp] theorem atIdx_shift : (X.shift a).atIdx i = (X.atIdx i).shift a := rfl
@[simp] theorem atIdx_clip : (X.clip a).atIdx i = (X.atIdx i).clip a := rfl
@[simp] theorem atIdx_seg : (X.seg Y a).atIdx i = (X.atIdx i).seg (Y.atIdx i) a := rfl

theorem batch_le_iff : X ≤ Y ↔ ∀ i, X.atIdx i ≤ Y.atIdx i := Iff.rfl

theorem batch_box_iff : X.box a ↔ ∀ i, (X.atIdx i).box a :=
  forall_and.symm

theorem batch_pair : X.pair Y = ravg fun i => (X.atIdx i).pair (Y.atIdx i) := rfl

end Pt

end OAI.NumberTheory.RankCircuits.Arena
