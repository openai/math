module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Read

/-! Binary products. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

@[implicit_reducible]
def prod (T S : Tower M) : Tower M where
  α := T × S
  suf a := (T.suf a).prod (S.suf a)
  run s := (T.run s).prodMap (S.run s)
  anti _ _ h _ hx := ⟨T.anti h hx.1, S.anti h hx.2⟩
  cover x := by
    obtain ⟨a,ha⟩ := T.cover x.1
    obtain ⟨b,hb⟩ := S.cover x.2
    exact ⟨min a b, T.anti (min_le_left ..) ha, S.anti (min_le_right ..) hb⟩
  sep _ h := Prod.ext (T.sep _ fun a => (h a).1) (S.sep _ fun a => (h a).2)
  complete x h := by
    obtain ⟨y,hy⟩ := T.complete (fun n => (x n).1) fun n => (h n).1
    obtain ⟨z,hz⟩ := S.complete (fun n => (x n).2) fun n => (h n).2
    exact ⟨(y,z), fun n => ⟨hy n,hz n⟩⟩
  run_zero x := Prod.ext (T.run_zero x.1) (S.run_zero x.2)
  run_add s t x := Prod.ext (T.run_add s t x.1) (S.run_add s t x.2)
  run_mem s := fun h => ⟨T.run_mem s h.1, S.run_mem s h.2⟩
  bar a b := T.bar a b ×ₒ S.bar a b

  see a b :=
    let l : ((T.suf a).prod (S.suf a)) →+ T.suf a := ⟨⟨fun x => ⟨x.val.1,x.property.1⟩,rfl⟩, fun _ _ => rfl⟩
    let r : ((T.suf a).prod (S.suf a)) →+ S.suf a := ⟨⟨fun x => ⟨x.val.2,x.property.2⟩,rfl⟩, fun _ _ => rfl⟩
    ((T.see a b).comp l).prod ((S.see a b).comp r)
  surj a b := by
    rintro ⟨x,y⟩
    obtain ⟨x,rfl⟩ := T.surj a b x
    obtain ⟨y,rfl⟩ := S.surj a b y
    exact ⟨⟨(x,y),x.property,y.property⟩,rfl⟩
  see_eq_zero x :=
    Prod.ext_iff.trans (and_congr (T.see_eq_zero _) (S.see_eq_zero _))
  trim_ex ha hb :=
    ⟨(T.trim ha hb).prodMap (S.trim ha hb),
      fun _ => Prod.ext (T.trim_see ..) (S.trim_see ..)⟩
  slide_ex s a b :=
    ⟨_, ((T.semi_slide s a b).pre (IsHom.fst ..)).prod
        ((S.semi_slide s a b).pre (IsHom.snd ..)),
      fun _ => Prod.ext (T.slide_see ..) (S.slide_see ..)⟩

infixr:35 " ×ₜ " => OAI.NumberTheory.ShaFiniteness.Tower.prod


@[simp] theorem roll_prod (s) (x : T ×ₜ S) :
    (T ×ₜ S).roll s x = (T.roll s x.1, S.roll s x.2) := rfl

def fst (T S : Tower M) : T ×ₜ S ⟶ₜ T :=
  ⟨AddMonoidHom.fst T S, fun _ _ => rfl,
   Safe.aligned fun _ _ => ⟨Obj.fst .., fun x => ⟨x.property.1,rfl⟩⟩⟩

def snd (T S : Tower M) : T ×ₜ S ⟶ₜ S :=
  ⟨AddMonoidHom.snd T S, fun _ _ => rfl,
   Safe.aligned fun _ _ => ⟨Obj.snd .., fun x => ⟨x.property.2,rfl⟩⟩⟩

variable {R : Tower M}

def Hom.prod (f : T ⟶ₜ S) (g : T ⟶ₜ R) : T ⟶ₜ S ×ₜ R where
  toAdd := f.toAdd.prod g.toAdd
  rolls s x := Prod.ext (f.rolls s x) (g.rolls s x)
  safe := fun a => by
    filter_upwards [f.safe a, g.safe a] with c hf hg d
    filter_upwards [hf d,hg d]
    rintro b ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨F.prod G, fun x => ?_⟩
    obtain ⟨u,e⟩ := hF x
    obtain ⟨v,k⟩ := hG x
    exact ⟨⟨u,v⟩,Prod.ext e k⟩

def inl (T S : Tower M) : T ⟶ₜ T ×ₜ S := T.id.prod 0
def inr (T S : Tower M) : S ⟶ₜ T ×ₜ S := Hom.prod 0 S.id
@[simp] theorem fst_apply (p : T ×ₜ S) : fst T S p = p.1 := rfl
@[simp] theorem snd_apply (p : T ×ₜ S) : snd T S p = p.2 := rfl
@[simp] theorem Hom.prod_apply (f : T ⟶ₜ S) (g : T ⟶ₜ R) (x : T) :
    f.prod g x = (f x, g x) := rfl
@[simp] theorem inl_apply (x : T) : inl T S x = (x,0) := rfl
@[simp] theorem inr_apply (y : S) : inr T S y = (0,y) := rfl

def Hom.prodMap {R' : Tower M} (f : T ⟶ₜ S) (g : R ⟶ₜ R') :
    T ×ₜ R ⟶ₜ S ×ₜ R' :=
  (f.comp (fst ..)).prod (g.comp (snd ..))

@[simp] theorem Hom.prodMap_apply {R' : Tower M} (f : T ⟶ₜ S) (g : R ⟶ₜ R') (p : T ×ₜ R) :
    f.prodMap g p = (f p.1, g p.2) := rfl

theorem Adm.prod {P Q} (h : T.Adm P) (k : S.Adm Q) :
    (T ×ₜ S).Adm (fun x => P x.1 ∧ Q x.2) := by
  intro a b
  refine ⟨(h.trace a b).prod (k.trace a b), fun z => ?_⟩
  constructor
  · rintro ⟨⟨x,hx,e⟩,⟨y,hy,f⟩⟩
    exact ⟨⟨(x,y),x.property,y.property⟩,⟨hx,hy⟩,Prod.ext e f⟩
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨⟨_,x.property.1⟩,hx,rfl⟩,⟨⟨_,x.property.2⟩,hy,rfl⟩⟩

end OAI.NumberTheory.ShaFiniteness.Tower
