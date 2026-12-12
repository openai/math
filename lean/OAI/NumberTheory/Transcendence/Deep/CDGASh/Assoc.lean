module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Defs
import OAI.NumberTheory.Transcendence.Geo.Topos.Assoc

/-!
# Sheafification of a CDGA-valued presheaf

Uses the underlying additive sheafification; ring operations and
differential pass to stalks. The homogeneous parts on stalks are
exactly the germs of homogeneous elements.

* `P.assoc`: associated sheaf, with API via the germ maps `P.germ`.
* Lifting out of a stalk: `germLift`, `germLiftHom`.
* A map on stalks (even after pullback) gives a sheaf map if it
  respects the sheaf structure on the generating sections.

Conventions: `res` contravariant on site arrows, no explicit opposites.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v

public structure CDGAPresheaf (S : Site.{u}) where
  obj (U : S.Obj) : CDGA.{v}
  res {U V : S.Obj} (f : V ⟶ U) : (obj U).Hom (obj V)
  res_id (U : S.Obj) : res (𝟙 U) = .id _
  res_comp {U V W : S.Obj} (f : W ⟶ V) (g : V ⟶ U) :
    res (f ≫ g) = (res f).comp (res g)

namespace CDGAPresheaf

variable {S : Site} (P : CDGAPresheaf S)
variable {U V : S.Obj} {p : S.pt}

/-! ## Additive stalk -/

abbrev ab : S.Objᵒᵖ ⥤ AddCommGrpCat where
  obj U := .of (P.obj U.unop)
  map f := AddCommGrpCat.ofHom (P.res f.unop).f.toAddMonoidHom
  map_id U := by
    change AddCommGrpCat.ofHom (P.res (𝟙 U.unop)).f.toAddMonoidHom = _
    rw [P.res_id]
    rfl
  map_comp f g := by
    change AddCommGrpCat.ofHom (P.res (g.unop ≫ f.unop)).f.toAddMonoidHom = _
    rw [P.res_comp]
    rfl

abbrev sets := P.ab ⋙ forget _

@[implicit_reducible] def Germ (p : S.pt) := S.AbStalk P.ab p
local instance : AddCommGroup (P.Germ p) := inferInstanceAs (AddCommGroup (S.AbStalk P.ab p))

def g (x : S.ptOver U p) : P.obj U →+ P.Germ p := S.abGerm P.ab x

lemma g_res (i : V ⟶ U) (y : S.ptOver V p) (s : P.obj U) :
    P.g y ((P.res i).f s) = P.g (S.map i p y) s :=
  S.abGerm_map P.ab i y s

lemma repr (a : P.Germ p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj U), P.g x s = a :=
  S.abGerm_surj P.ab a

lemma repr₂ (a b : P.Germ p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t : P.obj U),
      P.g x s = a ∧ P.g x t = b :=
  S.germ_surj₂ P.sets P.sets a b

lemma repr₃ (a b c : P.Germ p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t v : P.obj U),
      P.g x s = a ∧ P.g x t = b ∧ P.g x v = c :=
  S.germ_surj₃ P.sets P.sets P.sets a b c

/-! ## Ring -/

local instance : One (P.Germ p) := ⟨P.g (S.inhabited p).choose_spec.some 1⟩

lemma g_one (x : S.ptOver U p) : P.g x 1 = 1 := by
  suffices ∀ V (y : S.ptOver V p), P.g x 1 = P.g y 1 from this _ _
  intro V y
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← g_res, ← g_res, map_one (P.res i).f, map_one (P.res j).f]

local instance : Mul (P.Germ p) :=
  ⟨S.germLift₂ P.sets P.sets
    (fun U x (s t : P.obj U) => P.g x (s * t))
    (by
      intro U V i y s t
      rw [← g_res, map_mul (P.res i).f]
      rfl)⟩

lemma g_mul (x : S.ptOver U p) (s t : P.obj U) :
    P.g x (s * t) = P.g x s * P.g x t := by
  symm
  exact S.germLift₂_germ P.sets P.sets _ _ x s t

local instance : Ring (P.Germ p) where
  mul_assoc a b c := by
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := P.repr₃ a b c
    simp only [← g_mul, mul_assoc]
  one_mul a := by
    obtain ⟨_,x,_,rfl⟩ := P.repr a
    rw [← P.g_one x, ← g_mul, one_mul]
  mul_one a := by
    obtain ⟨_,x,_,rfl⟩ := P.repr a
    rw [← P.g_one x, ← g_mul, mul_one]
  zero_mul a := by
    obtain ⟨_,x,_,rfl⟩ := P.repr a
    rw [← map_zero (P.g x), ← g_mul, zero_mul]
  mul_zero a := by
    obtain ⟨_,x,_,rfl⟩ := P.repr a
    rw [← map_zero (P.g x), ← g_mul, mul_zero]
  left_distrib a b c := by
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := P.repr₃ a b c
    simp only [← map_add, ← g_mul, mul_add]
  right_distrib a b c := by
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := P.repr₃ a b c
    simp only [← map_add, ← g_mul, add_mul]

/-! ## Grading -/

def Homogeneous (a : P.Germ p) (n : ℤ) : Prop :=
  ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj U),
    s ∈ (P.obj U).deg n ∧ P.g x s = a

lemma both_homogeneous {a b : P.Germ p} {m n : ℤ}
    (ha : P.Homogeneous a m) (hb : P.Homogeneous b n) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t : P.obj U),
      s ∈ (P.obj U).deg m ∧ t ∈ (P.obj U).deg n ∧
      P.g x s = a ∧ P.g x t = b := by
  obtain ⟨U,x,s,hs,rfl⟩ := ha
  obtain ⟨V,y,t,ht,rfl⟩ := hb
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  exact ⟨W,z,_,_, (P.res i).map_mem hs, (P.res j).map_mem ht,
    P.g_res i z s, P.g_res j z t⟩

lemma homogeneous_left {a : P.Germ p} {m : ℤ}
    (ha : P.Homogeneous a m) (b : P.Germ p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t : P.obj U),
      s ∈ (P.obj U).deg m ∧ P.g x s = a ∧ P.g x t = b := by
  obtain ⟨U,x,s,hs,rfl⟩ := ha
  obtain ⟨V,y,t,rfl⟩ := P.repr b
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  exact ⟨W,z,_,_, (P.res i).map_mem hs,P.g_res i z s,P.g_res j z t⟩

def deg (n : ℤ) : AddSubgroup (P.Germ p) where
  carrier := {a | P.Homogeneous a n}
  zero_mem' := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    exact ⟨U,x,0,zero_mem _,map_zero _⟩
  add_mem' ha hb := by
    obtain ⟨U,x,s,t,hs,ht,rfl,rfl⟩ := P.both_homogeneous ha hb
    exact ⟨U,x,s+t,add_mem hs ht,map_add ..⟩
  neg_mem' ha := by
    obtain ⟨U,x,s,hs,rfl⟩ := ha
    exact ⟨U,x,-s,neg_mem hs,map_neg ..⟩

def sign' : P.Germ p →+ P.Germ p :=
  S.abGermLift P.ab
    (fun U x => (P.g x).comp (P.obj U).sign.toAddMonoidHom)
    (by
      intro U V i y s
      change P.g y ((P.obj V).sign ((P.res i).f s)) = P.g _ ((P.obj U).sign s)
      rw [← (P.res i).map_sign, g_res])

def d : P.Germ p →+ P.Germ p :=
  S.abGermLift P.ab
    (fun U x => (P.g x).comp (P.obj U).d)
    (by
      intro U V i y s
      change P.g y ((P.obj V).d ((P.res i).f s)) = P.g _ ((P.obj U).d s)
      rw [← (P.res i).map_d, g_res])

lemma g_sign' (x : S.ptOver U p) (s : P.obj U) :
    P.g x ((P.obj U).sign s) = P.sign' (P.g x s) := by rfl

lemma g_d (x : S.ptOver U p) (s : P.obj U) :
    P.g x ((P.obj U).d s) = P.d (P.g x s) := by rfl

def sign : P.Germ p →+* P.Germ p where
  __ := P.sign'
  map_one' := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    change P.sign' 1 = (1 : P.Germ p)
    rw [← P.g_one x, ← g_sign', map_one (P.obj U).sign]
  map_mul' a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ := P.repr₂ a b
    change P.sign' _ = P.sign' _ * P.sign' _
    rw [← g_mul, ← g_sign', ← g_sign', ← g_sign', map_mul (P.obj U).sign, g_mul]

lemma g_sign (x : S.ptOver U p) (s : P.obj U) :
    P.g x ((P.obj U).sign s) = P.sign (P.g x s) := by rfl

@[implicit_reducible] def stalk (p : S.pt) : CDGA where
  carrier := P.Germ p
  deg := P.deg
  sign := P.sign
  d := P.d
  sign_sign a := by
    obtain ⟨U,x,s,rfl⟩ := P.repr a
    rw [← g_sign, ← g_sign, GA.sign_sign]
  one_mem := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    exact ⟨U,x,1,(P.obj U).one_mem,P.g_one x⟩
  mul_mem ha hb := by
    obtain ⟨U,x,s,t,hs,ht,rfl,rfl⟩ := P.both_homogeneous ha hb
    exact ⟨U,x,s*t,(P.obj U).mul_mem hs ht,P.g_mul ..⟩
  sign_even hi ha := by
    obtain ⟨U,x,s,hs,rfl⟩ := ha
    rw [← g_sign, (P.obj U).sign_even hi hs]
  sign_odd hi ha := by
    obtain ⟨U,x,s,hs,rfl⟩ := ha
    rw [← g_sign, (P.obj U).sign_odd hi hs, map_neg]
  comm_even hi ha b := by
    obtain ⟨U,x,s,t,hs,rfl,rfl⟩ := P.homogeneous_left ha b
    rw [← g_mul, ← g_mul, (P.obj U).comm_even hi hs]
  comm_odd hi ha b := by
    obtain ⟨U,x,s,t,hs,rfl,rfl⟩ := P.homogeneous_left ha b
    rw [← g_sign, ← g_mul, ← g_mul, (P.obj U).comm_odd hi hs]
  mul_self_odd hi ha := by
    obtain ⟨U,x,s,hs,rfl⟩ := ha
    rw [← g_mul, (P.obj U).mul_self_odd hi hs, map_zero]
  d_mem ha := by
    obtain ⟨U,x,s,hs,rfl⟩ := ha
    exact ⟨U,x,_, (P.obj U).d_mem hs, P.g_d ..⟩
  d_mul a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ := P.repr₂ a b
    simp only [← g_sign, ← g_d, ← g_mul, ← map_add, CDGA.d_mul]
  d_sign a := by
    obtain ⟨U,x,s,rfl⟩ := P.repr a
    simp only [← g_sign, ← g_d, ← map_neg, CDGA.d_sign]
  d_d a := by
    obtain ⟨U,x,s,rfl⟩ := P.repr a
    rw [← g_d, ← g_d, CDGA.d_d, map_zero]

/-! ## Sheaf structure -/

def sheets : Sheets (fun p => P.Germ p) := S.assocSheets P.sets

lemma sheets_good (s : P.obj U) :
    P.sheets.Good (fun _ x => P.g x s) :=
  S.germ_good P.sets s

/-- The associated CDGA sheaf. -/
public def assoc : CDGASh S where
  stalk := P.stalk
  sheets := P.sheets
  additive := (S.assocAb P.ab).additive
  hasMul := {
    one := fun U => (P.sheets_good (1 : P.obj U)).congr (fun _ x => P.g_one x)
    mul := by
      refine S.assoc_map₂ P.sets P.sets (a := P.sheets)
        (m := fun p (a b : P.Germ p) => a*b) ?_
      intro U s t
      change P.obj U at s t
      exact (P.sheets_good (s*t)).congr (fun _ x => P.g_mul x s t)
  }
  open_deg n := by
    intro U s hs p x h
    obtain ⟨V,y,t,ht,e⟩ := h
    obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
    obtain ⟨T,w,k,rfl,he⟩ :=
      P.sheets.local_eq ((P.sheets_good t).res j) (hs.res i) z e
    exact ⟨T,w,k ≫ i, S.map_comp .., fun q v =>
      ⟨V,S.map j q (S.map k q v),t,ht, by rw [S.map_comp]; exact he q v⟩⟩
  map_sign :=
    S.assoc_map P.sets (a := P.sheets) (m := fun _ => P.sign)
      (fun U s => P.sheets_good ((P.obj U).sign s))
  map_d :=
    S.assoc_map P.sets (a := P.sheets) (m := fun _ => P.d)
      (fun U s => P.sheets_good ((P.obj U).d s))

public section

def germ (x : S.ptOver U p) :
    (P.obj U).Hom (P.assoc.stalk p) where
  f := {
    __ := P.g x
    map_one' := P.g_one x
    map_mul' := P.g_mul x
  }
  map_mem h := ⟨U,x,_,h,rfl⟩
  map_sign := P.g_sign x
  map_d := P.g_d x

lemma germ_res (i : V ⟶ U) (y : S.ptOver V p) (s : P.obj U) :
    (P.germ y).f ((P.res i).f s) = (P.germ (S.map i p y)).f s :=
  P.g_res i y s

lemma germ_surj (a : P.assoc.stalk p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj U), (P.germ x).f s = a :=
  P.repr a

lemma germ_surj₂ (a b : P.assoc.stalk p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t : P.obj U),
      (P.germ x).f s = a ∧ (P.germ x).f t = b :=
  P.repr₂ a b

lemma germ_surj_deg {a : P.assoc.stalk p} {n : ℤ}
    (h : a ∈ (P.assoc.stalk p).deg n) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj U),
      s ∈ (P.obj U).deg n ∧ (P.germ x).f s = a :=
  h

lemma germ_eq (x : S.ptOver U p) (s t : P.obj U) :
    (P.germ x).f s = (P.germ x).f t ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        (P.res i).f s = (P.res i).f t :=
  S.germ_eq P.sets x s t

lemma germ_eq_zero (x : S.ptOver U p) (s : P.obj U) :
    (P.germ x).f s = 0 ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        (P.res i).f s = 0 := by
  simpa using P.germ_eq x s 0

lemma germ_mem_deg (x : S.ptOver U p) (s : P.obj U) (n : ℤ) :
    (P.germ x).f s ∈ (P.assoc.stalk p).deg n ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        (P.res i).f s ∈ (P.obj V).deg n := by
  constructor
  · intro h
    obtain ⟨V,y,t,ht,e⟩ := P.germ_surj_deg h
    obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
    rw [← germ_res, ← germ_res, germ_eq] at e
    obtain ⟨T,w,k,rfl,he⟩ := e
    refine ⟨T,w,k ≫ i,S.map_comp ..,?_⟩
    rw [res_comp]
    change (P.res k).f ((P.res i).f s) ∈ _
    rw [← he]
    exact (P.res k).map_mem ((P.res j).map_mem ht)
  · rintro ⟨V,y,i,rfl,h⟩
    rw [← germ_res]
    exact (P.germ y).map_mem h

lemma germ_good (s : P.obj U) :
    P.assoc.sheets.Good (fun _ x => (P.germ x).f s) :=
  P.sheets_good s

lemma assoc_map {A : S.pt → Type*} {a : Sheets A}
    {m : ∀ p, P.assoc.stalk p → A p}
    (h : ∀ U (s : P.obj U), a.Good (fun p x => m p ((P.germ x).f s))) :
    P.assoc.sheets.Map a m :=
  S.assoc_map P.sets h

lemma pull_assoc_map {T : Site} (f : Geom T S)
    {A : T.pt → Type*} {a : Sheets A}
    {m : ∀ p, P.assoc.stalk (f p) → A p}
    (h : ∀ U (s : P.obj U), (f.over U).Map a (fun p x => m p ((P.germ x).f s))) :
    (f.pullSheets P.assoc.sheets).Map a m :=
  S.pull_assoc_map P.sets f h

/-! ## Lifting -/

def germLift {B : Type*} (m : ∀ U, S.ptOver U p → P.obj U → B)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s, m V y ((P.res i).f s) = m U (S.map i p y) s) :
    P.assoc.stalk p → B :=
  S.germLift P.sets m h

lemma germLift_germ {B : Type*} (m : ∀ U, S.ptOver U p → P.obj U → B)
    (h) (x : S.ptOver U p) (s : P.obj U) :
    P.germLift m h ((P.germ x).f s) = m U x s := by rfl

section

variable {B : CDGA} (m : ∀ U, S.ptOver U p → (P.obj U).Hom B)
  (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
    (m V y).f ((P.res i).f s) = (m U (S.map i p y)).f s)

private def liftRing : P.assoc.stalk p →+* B where
  toFun := P.germLift (fun U x => (m U x).f) h
  map_one' := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    rw [← map_one (P.germ x).f]
    exact map_one (m U x).f
  map_zero' := by
    obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    rw [← map_zero (P.germ x).f]
    exact map_zero (m U x).f
  map_mul' a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ := P.germ_surj₂ a b
    rw [← map_mul]
    exact map_mul (m U x).f s t
  map_add' a b := by
    obtain ⟨U,x,s,t,rfl,rfl⟩ := P.germ_surj₂ a b
    rw [← map_add]
    exact map_add (m U x).f s t

def germLiftHom : (P.assoc.stalk p).Hom B where
  f := P.liftRing m h
  map_mem ha := by
    obtain ⟨U,x,s,hs,rfl⟩ := P.germ_surj_deg ha
    exact (m U x).map_mem hs
  map_sign a := by
    obtain ⟨U,x,s,rfl⟩ := P.germ_surj a
    rw [← (P.germ x).map_sign]
    exact (m U x).map_sign s
  map_d a := by
    obtain ⟨U,x,s,rfl⟩ := P.germ_surj a
    rw [← (P.germ x).map_d]
    exact (m U x).map_d s

lemma germLiftHom_germ (x : S.ptOver U p) (s : P.obj U) :
    (P.germLiftHom m h).f ((P.germ x).f s) = (m U x).f s := by rfl

lemma germLiftHom_comp (x : S.ptOver U p) :
    (P.germLiftHom m h).comp (P.germ x) = m U x := by rfl

end

end

end CDGAPresheaf
end OAI.NumberTheory.Transcendence
