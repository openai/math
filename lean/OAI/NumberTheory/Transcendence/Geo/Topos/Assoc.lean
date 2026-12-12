module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Geom
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.Elements

/-!
# Sheafification

For a presheaf of sets or abelian groups, its associated concrete sheaf.
Stalks are the filtered colimits over pointed neighborhoods as usual.
Unrestricted universe levels.

Use the section-to-stalk maps and the explicit equality criterion; one can
also lift compatible families of maps from presheaf sections to an arbitrary
target sheaf. This even works for a comparison over any geometric map, not
necessarily between charts (e.g., the site morphism from analytification
to the étale site).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable (S : Site.{u})

@[implicit_reducible]
def fiber (p : S.pt) : S.Obj ⥤ Type where
  obj U := S.ptOver U p
  map f := ↾(S.map f p)
  map_id U := by ext; exact S.map_id ..
  map_comp f g := by ext; exact S.map_comp ..

instance (p : S.pt) : IsCofiltered (S.fiber p).Elements where
  nonempty := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨(S.fiber p).elementsMk U y.some⟩
  cone_objs X Y := by
    obtain ⟨W, z, f, g, h, k⟩ := S.refine_pair X.2 Y.2
    exact ⟨(S.fiber p).elementsMk W z, ⟨f,h⟩, ⟨g,k⟩, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨W, z, i, h, k⟩ := S.refine_eq f.1 g.1 X.2 (f.2.trans g.2.symm)
    exact ⟨(S.fiber p).elementsMk W z, ⟨i,h⟩, Functor.Elements.Hom.ext k⟩

variable (P : S.Objᵒᵖ ⥤ Type v)

def Stalk (p : S.pt) : Type (max u v) :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).ColimitType

def germ {U : S.Obj} {p : S.pt} (x : S.ptOver U p) (s : P.obj (op U)) :
    S.Stalk P p :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType (op ((S.fiber p).elementsMk U x)) s

variable {U V : S.Obj} {p : S.pt}

lemma germ_map (f : V ⟶ U) (y : S.ptOver V p) (s : P.obj (op U)) :
    S.germ P y (P.map f.op s) = S.germ P (S.map f p y) s :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType_map
    (show (S.fiber p).elementsMk V y ⟶ (S.fiber p).elementsMk U (S.map f p y)
      from ⟨f, rfl⟩).op s

lemma germ_eq (x : S.ptOver U p) (s t : P.obj (op U)) :
    S.germ P x s = S.germ P x t ↔
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      P.map i.op s = P.map i.op t := by
  refine (((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType_eq_iff_of_isFiltered'
    (j := op ((S.fiber p).elementsMk U x)) s t).trans ?_
  constructor
  · rintro ⟨⟨q⟩, i, e⟩
    exact ⟨q.obj, q.val, i.unop.hom, i.unop.map_val, e⟩
  · rintro ⟨V, y, i, h, e⟩
    let f : (S.fiber p).elementsMk V y ⟶ (S.fiber p).elementsMk U x := ⟨i, h⟩
    exact ⟨op ((S.fiber p).elementsMk V y), f.op, e⟩

lemma germ_surj (a : S.Stalk P p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U)), S.germ P x s = a := by
  obtain ⟨⟨q⟩, s, e⟩ :=
    ((Functor.Elements.π (S.fiber p)).op ⋙ P).ιColimitType_jointly_surjective a
  exact ⟨q.obj, q.val, s, e⟩

lemma germ_surj_over (a : S.Stalk P p) (x : S.ptOver U p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ t, S.germ P y t = a := by
  obtain ⟨W,z,s,rfl⟩ := S.germ_surj P a
  obtain ⟨V,y,i,j,rfl,rfl⟩ := S.refine_pair x z
  exact ⟨V,y,i,rfl,_,S.germ_map P j y s⟩

lemma germ_surj₂ (Q : S.Objᵒᵖ ⥤ Type*) (a : S.Stalk P p) (b : S.Stalk Q p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U)) (t : Q.obj (op U)),
      S.germ P x s = a ∧ S.germ Q x t = b := by
  obtain ⟨V,y,s,rfl⟩ := S.germ_surj P a
  obtain ⟨U,x,i,rfl,t,e⟩ := S.germ_surj_over Q b y
  exact ⟨U,x,_,t,S.germ_map P i x s,e⟩

lemma germ_surj₃ (Q R : S.Objᵒᵖ ⥤ Type*) (a : S.Stalk P p) (b : S.Stalk Q p)
    (c : S.Stalk R p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : P.obj (op U))
      (t : Q.obj (op U)) (v : R.obj (op U)),
      S.germ P x s = a ∧ S.germ Q x t = b ∧ S.germ R x v = c := by
  obtain ⟨V,y,s,t,rfl,rfl⟩ := S.germ_surj₂ P Q a b
  obtain ⟨U,x,i,rfl,v,e⟩ := S.germ_surj_over R c y
  exact ⟨U,x,_,_,v,S.germ_map P i x s,S.germ_map Q i x t,e⟩

section
variable (Q : S.Objᵒᵖ ⥤ Type*) {Z : Type*}
variable (m : ∀ U, S.ptOver U p → P.obj (op U) → Q.obj (op U) → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s t,
  m V y (P.map i.op s) (Q.map i.op t) = m U (S.map i p y) s t)
include h

private lemma lift2_aux (x : S.ptOver U p) (s s' : P.obj (op U)) (t t' : Q.obj (op U))
    (hs : S.germ P x s = S.germ P x s') (ht : S.germ Q x t = S.germ Q x t') :
    m U x s t = m U x s' t' := by
  apply Eq.trans (b := m U x s' t)
  · obtain ⟨V,y,i,rfl,e⟩ := (S.germ_eq ..).mp hs
    rw [← h, ← h, e]
  · obtain ⟨V,y,i,rfl,e⟩ := (S.germ_eq ..).mp ht
    rw [← h, ← h, e]

lemma exists_germLift₂ (a : S.Stalk P p) (b : S.Stalk Q p) :
    ∃ z, ∀ U x s t, S.germ P x s = a → S.germ Q x t = b → z = m U x s t := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := S.germ_surj₂ P Q a b
  refine ⟨m U x s t, fun V y s' t' hs ht => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  apply lift2_aux S P Q m h
  · rw [germ_map, germ_map, hs]
  · rw [germ_map, germ_map, ht]

noncomputable def germLift₂ (a : S.Stalk P p) (b : S.Stalk Q p) : Z :=
  (S.exists_germLift₂ P Q m h a b).choose

lemma germLift₂_germ (x : S.ptOver U p) (s t) :
    S.germLift₂ P Q m h (S.germ P x s) (S.germ Q x t) = m U x s t :=
  (S.exists_germLift₂ P Q m h _ _).choose_spec _ _ _ _ rfl rfl

end

def germLift {Z : Type*} (m : ∀ U, S.ptOver U p → P.obj (op U) → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
      m V y (P.map i.op s) = m U (S.map i p y) s) :
    S.Stalk P p → Z :=
  ((Functor.Elements.π (S.fiber p)).op ⋙ P).descColimitType {
    pt := Z
    ι j := m _ j.unop.2
    ι_naturality {_ j'} f := funext fun x =>
      (h f.unop.1 j'.unop.2 x).trans
        (congrArg (fun y => m _ y x) f.unop.2) }

lemma germLift_germ {Z : Type*} (m : ∀ U, S.ptOver U p → P.obj (op U) → Z)
    (h) (x : S.ptOver U p) (s) :
    S.germLift P m h (S.germ P x s) = m U x s := rfl

def assocBasis : Sheets.Basis (S.Stalk P) where
  Basic {U} s := ∃ t : P.obj (op U), (fun _ x => S.germ P x t) = s
  res i _ hs := by
    obtain ⟨t,rfl⟩ := hs
    exact ⟨P.map i.op t, funext fun _ => funext fun x => S.germ_map P i x t⟩
  exists_basic a := by
    obtain ⟨U,x,s,e⟩ := S.germ_surj P a
    exact ⟨U,x,_, ⟨s,rfl⟩,e⟩
  local_eq hs ht _ x h := by
    obtain ⟨s,rfl⟩ := hs
    obtain ⟨t,rfl⟩ := ht
    obtain ⟨V,y,i,e,e'⟩ := (S.germ_eq P x s t).mp h
    exact ⟨V,y,i,e,fun q z => (S.germ_eq ..).mpr ⟨V,z,i,rfl,e'⟩⟩

def assocSheets : Sheets (S.Stalk P) := (S.assocBasis P).generate

lemma germ_good (s : P.obj (op U)) :
    (S.assocSheets P).Good (fun _ x => S.germ P x s) :=
  (S.assocBasis P).good ⟨s,rfl⟩

lemma assoc_map {A : S.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P p → A p}
    (h : ∀ U (s : P.obj (op U)), a.Good (fun q x => m q (S.germ P x s))) :
    (S.assocSheets P).Map a m :=
  (S.assocBasis P).map (by rintro U _ ⟨s,rfl⟩; exact h U s)

lemma assoc_map₂ (Q : S.Objᵒᵖ ⥤ Type*) {A : S.pt → Type*} {a : Sheets A}
    {m : ∀ p, S.Stalk P p → S.Stalk Q p → A p}
    (h : ∀ U (s : P.obj (op U)) (t : Q.obj (op U)),
      a.Good (fun q x => m q (S.germ P x s) (S.germ Q x t))) :
    (S.assocSheets P).Map₂ (S.assocSheets Q) a m :=
  (S.assocBasis P).map₂ (S.assocBasis Q)
    (by rintro U _ _ ⟨s,rfl⟩ ⟨t,rfl⟩; exact h U s t)

/-- Even after inverse image, the sheaf is generated by the sections coming
from charts. It suffices that a putative map is well-defined on stalks and
that it is a sheaf map on these generators: enough extend across every point. -/
lemma pull_assoc_map {R : Site} (f : Geom R S)
    {A : R.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P (f p) → A p}
    (h : ∀ U (s : P.obj (op U)), (f.over U).Map a (fun p x => m p (S.germ P x s))) :
    (f.pullSheets (S.assocSheets P)).Map a m := by
  intro D t ht
  apply a.locality
  intro p x
  obtain ⟨U,y,s,e⟩ := S.germ_surj P (t p x)
  obtain ⟨E,z,i,rfl,u,hu,rfl⟩ := (f.over U).exists_good_over x y
  obtain ⟨E',z',j,rfl,he⟩ :=
    (f.pullSheets (S.assocSheets P)).local_eq (f.pull_good hu (S.germ_good P s)) (ht.res i) z e
  refine ⟨E',z',j ≫ i,R.map_comp ..,((h U s hu).res j).congr fun q z => ?_⟩
  simpa using congrArg (m q) (he q z)

lemma pull_assoc_map₂ (Q : S.Objᵒᵖ ⥤ Type*) {R : Site} (f : Geom R S)
    {A : R.pt → Type*} {a : Sheets A} {m : ∀ p, S.Stalk P (f p) → S.Stalk Q (f p) → A p}
    (h : ∀ U (s : P.obj (op U)) (t : Q.obj (op U)),
      (f.over U).Map a (fun p x => m p (S.germ P x s) (S.germ Q x t))) :
    (f.pullSheets (S.assocSheets P)).Map₂ (f.pullSheets (S.assocSheets Q)) a m := by
  intro D v w hv hw
  apply a.locality
  intro p x
  obtain ⟨U,y,s,t,es,et⟩ := S.germ_surj₂ P Q (v p x) (w p x)
  obtain ⟨E,z,i,rfl,u,hu,rfl⟩ := (f.over U).exists_good_over x y
  obtain ⟨E',z',j,rfl,hs⟩ :=
    (f.pullSheets _).local_eq (f.pull_good hu (S.germ_good P s)) (hv.res i) z es
  obtain ⟨E'',z'',k,rfl,ht⟩ :=
    (f.pullSheets _).local_eq ((f.pull_good hu (S.germ_good Q t)).res j) ((hw.res i).res j) z' et
  refine ⟨E'',z'',k ≫ j ≫ i,by simp,(((h U s t hu).res j).res k).congr fun q z => ?_⟩
  simpa using congrArg₂ (m q) (hs q (R.map k q z)) (ht q z)

def assocSh : Sh S := ⟨_, S.assocSheets P⟩

section

variable (M : S.Objᵒᵖ ⥤ AddCommGrpCat.{v})

def AbStalk (p : S.pt) : Type (max u v) :=
  S.Stalk (M ⋙ forget _) p

def germ₀ (x : S.ptOver U p) : M.obj (op U) → S.AbStalk M p :=
  S.germ (M ⋙ forget _) x

private lemma germ₀_map (i : V ⟶ U) (y : S.ptOver V p) (s : M.obj (op U)) :
    S.germ₀ M y (M.map i.op s) = S.germ₀ M (S.map i p y) s :=
  S.germ_map (M ⋙ forget _) i y s

private lemma germ₀_zero_eq (x : S.ptOver U p) (y : S.ptOver V p) :
    S.germ₀ M x 0 = S.germ₀ M y 0 := by
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← germ₀_map, ← germ₀_map]
  simp

noncomputable instance : Zero (S.AbStalk M p) :=
  ⟨S.germ₀ M (S.inhabited p).choose_spec.some 0⟩

private lemma germ₀_zero (x : S.ptOver U p) : S.germ₀ M x 0 = 0 :=
  S.germ₀_zero_eq M x _

noncomputable instance : Add (S.AbStalk M p) :=
  ⟨S.germLift₂ (M ⋙ forget _) (M ⋙ forget _)
    (fun U x (s t : M.obj (op U)) => S.germ₀ M x (s+t))
    (by
      intro U V i y s t
      rw [← germ₀_map, map_add]
      rfl)⟩

private lemma germ₀_add (x : S.ptOver U p) (s t : M.obj (op U)) :
    S.germ₀ M x (s+t) = S.germ₀ M x s + S.germ₀ M x t := by
  symm
  exact S.germLift₂_germ (M ⋙ forget _) (M ⋙ forget _) _ _ x s t

instance : Neg (S.AbStalk M p) :=
  ⟨S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (-s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_neg]
      rfl)⟩

private lemma germ₀_neg (x : S.ptOver U p) (s : M.obj (op U)) :
    S.germ₀ M x (-s) = -S.germ₀ M x s := rfl

instance : NSMul (S.AbStalk M p) :=
  ⟨fun n => S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (n • s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_nsmul]
      rfl)⟩

private lemma germ₀_nsmul (x : S.ptOver U p) (n : ℕ) (s : M.obj (op U)) :
    S.germ₀ M x (n • s) = n • S.germ₀ M x s := rfl

instance : ZSMul (S.AbStalk M p) :=
  ⟨fun n => S.germLift (M ⋙ forget _)
    (fun U x (s : M.obj (op U)) => S.germ₀ M x (n • s))
    (by
      intro U V i y s
      rw [← germ₀_map, map_zsmul]
      rfl)⟩

private lemma germ₀_zsmul (x : S.ptOver U p) (n : ℤ) (s : M.obj (op U)) :
    S.germ₀ M x (n • s) = n • S.germ₀ M x s := rfl

private lemma germ₀_surj₃ (a b c : S.AbStalk M p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s t v : M.obj (op U)),
      S.germ₀ M x s = a ∧ S.germ₀ M x t = b ∧ S.germ₀ M x v = c :=
  S.germ_surj₃ (M ⋙ forget _) (M ⋙ forget _) (M ⋙ forget _) a b c

noncomputable instance : AddCommGroup (S.AbStalk M p) where
  nsmul_zero a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_nsmul, zero_nsmul, germ₀_zero]
  nsmul_succ n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_nsmul, succ_nsmul, germ₀_add, germ₀_nsmul]
  zsmul_zero' a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    simp [← germ₀_zsmul, germ₀_zero]
  zsmul_succ' n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_zsmul, ← germ₀_zsmul, ← germ₀_add, SubNegMonoid.zsmul_succ']
  zsmul_neg' n a := by
    obtain ⟨_,_,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_zsmul, ← germ₀_zsmul, ← germ₀_neg, SubNegMonoid.zsmul_neg']
  add_assoc a b c := by
    obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := S.germ₀_surj₃ M a b c
    simp only [← germ₀_add, add_assoc]
  add_comm a b := by
    obtain ⟨_,_,_,_,_,rfl,rfl,_⟩ := S.germ₀_surj₃ M a b a
    rw [← germ₀_add, ← germ₀_add, add_comm]
  zero_add a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← S.germ₀_zero M x, ← germ₀_add, zero_add]
  add_zero a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← S.germ₀_zero M x, ← germ₀_add, add_zero]
  neg_add_cancel a := by
    obtain ⟨_,x,_,_,_,rfl,_⟩ := S.germ₀_surj₃ M a a a
    rw [← germ₀_neg, ← germ₀_add, neg_add_cancel, germ₀_zero]

noncomputable def abGerm (x : S.ptOver U p) : M.obj (op U) →+ S.AbStalk M p where
  toFun := S.germ₀ M x
  map_zero' := by exact S.germ₀_zero M x
  map_add' := by exact S.germ₀_add M x

theorem abGerm_map (i : V ⟶ U) (y : S.ptOver V p) (s : M.obj (op U)) :
    S.abGerm M y (M.map i.op s) = S.abGerm M (S.map i p y) s :=
  S.germ₀_map M i y s

theorem abGerm_eq (x : S.ptOver U p) (s t : M.obj (op U)) :
    S.abGerm M x s = S.abGerm M x t ↔
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        M.map i.op s = M.map i.op t :=
  S.germ_eq (M ⋙ forget _) x s t

theorem abGerm_surj (a : S.AbStalk M p) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (s : M.obj (op U)), S.abGerm M x s = a :=
  S.germ_surj (M ⋙ forget _) a

@[implicit_reducible]
noncomputable def assocAb : AbSh S where
  stalk p := AddCommGrpCat.of (S.AbStalk M p)
  sheets := S.assocSheets (M ⋙ forget _)
  additive := by
    constructor
    · intro U
      exact (S.germ_good (M ⋙ forget _) (U := U) (0 : M.obj (op U))).congr
        (fun _ x => S.germ₀_zero M x)
    · refine S.assoc_map₂ (M ⋙ forget _) (M ⋙ forget _)
        (m := fun p (s t : S.AbStalk M p) => s+t) ?_
      intro U s t
      change M.obj (op U) at s t
      exact (S.germ_good (M ⋙ forget _) (U := U) (s+t)).congr
        (fun _ x => S.germ₀_add M x s t)
    · refine S.assoc_map (M ⋙ forget _) (m := fun p (s : S.AbStalk M p) => -s) ?_
      intro U s
      change M.obj (op U) at s
      exact S.germ_good (M ⋙ forget _) (U := U) (-s)

lemma abGerm_good (s : M.obj (op U)) :
    (S.assocAb M).sheets.Good (fun _ x => S.abGerm M x s) :=
  S.germ_good (M ⋙ forget _) s

noncomputable def abGermLift {Z : Type*} [AddCommGroup Z]
    (m : ∀ U, S.ptOver U p → M.obj (op U) →+ Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
      m V y (M.map i.op s) = m U (S.map i p y) s) :
    S.AbStalk M p →+ Z where
  toFun := S.germLift (M ⋙ forget _) (fun U x => (m U x : _ → Z)) h
  map_zero' := by
    obtain ⟨U,x⟩ := S.inhabited p
    rw [← S.germ₀_zero M x.some]
    exact (S.germLift_germ (M ⋙ forget _) _ h x.some (0 : M.obj (op U))).trans (map_zero _)
  map_add' a b := by
    obtain ⟨U,x,s,t,_,rfl,rfl,_⟩ := S.germ₀_surj₃ M a b a
    rw [← germ₀_add]
    simpa only [germ₀, germLift_germ] using map_add (m U x) s t

lemma abGermLift_germ {Z : Type*} [AddCommGroup Z]
    (m : ∀ U, S.ptOver U p → M.obj (op U) →+ Z)
    (h) (x : S.ptOver U p) (s) :
    S.abGermLift M m h (S.abGerm M x s) = m U x s :=
  S.germLift_germ (M ⋙ forget _) _ h x s

end

end OAI.NumberTheory.Transcendence.Site
