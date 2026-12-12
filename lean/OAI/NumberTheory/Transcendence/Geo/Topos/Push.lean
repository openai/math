module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear

/-!
# Direct image

For a geometric morphism `f`, `f.pushSheets a` on `f.Push a`.
Elements are represented by sections over inverse images of charts.
We give operations, adjunction, additivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {p : S.pt} {U V : S.Obj}

lemma exists_sec (a : Sheets A) (x : A p) :
    ∃ (U : S.Obj) (y : S.ptOver U p) (s : a.Sec U), s p y = x := by
  obtain ⟨U,y,s,hs,e⟩ := a.exists_good x
  exact ⟨U,y,a.mkSec s hs,e⟩

lemma exists_sec_over (a : Sheets A) (x : S.ptOver U p) (t : A p) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
      ∃ s : a.Sec V, s p y = t := by
  obtain ⟨V,y,i,e,s,hs,e'⟩ := a.exists_good_over x t
  exact ⟨V,y,i,e,a.mkSec s hs,e'⟩

lemma local_res_eq (x : S.ptOver U p) (s t : a.Sec U) (h : s p x = t p x) :
    ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧ s.res i = t.res i := by
  obtain ⟨V,y,i,e,h⟩ := a.local_eq s.good t.good x h
  exact ⟨V,y,i,e,by ext; apply h⟩

section

variable {Z : Type*}
variable (g : ∀ U, S.ptOver U p → a.Sec U → Z)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s,
  g V y (s.res i) = g U (S.map i p y) s)
include h

lemma exists_secLift (v : A p) :
    ∃ z, ∀ U x (s : a.Sec U), s p x = v → z = g U x s := by
  obtain ⟨U,x,s,rfl⟩ := a.exists_sec v
  refine ⟨g U x s, fun V y t he => ?_⟩
  obtain ⟨W,z,i,j,rfl,rfl⟩ := S.refine_pair x y
  rw [← h, ← h]
  obtain ⟨W',z',k,rfl,e⟩ := local_res_eq z (s.res i) (t.res j) he.symm
  rw [← h, ← h, e]

def secLift (v : A p) : Z := (exists_secLift g h v).choose

lemma secLift_app (x : S.ptOver U p) (s : a.Sec U) :
    secLift g h (s p x) = g U x s :=
  (exists_secLift g h _).choose_spec _ _ _ rfl

end

variable (g : ∀ U, a.Sec U → b.Sec U)
variable (h : ∀ ⦃U V⦄ (i : V ⟶ U) s, g V (s.res i) = (g U s).res i)

/-- Natural transformations define maps. -/
def ofCharts : a.Hom b where
  app p := secLift (fun U x s => g U s p x)
    (fun _ _ i _ _ => by rw [h]; rfl)
  map _ s hs := (g _ (a.mkSec s hs)).good.congr fun _ x =>
    by symm; exact secLift_app _ _ x (a.mkSec s hs)

lemma ofCharts_app (x : S.ptOver U p) (s : a.Sec U) :
    ofCharts g h p (s p x) = g U s p x :=
  by simp [ofCharts, secLift_app]

lemma ofCharts_comp (s : a.Sec U) :
    (ofCharts g h).comp s = g U s := by ext; exact ofCharts_app g h _ _

end Sheets

namespace Geom

universe u v w

variable {S : Site.{u}} {T : Site.{v}} (f : Geom S T)
variable {A : S.pt → Type w} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}

def pushSetsPre (a : Sheets A) : T.Objᵒᵖ ⥤ Type (max u w) where
  obj U := (f.over U.unop).Hom a
  map i := ↾(fun s => s.comp (f.overHom i.unop))
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

def Push (a : Sheets A) (q : T.pt) : Type (max u v w) :=
  T.Stalk (f.pushSetsPre a) q

def pushSheets (a : Sheets A) : Sheets (f.Push a) :=
  T.assocSheets (f.pushSetsPre a)

@[implicit_reducible]
def pushSh (A : Sh S) : Sh T :=
  ⟨_, f.pushSheets A.sheets⟩

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushGerm (x : T.ptOver U q) (s : (f.over U).Hom a) : f.Push a q :=
  T.germ (f.pushSetsPre a) x s

lemma pushGerm_res (i : V ⟶ U) (y : T.ptOver V q) (s : (f.over U).Hom a) :
    f.pushGerm y (s.comp (f.overHom i)) = f.pushGerm (T.map i q y) s :=
  T.germ_map (f.pushSetsPre a) i y s

lemma pushGerm_eq (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x s = f.pushGerm x t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (i : V ⟶ U), T.map i q y = x ∧
        s.comp (f.overHom i) = t.comp (f.overHom i) :=
  T.germ_eq (f.pushSetsPre a) x s t

lemma pushGerm_surj (z : f.Push a q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a), f.pushGerm x s = z :=
  T.germ_surj (f.pushSetsPre a) z

lemma pushGerm_surj₂ (z : f.Push a q) (z' : f.Push b q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' :=
  T.germ_surj₂ (f.pushSetsPre a) (f.pushSetsPre b) z z'

lemma pushGerm_surj₃ (z : f.Push a q) (z' : f.Push b q) (z'' : f.Push c q) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b)
      (u : (f.over U).Hom c),
      f.pushGerm x s = z ∧ f.pushGerm x t = z' ∧ f.pushGerm x u = z'' :=
  T.germ_surj₃ (f.pushSetsPre a) (f.pushSetsPre b) (f.pushSetsPre c) z z' z''

lemma pushGerm_good (s : (f.over U).Hom a) :
    (f.pushSheets a).Good (fun _ x => f.pushGerm x s) :=
  T.germ_good (f.pushSetsPre a) s

def pushSec (s : (f.over U).Hom a) : (f.pushSheets a).Sec U :=
  Sheets.mkSec _ _ (f.pushGerm_good s)

@[simp] lemma pushSec_app (s : (f.over U).Hom a) (x : T.ptOver U q) :
    f.pushSec s q x = f.pushGerm x s := rfl

def pushLift {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h : ∀ ⦃U V⦄ (i : V ⟶ U) y s, g V y (s.comp (f.overHom i)) = g U (T.map i q y) s) :
    f.Push a q → Z :=
  T.germLift (f.pushSetsPre a) g h

lemma pushLift_germ {Z : Type*} (g : ∀ U, T.ptOver U q → (f.over U).Hom a → Z)
    (h) (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushLift g h (f.pushGerm x s) = g U x s := rfl

def counit (a : Sheets A) : (f.pullSheets (f.pushSheets a)).Hom a where
  app p := f.pushLift (fun _ x s => s p x) (by intros; rfl)
  map := T.pull_assoc_map (f.pushSetsPre a) f (fun U (s : (f.over U).Hom a) => s.map)

lemma counit_germ (x : T.ptOver U (f p)) (s : (f.over U).Hom a) :
    f.counit a p (f.pushGerm x s) = s p x := rfl

variable {D : T.pt → Type*} {d : Sheets D}

def transpose (s : (f.pullSheets d).Hom a) : d.Hom (f.pushSheets a) :=
  Sheets.ofCharts (fun _ t => f.pushSec (s.comp (f.pullSec t)))
    (fun _ _ i t => by
      ext; exact f.pushGerm_res i _ (s.comp (f.pullSec t)))

lemma transpose_app (s : (f.pullSheets d).Hom a) (x : T.ptOver U q) (t : d.Sec U) :
    f.transpose s q (t q x) = f.pushGerm x (s.comp (f.pullSec t)) := by
  rw [transpose, Sheets.ofCharts_app]
  rfl

lemma counit_transpose (s : (f.pullSheets d).Hom a) (p : S.pt) (x : D (f p)) :
    f.counit a p (f.transpose s (f p) x) = s p x := by
  obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
  rw [transpose_app]
  rfl

lemma transpose_counit (a : Sheets A) :
    f.transpose (f.counit a) = (f.pushSheets a).id := by
  ext q x
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj x
  exact f.transpose_app _ x (f.pushSec s)

def fromPushSec (s : (f.pushSheets a).Sec U) : (f.over U).Hom a :=
  (f.counit a).comp (f.pullSec s)

@[simp] lemma fromPushSec_pushSec (s : (f.over U).Hom a) :
    f.fromPushSec (f.pushSec s) = s := rfl

lemma pushGerm_fromPushSec (x : T.ptOver U q) (s : (f.pushSheets a).Sec U) :
    f.pushGerm x (f.fromPushSec s) = s q x := by
  have h := f.transpose_app (f.counit a) x s
  rw [transpose_counit] at h
  exact h.symm

@[simp] lemma pushSec_fromPushSec (s : (f.pushSheets a).Sec U) :
    f.pushSec (f.fromPushSec s) = s := by
  ext; exact f.pushGerm_fromPushSec ..

def adj (d : Sheets D) (a : Sheets A) :
    (f.pullSheets d).Hom a ≃ d.Hom (f.pushSheets a) where
  toFun := f.transpose
  invFun s := (f.counit a).comp (f.pullHom s)
  left_inv _ := by ext; exact f.counit_transpose ..
  right_inv s := by
    ext q x
    obtain ⟨U,x,t,rfl⟩ := d.exists_sec x
    rw [transpose_app]
    exact f.pushGerm_fromPushSec x (s.comp t)

lemma push_ext {u v : d.Hom (f.pushSheets a)}
    (h : ∀ p x, f.counit a p (u (f p) x) = f.counit a p (v (f p) x)) : u = v :=
  (f.adj d a).symm.injective (Sheets.Hom.ext (funext fun p => funext (h p)))

lemma transpose_unique (s : (f.pullSheets d).Hom a) (t : d.Hom (f.pushSheets a))
    (h : ∀ p x, f.counit a p (t (f p) x) = s p x) :
    f.transpose s = t :=
  f.push_ext (by simp [h, counit_transpose])

def pushHom (u : a.Hom b) : (f.pushSheets a).Hom (f.pushSheets b) where
  app _ := f.pushLift (fun _ x s => f.pushGerm x (u.comp s))
    (fun _ _ i _ s => f.pushGerm_res i _ (u.comp s))
  map := T.assoc_map (f.pushSetsPre a) (fun _ s => f.pushGerm_good (u.comp s))

lemma pushHom_germ (u : a.Hom b) (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushHom u q (f.pushGerm x s) = f.pushGerm x (u.comp s) := rfl

lemma counit_pushHom (u : a.Hom b) (z : f.Push a (f p)) :
    f.counit b p (f.pushHom u (f p) z) = u p (f.counit a p z) := by
  obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj z
  rfl

lemma pushHom_id : f.pushHom (Sheets.id a) = Sheets.id (f.pushSheets a) :=
  f.push_ext fun _ _ => f.counit_pushHom ..

lemma pushHom_comp (v : b.Hom c) (u : a.Hom b) :
    f.pushHom (v.comp u) = (f.pushHom v).comp (f.pushHom u) := by
  apply f.push_ext
  simp [counit_pushHom]

def pushGlobal {s : ∀ p, A p} (h : a.Global s) : (f.pushSheets a).Sections :=
  f.transpose ⟨fun p _ => s p, fun _ _ _ => h _⟩

lemma pushGlobal_app {s : ∀ p, A p} (h : a.Global s) (x : T.ptOver U q) :
    f.pushGlobal h q () =
      f.pushGerm x ⟨fun p _ => s p, fun _ _ _ => h _⟩ :=
  f.transpose_app _ x ((Sheets.const T Unit).mkSec _ (Sheets.global_const T () U))

end Geom

namespace Sheets

def Map₂.post {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)
    {D : S.pt → Type*} {d : Sheets D}
    (s : d.Hom a) (t : d.Hom b) : d.Hom c :=
  ⟨fun p x => m p (s p x) (t p x), fun _ _ hu => h (s.map hu) (t.map hu)⟩

end Sheets

namespace Geom

variable (f : Geom S T)
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {U V : T.Obj} {p : S.pt} {q : T.pt}

section

variable {m : ∀ p, A p → B p → C p} (h : a.Map₂ b c m)

def pushOp₂ (q : T.pt) : f.Push a q → f.Push b q → f.Push c q :=
  T.germLift₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ x s t => f.pushGerm x (h.post s t))
    (fun _ _ i y s t => f.pushGerm_res i y (h.post s t))

lemma pushOp₂_germ (x : T.ptOver U q) (s : (f.over U).Hom a) (t : (f.over U).Hom b) :
    f.pushOp₂ h q (f.pushGerm x s) (f.pushGerm x t) = f.pushGerm x (h.post s t) := by
  erw [pushOp₂, pushGerm, pushGerm, Site.germLift₂_germ]

lemma map_pushOp₂ : (f.pushSheets a).Map₂ (f.pushSheets b) (f.pushSheets c) (f.pushOp₂ h) :=
  T.assoc_map₂ (f.pushSetsPre a) (f.pushSetsPre b)
    (fun _ s t => (f.pushGerm_good (h.post s t)).congr (fun _ x => (f.pushOp₂_germ h x s t).symm))

lemma counit_pushOp₂ (x : f.Push a (f p)) (y : f.Push b (f p)) :
    f.counit c p (f.pushOp₂ h (f p) x y) = m p (f.counit a p x) (f.counit b p y) := by
  obtain ⟨U,x,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [pushOp₂_germ]
  rfl

end

section

variable [∀ p, AddCommGroup (A p)]

@[implicit_reducible]
def pushAbPre (a : Sheets A) [a.Additive] : T.Objᵒᵖ ⥤ AddCommGrpCat where
  obj U := AddCommGrpCat.of ((f.over U.unop).Hom a)
  map i := AddCommGrpCat.ofHom {
    toFun := fun s => s.comp (f.overHom i.unop)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_id U := by
    ext s p x
    exact congrArg (s p) (T.map_id ..)
  map_comp i j := by
    ext s p x
    exact congrArg (s p) (T.map_comp ..)

variable [ha : a.Additive]

instance : AddCommGroup (f.Push a q) :=
  let x := (T.inhabited q).choose_spec.some
  { (inferInstance : AddCommGroup (T.AbStalk (f.pushAbPre a) q)) with
    zero := f.pushGerm x 0
    add := f.pushOp₂ (a := a) (b := a) (c := a) ha.add q
    neg := f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q
    sub := fun y z =>
      f.pushOp₂ (a := a) (b := a) (c := a) ha.add q y
        (f.pushHom (a := a) (b := a) ⟨_, ha.neg⟩ q z)
    nsmul := fun n => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar n⟩ q
    zsmul := fun z => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar z⟩ q }

instance : (f.pushSheets a).Additive :=
  (T.assocAb (f.pushAbPre a)).additive

def pushGermAdd (x : T.ptOver U q) : (f.over U).Hom a →+ f.Push a q :=
  T.abGerm (f.pushAbPre a) x

@[simp] lemma pushGermAdd_apply (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGermAdd x s = f.pushGerm x s := rfl

@[simp] lemma pushGerm_zero (x : T.ptOver U q) :
    f.pushGerm (a := a) x 0 = 0 := map_zero (f.pushGermAdd x)

@[simp] lemma pushGerm_add (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s+t) = f.pushGerm x s + f.pushGerm x t :=
  map_add (f.pushGermAdd x) s t

@[simp] lemma pushGerm_neg (x : T.ptOver U q) (s : (f.over U).Hom a) :
    f.pushGerm x (-s) = -f.pushGerm x s := rfl

@[simp] lemma pushGerm_sub (x : T.ptOver U q) (s t : (f.over U).Hom a) :
    f.pushGerm x (s-t) = f.pushGerm x s - f.pushGerm x t :=
  map_sub (f.pushGermAdd x) s t

@[simp] lemma counit_zero (p : S.pt) : f.counit a p 0 = 0 := by
  obtain ⟨U,⟨x⟩⟩ := T.inhabited (f p)
  rw [← f.pushGerm_zero x]
  rfl

@[simp] lemma counit_add (x y : f.Push a (f p)) :
    f.counit a p (x+y) = f.counit a p x + f.counit a p y := by
  obtain ⟨U,z,s,t,rfl,rfl⟩ := f.pushGerm_surj₂ x y
  rw [← pushGerm_add]
  rfl

def counitAdd (p : S.pt) : f.Push a (f p) →+ A p :=
  ⟨⟨f.counit a p, f.counit_zero p⟩, f.counit_add⟩

@[simp] lemma counitAdd_apply (x : f.Push a (f p)) :
    f.counitAdd p x = f.counit a p x := rfl

variable {D : T.pt → Type*} {d : Sheets D}

@[simp] lemma transpose_zero : f.transpose (0 : (f.pullSheets d).Hom a) = 0 :=
  f.transpose_unique _ _ (fun p _ => f.counit_zero p)

@[simp] lemma transpose_add (s t : (f.pullSheets d).Hom a) :
    f.transpose (s+t) = f.transpose s + f.transpose t :=
  f.transpose_unique _ _ (by simp [counit_transpose])

def adjAdd (d : Sheets D) (a : Sheets A) [a.Additive] :
    (f.pullSheets d).Hom a ≃+ d.Hom (f.pushSheets a) where
  toEquiv := f.adj d a
  map_add' := f.transpose_add

variable {K : Type*} [Ring K] [∀ p, Module K (A p)] [a.HasScalar K]

instance (priority := low) : Module K (f.Push a q) :=
  letI : ∀ U, Module K ((f.pushAbPre a).obj U) :=
    fun U => (inferInstance : Module K ((f.over U.unop).Hom a))
  { T.abModule (f.pushAbPre a) (fun _ _ _ _ _ => rfl) q with
    smul := fun r => f.pushHom (a := a) (b := a) ⟨_, a.map_scalar r⟩ q }

@[simp] lemma pushGerm_scalar (x : T.ptOver U q) (r : K) (s : (f.over U).Hom a) :
    f.pushGerm x (r • s) = r • f.pushGerm x s := rfl

instance : (f.pushSheets a).HasScalar K where
  map r := T.assoc_map (f.pushSetsPre a)
    (fun U (s : (f.over U).Hom a) => f.pushGerm_good (r • s))

@[simp] lemma counit_scalar (x : f.Push a (f p)) (r : K) :
    f.counit a p (r • x) = r • f.counit a p x := by
  obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj x
  rfl

@[simp] lemma transpose_scalar (s : (f.pullSheets d).Hom a) (r : K) :
    f.transpose (r • s) = r • f.transpose s :=
  f.transpose_unique _ _ (by simp [Sheets.Hom.scalar_app, counit_transpose])

end

@[implicit_reducible]
def pushAb (A : AbSh S) : AbSh T where
  stalk q := AddCommGrpCat.of (f.Push A.sheets q)
  sheets := f.pushSheets A.sheets
  additive := inferInstance

instance scalarPushAb {K : Type*} [Ring K] (A : AbSh S) [A.Scalar K] :
    (f.pushAb A).Scalar K where
  inst q := (inferInstance : Module K (f.Push A.sheets q))
  map r := (f.pushSheets A.sheets).map_scalar r

def counitAb (A : AbSh S) : (f.pullAb (f.pushAb A)).Hom A where
  app p := f.counitAdd p
  map := (f.counit A.sheets).map

section

variable {A : AbSh S} {B : AbSh S}

def pushAbHom (u : A.Hom B) : (f.pushAb A).Hom (f.pushAb B) where
  app q := T.abGermLift (f.pushAbPre A.sheets)
    (fun _ x =>
      (f.pushGermAdd x).comp {
        toFun := fun s => (⟨_,u.map⟩ : A.sheets.Hom B.sheets).comp s
        map_zero' := by ext; exact map_zero (u.app _)
        map_add' := by intros; ext; exact map_add (u.app _) _ _ })
    (fun _ _ i y s => f.pushGerm_res i y ((⟨_,u.map⟩ : A.sheets.Hom B.sheets).comp s))
  map := (f.pushHom (a := A.sheets) (b := B.sheets) ⟨_,u.map⟩).map

end

end Geom

end OAI.NumberTheory.Transcendence
