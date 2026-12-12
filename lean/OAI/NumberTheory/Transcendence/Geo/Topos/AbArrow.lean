module

public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import Mathlib.Algebra.Exact.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxSh
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Geom

/-!
# Arrows on abelian sheaves; low-degree Godement cochains

Abelian sheaf maps API patterned on `CxSh`. `AbSh.D0`, `D1`, `D2`
explicit discontinuous cochains in Godement degrees 0,1,2.

`δ0` has sign global minus coaction; `δ1` alternates global minus
duplication plus coaction. The comparison with the actual Godement
total complex is developed separately. Includes naturality, exactness
(vertical), `Hom.Connecting` (connecting cocycle in degree 1, sign +δ).
Also `AbSh.sub` for open subgroups and `AbSh.Hom.kernel`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function Site

variable {S : Site} {T : Site} {R : Site} {Q : Site}

namespace AbSh

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

lemma app_injective : Function.Injective (app : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

def id (A : AbSh S) : A.Hom A :=
  ⟨fun _ => .id _, .id _⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun p => (g.app p).comp (f.app p), g.map.comp f.map⟩

@[simp] lemma id_app (p : S.pt) : (id A).app p = .id _ := rfl

@[simp] lemma comp_app (g : B.Hom C) (f : A.Hom B) (p : S.pt) :
    (g.comp f).app p = (g.app p).comp (f.app p) := rfl

@[simp] lemma id_comp (f : A.Hom B) : (id B).comp f = f := rfl
@[simp] lemma comp_id (f : A.Hom B) : f.comp (id A) = f := rfl
lemma comp_assoc (h : C.Hom D) (g : B.Hom C) (f : A.Hom B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (A.Hom B) :=
  ⟨⟨0, fun _ _ _ => Sheets.good_zero _ _⟩⟩

instance : Add (A.Hom B) :=
  ⟨fun f g => ⟨f.app + g.app, fun _ _ hs => (f.map hs).add (g.map hs)⟩⟩

instance : Neg (A.Hom B) :=
  ⟨fun f => ⟨-f.app, fun _ _ hs => (f.map hs).neg⟩⟩

instance : Sub (A.Hom B) :=
  ⟨fun f g => ⟨f.app - g.app, fun _ _ hs => (f.map hs).sub (g.map hs)⟩⟩

instance : SMul ℕ (A.Hom B) :=
  ⟨fun n f => ⟨n • f.app, fun _ _ hs => (f.map hs).nsmul n⟩⟩

instance : SMul ℤ (A.Hom B) :=
  ⟨fun z f => ⟨z • f.app, fun _ _ hs => (f.map hs).zsmul z⟩⟩

instance : AddCommGroup (A.Hom B) :=
  Function.Injective.addCommGroup app app_injective
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] lemma zero_app : (0 : A.Hom B).app = 0 := rfl
@[simp] lemma add_app (f g : A.Hom B) : (f+g).app = f.app + g.app := rfl
@[simp] lemma neg_app (f : A.Hom B) : (-f).app = -f.app := rfl
@[simp] lemma sub_app (f g : A.Hom B) : (f-g).app = f.app - g.app := rfl
@[simp] lemma nsmul_app (n : ℕ) (f : A.Hom B) : (n • f).app = n • f.app := rfl
@[simp] lemma zsmul_app (z : ℤ) (f : A.Hom B) : (z • f).app = z • f.app := rfl

end Hom

structure Arrow (A : AbSh T) (B : AbSh S) where
  base : Geom S T
  app (p : S.pt) : A.stalk (base p) →+ B.stalk p
  map : (base.pullSheets A.sheets).Map B.sheets (fun p => app p)

@[implicit_reducible]
def Hom.arrow {A : AbSh S} {B : AbSh S} (u : A.Hom B) : A.Arrow B where
  base := .id _
  app := u.app
  map := by rw [Geom.pull_id]; exact u.map

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R} {D : AbSh Q}

lemma ext {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p, HEq (f.app p) (g.app p)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => eq_of_heq (ha p)
  rfl

lemma ext_apply {f g : A.Arrow B} (hb : f.base = g.base)
    (ha : ∀ p (h : f.base p = g.base p) x,
      f.app p x = g.app p (h ▸ x)) : f = g := by
  rcases f with ⟨b, f, hf⟩
  rcases g with ⟨b', g, hg⟩
  obtain rfl : b = b' := hb
  obtain rfl : f = g := funext fun p => AddMonoidHom.ext (ha p rfl)
  rfl

@[implicit_reducible]
def ofHom (f : Geom S T) (u : (f.pullAb A).Hom B) : A.Arrow B :=
  ⟨f, u.app, u.map⟩

def hom (u : A.Arrow B) : (u.base.pullAb A).Hom B :=
  ⟨u.app, u.map⟩

@[implicit_reducible]
def id (A : AbSh T) : A.Arrow A := (Hom.id A).arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C where
  base := u.base.comp v.base
  app p := (v.app p).comp (u.app (v.base p))
  map := u.map.pull_trans v.map

lemma comp_base (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).base = u.base.comp v.base := rfl

lemma comp_app (v : B.Arrow C) (u : A.Arrow B) (p : R.pt) :
    (v.comp u).app p = (v.app p).comp (u.app (v.base p)) := rfl

@[simp] lemma id_comp (u : A.Arrow B) : (id B).comp u = u :=
  ext (Geom.comp_id _) fun _ => .refl _

@[simp] lemma comp_id (u : A.Arrow B) : u.comp (id A) = u :=
  ext (Geom.id_comp _) fun _ => .refl _

lemma comp_assoc (w : C.Arrow D) (v : B.Arrow C) (u : A.Arrow B) :
    (w.comp v).comp u = w.comp (v.comp u) :=
  ext (Geom.comp_assoc ..).symm fun _ => .refl _

end Arrow

lemma Hom.comp_arrow {A : AbSh S} {B : AbSh S} {C : AbSh S}
    (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext (Geom.comp_id _).symm fun _ => .refl _

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

def Hom.const (S : Site) (u : X →+ Y) : (AbSh.const S X).Hom (AbSh.const S Y) :=
  ⟨fun _ => u, Sheets.map_const S u⟩

@[implicit_reducible]
def Arrow.const (f : Geom S T) (u : X →+ Y) : (AbSh.const T X).Arrow (AbSh.const S Y) where
  base := f
  app _ := u
  map := show (f.pullSheets (.const T X)).Map _ _ from
    (f.pull_const X).symm ▸ Sheets.map_const S u

end AbSh

def Geom.pullAbHom (f : Geom S T) {A : AbSh T} {B : AbSh T} (u : A.Hom B) :
    (f.pullAb A).Hom (f.pullAb B) :=
  ⟨fun p => u.app (f p), f.pull_map u.map⟩

@[implicit_reducible]
def CxSh.Arrow.term {A : CxSh T} {B : CxSh S} (u : A.Arrow B) (i : ℤ) :
    (A.term i).Arrow (B.term i) :=
  ⟨u.base, fun p => (u.app p).f i, u.map i⟩

namespace AbSh

/-! ## Discontinuous cochains -/

@[implicit_reducible]
def sky (A : AbSh S) : AbSh S where
  stalk p := .of (G (fun q => A.stalk q) p)
  sheets := G.sheets _
  additive := inferInstanceAs (Sheets.Additive (G.sheets (fun q => A.stalk q)))

def coact (A : AbSh S) : A.Hom A.sky where
  app := A.sheets.coactAddHom
  map := G.sheets_coact A.sheets

abbrev D0 (A : AbSh S) := ∀ p, A.stalk p
abbrev D1 (A : AbSh S) := ∀ p, G (fun q => A.stalk q) p
abbrev D2 (A : AbSh S) := ∀ p, G (G (fun q => A.stalk q)) p

def δ0 (A : AbSh S) : A.D0 →+ A.D1 where
  toFun x p := G.global x p - A.sheets.coact p (x p)
  map_zero' := by ext; simp; rfl
  map_add' x y := by
    funext p
    have h : G.global (x+y) p = _ := G.global_add x y p
    rw [h, Pi.add_apply, Pi.add_apply, Sheets.coact_add, add_sub_add_comm]

lemma δ0_apply (A : AbSh S) (x) (p) :
    A.δ0 x p = G.global x p - A.sheets.coact p (x p) := rfl

lemma δ0_zero_iff (A : AbSh S) (x) :
    A.δ0 x = 0 ↔ A.sheets.Global x := by
  simp [funext_iff, δ0_apply, sub_eq_zero, Sheets.global_iff_coact]
  exact forall_congr' fun _ => eq_comm

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def sky (f : A.Hom B) : A.sky.Hom B.sky :=
  ⟨fun _ => G.mapAddHom f.app, G.sheets_map _⟩

def d0 (f : A.Hom B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x p)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def d1 (f : A.Hom B) : A.D1 →+ B.D1 := f.sky.d0
def d2 (f : A.Hom B) : A.D2 →+ B.D2 := f.sky.d1

lemma d0_apply (f : A.Hom B) (x p) : f.d0 x p = f.app p (x p) := rfl
lemma d1_apply (f : A.Hom B) (x p) :
    f.d1 x p = G.map (fun q => f.app q) (x p) := rfl
lemma d2_apply (f : A.Hom B) (x p) :
    f.d2 x p = G.map (fun _ => G.map (fun q => f.app q)) (x p) := rfl

lemma coact (f : A.Hom B) : B.coact.comp f = f.sky.comp A.coact := by
  ext p x
  exact f.map.coact p x

@[simp] lemma sky_id : (id A).sky = id _ := by
  ext p x
  exact G.map_id _

@[simp] lemma sky_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).sky = g.sky.comp f.sky := by
  ext p x
  exact (G.map_map _ _ x).symm

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

lemma comp_d0 (g : B.Hom C) (f : A.Hom B) (x) :
    (g.comp f).d0 x = g.d0 (f.d0 x) := rfl

@[simp] lemma id_d1 (x) : (id A).d1 x = x := by
  unfold d1; rw [sky_id]
  exact id_d0 (A := A.sky) x

lemma comp_d1 (g : B.Hom C) (f : A.Hom B) (x) :
    (g.comp f).d1 x = g.d1 (f.d1 x) := by
  unfold d1; rw [sky_comp]
  exact comp_d0 g.sky f.sky x

@[simp] lemma id_d2 (x) : (id A).d2 x = x := by
  unfold d2; rw [sky_id]
  exact id_d1 (A := A.sky) x

lemma comp_d2 (g : B.Hom C) (f : A.Hom B) (x) :
    (g.comp f).d2 x = g.d2 (f.d2 x) := by
  unfold d2; rw [sky_comp]
  exact comp_d1 g.sky f.sky x

end Hom

def δ1 (A : AbSh S) : A.D1 →+ A.D2 :=
  (show A.D1 →+ A.D2 from A.sky.δ0) + (show A.D1 →+ A.D2 from A.coact.d1)

lemma δ1_apply (A : AbSh S) (x) (p) :
    A.δ1 x p = G.global x p - (x p).dup + G.map A.sheets.coact (x p) := by
  have h : A.sky.sheets.coact p (x p) = (x p).dup :=
    congrFun (congrFun (G.coact_sheets _) p) _
  rw [← h]
  rfl

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

@[implicit_reducible]
def sky (f : A.Arrow B) : A.sky.Arrow B.sky :=
  ⟨f.base, fun _ => f.base.gOverAddHom f.app, f.base.sheets_gOver _⟩

lemma sky_app (f : A.Arrow B) (p) (x) :
    f.sky.app p x = f.base.gOver (fun q => f.app q) x := rfl

def d0 (f : A.Arrow B) : A.D0 →+ B.D0 where
  toFun x p := f.app p (x (f.base p))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def d1 (f : A.Arrow B) : A.D1 →+ B.D1 := f.sky.d0
def d2 (f : A.Arrow B) : A.D2 →+ B.D2 := f.sky.d1

lemma d0_apply (f : A.Arrow B) (x p) : f.d0 x p = f.app p (x (f.base p)) := rfl
lemma d1_apply (f : A.Arrow B) (x p) :
    f.d1 x p = f.base.gOver (fun q => f.app q) (x (f.base p)) := rfl
lemma d2_apply (f : A.Arrow B) (x p) :
    f.d2 x p = f.base.gOver (fun _ => f.base.gOver (fun q => f.app q)) (x (f.base p)) := rfl

lemma _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_sky
    {E : AbSh T} (f : A.Hom E) : f.arrow.sky = f.sky.arrow :=
  ext rfl fun _ => heq_of_eq <| AddMonoidHom.ext (Geom.id_gOver _ _)

@[simp] lemma sky_id : (id A).sky = id _ := by
  rw [id, Hom.arrow_sky, Hom.sky_id]; rfl

@[simp] lemma sky_comp (g : B.Arrow C) (f : A.Arrow B) :
    (g.comp f).sky = g.sky.comp f.sky :=
  ext rfl fun p => heq_of_eq <| AddMonoidHom.ext fun x =>
    (Geom.gOver_gOver (X := fun p => B.stalk p) (Z := fun p => C.stalk p)
      (A := fun p => A.stalk p) f.base (fun q => f.app q) g.base (fun q => g.app q) p x).symm

lemma coact_app (f : A.Arrow B) (p x) :
    B.sheets.coact p (f.app p x) =
      f.base.gOver (fun q => f.app q) (A.sheets.coact _ x) :=
  (f.base.map_pull_iff_coact ..).mp f.map ..

lemma coact (f : A.Arrow B) :
    B.coact.arrow.comp f = f.sky.comp A.coact.arrow :=
  ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun p =>
    heq_of_eq <| AddMonoidHom.ext (f.coact_app p)

@[simp] lemma id_d0 (x) : (id A).d0 x = x := rfl

lemma comp_d0 (g : B.Arrow C) (f : A.Arrow B) (x) :
    (g.comp f).d0 x = g.d0 (f.d0 x) := rfl

@[simp] lemma id_d1 (x) : (id A).d1 x = x := by
  unfold d1; rw [sky_id]
  exact id_d0 (A := A.sky) x

lemma comp_d1 (g : B.Arrow C) (f : A.Arrow B) (x) :
    (g.comp f).d1 x = g.d1 (f.d1 x) := by
  unfold d1; rw [sky_comp]
  exact comp_d0 g.sky f.sky x

@[simp] lemma id_d2 (x) : (id A).d2 x = x := by
  unfold d2; rw [sky_id]
  exact id_d1 (A := A.sky) x

lemma comp_d2 (g : B.Arrow C) (f : A.Arrow B) (x) :
    (g.comp f).d2 x = g.d2 (f.d2 x) := by
  unfold d2; rw [sky_comp]
  exact comp_d1 g.sky f.sky x

lemma δ0_d0 (f : A.Arrow B) (x) : B.δ0 (f.d0 x) = f.d1 (A.δ0 x) := by
  funext p
  change B.δ0 _ _ = f.sky.app p (A.δ0 _ (f.base p))
  rw [δ0_apply, δ0_apply, map_sub, sky_app, sky_app, Geom.gOver_global, d0_apply,
    coact_app]
  rfl

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

@[simp] lemma arrow_d0 (f : A.Hom B) : f.arrow.d0 = f.d0 := rfl

@[simp] lemma arrow_d1 (f : A.Hom B) : f.arrow.d1 = f.d1 := by
  rw [Arrow.d1, arrow_sky]; rfl

@[simp] lemma arrow_d2 (f : A.Hom B) : f.arrow.d2 = f.d2 := by
  rw [Arrow.d2, arrow_sky, arrow_d1]; rfl

lemma δ0_d0 (f : A.Hom B) (x) : B.δ0 (f.d0 x) = f.d1 (A.δ0 x) := by
  simpa using f.arrow.δ0_d0 x

end Hom

lemma Arrow.δ1_d1 {A : AbSh T} {B : AbSh S} (f : A.Arrow B) (x) :
    B.δ1 (f.d1 x) = f.d2 (A.δ1 x) := by
  have h : B.coact.d1 (f.d1 x) = f.sky.d1 (A.coact.d1 x) := by
    rw [← Hom.arrow_d1, ← Hom.arrow_d1, ← Arrow.comp_d1, f.coact, Arrow.comp_d1]
  unfold δ1
  rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, h, map_add]
  exact congrArg₂ (· + ·) (f.sky.δ0_d0 x) rfl

@[simp] lemma δ1_δ0 (A : AbSh S) (x) : A.δ1 (A.δ0 x) = 0 := by
  have h : A.δ0 x + (show A.D1 from A.coact.d0 x) = G.global x := funext fun _ => sub_add_cancel ..
  rw [δ1, AddMonoidHom.add_apply, ← Hom.δ0_d0, ← map_add, h, δ0_zero_iff]
  exact G.sheets_global x

namespace Hom
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

lemma δ1_d1 (f : A.Hom B) (x) : B.δ1 (f.d1 x) = f.d2 (A.δ1 x) := by
  simpa using f.arrow.δ1_d1 x

/-! ### Additivity and exactness -/

@[simp] lemma sky_zero : (0 : A.Hom B).sky = 0 := by
  ext p x
  change G.map (fun q (_ : A.stalk q) => (0 : B.stalk q)) x = 0
  induction x using G.inductionOn with
  | of_germ => rw [G.map_germ]; exact G.germ_zero _

@[simp] lemma sky_add (f g : A.Hom B) : (f+g).sky = f.sky + g.sky := by
  ext p x
  change G.map (fun q y => f.app q y + g.app q y) x =
    G.map (fun q => f.app q) x + G.map (fun q => g.app q) x
  induction x using G.inductionOn with
  | of_germ => rw [G.map_germ,G.map_germ,G.map_germ]; exact G.germ_add ..

lemma sky_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) (p) :
    Injective (f.sky.app p) :=
  G.map_injective h

lemma sky_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) (p) :
    Surjective (f.sky.app p) :=
  G.map_surjective h

lemma sky_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) (p) :
    Exact (f.sky.app p) (g.sky.app p) := by
  intro y
  constructor
  · change G.map (fun q => g.app q) y = 0 → _
    induction y using G.inductionOn with
    | of_germ U s x =>
      intro e
      rw [G.map_germ, ← G.germ_zero x] at e
      obtain ⟨V,z,i,_,rfl,_,e⟩ := (G.germ_eq_iff ..).mp e
      choose a ha using fun q w => (h q _).mp (e q w)
      refine ⟨G.germ a z, ?_⟩
      change G.map (fun q => f.app q) (G.germ a z) = _
      rw [G.map_germ, ← G.germ_res s]
      simp_rw [ha]
  · rintro ⟨x,rfl⟩
    have e : g.comp f = 0 := by
      ext q z
      exact (h q _).mpr ⟨z,rfl⟩
    change (g.sky.comp f.sky).app p x = 0
    rw [← sky_comp,e,sky_zero]; rfl

@[simp] lemma zero_d0 : (0 : A.Hom B).d0 = 0 := rfl

@[simp] lemma add_d0 (f g : A.Hom B) : (f+g).d0 = f.d0 + g.d0 := rfl

lemma d0_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) : Injective f.d0 :=
  fun _ _ e => funext fun p => h p (congrFun e p)

lemma d0_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) : Surjective f.d0 :=
  fun y => by
    choose x hx using fun p => h p (y p)
    exact ⟨x,funext hx⟩

lemma d0_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) :
    Exact f.d0 g.d0 := by
  intro y
  constructor
  · intro e
    choose x hx using fun p => (h p _).mp (congrFun e p)
    exact ⟨x,funext hx⟩
  · rintro ⟨x,rfl⟩
    exact funext fun p => (h p _).mpr ⟨x p,rfl⟩

@[simp] lemma zero_d1 : (0 : A.Hom B).d1 = 0 := by
  unfold d1; rw [sky_zero,zero_d0]

@[simp] lemma add_d1 (f g : A.Hom B) : (f+g).d1 = f.d1 + g.d1 := by
  unfold d1; rw [sky_add,add_d0]

lemma d1_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) : Injective f.d1 :=
  f.sky.d0_injective (f.sky_injective h)

lemma d1_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) : Surjective f.d1 :=
  f.sky.d0_surjective (f.sky_surjective h)

lemma d1_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) :
    Exact f.d1 g.d1 := f.sky.d0_exact g.sky (f.sky_exact g h)

@[simp] lemma zero_d2 : (0 : A.Hom B).d2 = 0 := by
  unfold d2; rw [sky_zero,zero_d1]

@[simp] lemma add_d2 (f g : A.Hom B) : (f+g).d2 = f.d2 + g.d2 := by
  unfold d2; rw [sky_add,add_d1]

lemma d2_injective (f : A.Hom B) (h : ∀ p, Injective (f.app p)) : Injective f.d2 :=
  f.sky.d1_injective (f.sky_injective h)

lemma d2_surjective (f : A.Hom B) (h : ∀ p, Surjective (f.app p)) : Surjective f.d2 :=
  f.sky.d1_surjective (f.sky_surjective h)

lemma d2_exact (f : A.Hom B) (g : B.Hom C) (h : ∀ p, Exact (f.app p) (g.app p)) :
    Exact f.d2 g.d2 := f.sky.d1_exact g.sky (f.sky_exact g h)

/-! ### Low connecting homomorphism, differential with positive sign -/

def Connecting (f : A.Hom B) (g : B.Hom C) (x : C.D0) (z : A.D1) : Prop :=
  ∃ y, g.d0 y = x ∧ f.d1 z = B.δ0 y

lemma exists_connecting (f : A.Hom B) (g : B.Hom C)
    (hs : ∀ p, Surjective (g.app p)) (he : ∀ p, Exact (f.app p) (g.app p))
    (x) (hx : C.sheets.Global x) :
    ∃ z, Connecting f g x z := by
  obtain ⟨y,rfl⟩ := g.d0_surjective hs x
  obtain ⟨z,hz⟩ := (d1_exact f g he (B.δ0 y)).mp (by
    rw [← g.δ0_d0, C.δ0_zero_iff]; exact hx)
  exact ⟨z,y,rfl,hz⟩

namespace Connecting
variable {f : A.Hom B} {g : B.Hom C} {x : C.D0} {z z' : A.D1}

lemma cycle (h : Connecting f g x z) (hi : ∀ p, Injective (f.app p)) :
    A.δ1 z = 0 := by
  obtain ⟨y,_,e⟩ := h
  apply f.d2_injective hi
  rw [map_zero, ← f.δ1_d1, e, δ1_δ0]

lemma unique_mod (h : Connecting f g x z) (h' : Connecting f g x z')
    (hi : ∀ p, Injective (f.app p)) (he : ∀ p, Exact (f.app p) (g.app p)) :
    ∃ u, A.δ0 u = z - z' := by
  obtain ⟨y,hy,ey⟩ := h
  obtain ⟨v,hv,ev⟩ := h'
  obtain ⟨u,hu⟩ := (d0_exact f g he (y-v)).mp (by rw [map_sub,hy,hv,sub_self])
  exact ⟨u,f.d1_injective hi (by rw [← f.δ0_d0,hu,map_sub,map_sub,ey,ev])⟩

lemma map (h : Connecting f g x z)
    {A' : AbSh T} {B' : AbSh T} {C' : AbSh T}
    {f' : A'.Hom B'} {g' : B'.Hom C'}
    (a : A.Arrow A') (b : B.Arrow B') (c : C.Arrow C')
    (hf : f'.arrow.comp a = b.comp f.arrow)
    (hg : g'.arrow.comp b = c.comp g.arrow) :
    Connecting f' g' (c.d0 x) (a.d1 z) := by
  obtain ⟨y,rfl,e⟩ := h
  refine ⟨b.d0 y, ?_, ?_⟩
  · rw [← arrow_d0, ← Arrow.comp_d0, hg]
    rfl
  · rw [← arrow_d1, ← Arrow.comp_d1, hf, Arrow.comp_d1, arrow_d1, e, b.δ0_d0]

end Connecting
end Hom

/-! ## Subgroups and kernels -/

abbrev Subgroups (A : AbSh S) := ∀ p, AddSubgroup (A.stalk p)
abbrev IsOpenSub (A : AbSh S) (P : A.Subgroups) := A.sheets.Open (fun p x => x ∈ P p)

@[implicit_reducible]
def sub (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) : AbSh S where
  stalk p := .of (P p)
  sheets := h.sub
  additive := {
    zero := A.additive.zero
    add := fun _ _ _ hs ht => A.additive.add hs ht
    neg := fun _ _ hs => A.additive.neg hs
  }

def subtype (A : AbSh S) (P : A.Subgroups) (h : A.IsOpenSub P) :
    (A.sub P h).Hom A :=
  ⟨fun p => (P p).subtype, h.map_val⟩

lemma sub_good {A : AbSh S} (P : A.Subgroups) (h : A.IsOpenSub P)
    {U : S.Obj} (s : S.Fam (fun p => P p) U) :
    (A.sub P h).sheets.Good s ↔ A.sheets.Good (fun p x => s p x) := Iff.rfl

namespace Arrow

variable {A : AbSh T} {B : AbSh S}

@[implicit_reducible]
def liftSub (f : A.Arrow B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Arrow (B.sub Q h) :=
  ⟨f.base, fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

@[implicit_reducible]
def restrict (f : A.Arrow B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P (f.base p), f.app p x ∈ Q p) :
    (A.sub P h).Arrow (B.sub Q k) where
  base := f.base
  app p := ((f.app p).comp (P _).subtype).codRestrict (Q p) (fun x => hf p _ x.2)
  map := f.map.comp (f.base.pull_map (A.subtype P h).map)

end Arrow

namespace Hom

variable {A : AbSh S} {B : AbSh S}

def liftSub (f : A.Hom B) {Q : B.Subgroups} (h : B.IsOpenSub Q)
    (hf : ∀ p x, f.app p x ∈ Q p) :
    A.Hom (B.sub Q h) :=
  ⟨fun p => (f.app p).codRestrict (Q p) (hf p), f.map⟩

def restrict (f : A.Hom B) {P : A.Subgroups} {Q : B.Subgroups}
    (h : A.IsOpenSub P) (k : B.IsOpenSub Q)
    (hf : ∀ p, ∀ x ∈ P p, f.app p x ∈ Q p) :
    (A.sub P h).Hom (B.sub Q k) :=
  (f.comp (A.subtype P h)).liftSub k fun p x => hf p _ x.2

lemma kernel_open (f : A.Hom B) :
    A.IsOpenSub (fun p => (f.app p).ker) :=
  f.map.open_equal (0 : A.Hom B).map

@[implicit_reducible]
def kernel (f : A.Hom B) : AbSh S :=
  A.sub _ f.kernel_open

def kernelι (f : A.Hom B) : f.kernel.Hom A :=
  A.subtype _ f.kernel_open

lemma kernelι_injective (f : A.Hom B) (p) : Injective (f.kernelι.app p) :=
  Subtype.val_injective

lemma kernelι_exact (f : A.Hom B) (p) : Exact (f.kernelι.app p) (f.app p) := by
  intro x
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩

@[simp] lemma comp_kernelι (f : A.Hom B) : f.comp f.kernelι = 0 := by
  ext p x
  exact x.2

end Hom
end AbSh
end OAI.NumberTheory.Transcendence
