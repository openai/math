module

public import OAI.NumberTheory.Transcendence.Geo.Topos.TowerMap
public import OAI.NumberTheory.Transcendence.Geo.Cx.Semi

/-!
# Semicosimplicial complexes of sheaves

Indexing convention as `Cx.Semi`. For `F : CxSh.Semi X`:
* `F.tot` for the alternating tower `F.tower`;
* `F.tower.stalk p` definitionally `(F.stalk p).tower`;
* `F.unpack U` bijective from sections to `(F.sec U).tot`.
Arrow and Hom compatibility with all of these.

The tower underlying sections is only propositionally equal, since
alternating sums through `onSection` are only propositionally equal.
Prefer sticking to `F.sec U` rather than crossing back and forth
(kernel checking may be expensive even where defeq).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

structure Semi (X : ℕ → CxSh S) where
  face {n} (i : Fin (n+2)) : (X n).Hom (X (n+1))
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j)

namespace Semi

open Cx.Semi (alt)
variable {X : ℕ → CxSh S} (F : Semi X)

@[implicit_reducible]
def stalk (p : S.pt) : Cx.Semi (fun n => (X n).stalk p) where
  face i := (F.face i).app p
  face_face h := congrArg (fun f => f.app p) (F.face_face h)

@[implicit_reducible]
def sec (U : Sh S) : Cx.Semi (fun n => (X n).sectionCx U) where
  face i := (F.face i).onSection U
  face_face h := congrArg (fun f => f.onSection U) (F.face_face h)

def eval (U : Sh S) (p : S.pt) (x : U p) : (F.sec U).Hom (F.stalk p) where
  app n := (X n).sectionEval U p x
  comm _ := rfl

def res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (F.sec U).Hom (F.sec V) where
  app n := (X n).res k
  comm _ := rfl

lemma alt_app (p : S.pt) (n : ℕ) :
    (alt F.face).app p = (F.stalk p).tower.d n :=
  Cx.Semi.map_alt (Hom.appAdd p) F.face

@[implicit_reducible]
def tower : Tower X where
  d n := {
    app p := (F.stalk p).tower.d n
    map i := by
      simp only [← F.alt_app]
      exact (alt F.face).map i }
  d_d n := Hom.ext fun p => (F.stalk p).tower.d_d n

lemma tower_d (n : ℕ) : F.tower.d n = alt F.face :=
  Hom.ext fun p => (F.alt_app p n).symm

lemma tower_stalk (p : S.pt) : F.tower.stalk p = (F.stalk p).tower := rfl

lemma tower_sec (U : Sh S) : F.tower.sec U = (F.sec U).tower := by
  have ext {Y : ℕ → Cx} (G H : Cx.Tower Y) (h : G.d = H.d) : G = H := by
    cases G; cases H; congr
  refine ext _ _ (funext fun n => ?_)
  change (F.tower.d n).onSection U = _
  rw [tower_d]
  exact Cx.Semi.map_alt (Hom.onSectionAdd U) F.face

abbrev tot := F.tower.tot

abbrev proj (p : S.pt) : F.tot.stalk p ⟶ₖ (F.stalk p).tot := F.tower.proj p

abbrev π : F.tot.Hom (X 0) := F.tower.π

def unpack (U : Sh S) : F.tot.sectionCx U ⟶ₖ (F.sec U).tot where
  f i := (F.tower.unpack U).f i
  comm h x := by
    unfold Cx.Semi.tot
    rw [← F.tower_sec U]
    exact (F.tower.unpack U).comm h x

lemma unpack_bijective (U : Sh S) (i : ℤ) : Function.Bijective ((F.unpack U).f i) :=
  F.tower.unpack_bijective U i

lemma eval_unpack (U : Sh S) (p : S.pt) (x : U p) :
    (F.eval U p x).tot.comp (F.unpack U) =
      (F.proj p).comp (F.tot.sectionEval U p x) := rfl

lemma unpack_res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (F.unpack V).comp (F.tot.res k) = (F.res k).tot.comp (F.unpack U) := rfl

lemma π_section (U : Sh S) :
    F.π.onSection U = (F.sec U).tower.π.comp (F.unpack U) :=
  Cx.Hom.ext fun _ s => section_ext fun p x =>
    Cx.Hom.congr_f (Cx.Tower.π_tot (F.eval U p x).tower) ((F.unpack U).f _ s)

def pack (U : Sh S) : (F.sec U).tot ⟶ₖ F.tot.sectionCx U where
  f i := (F.tower.pack U).f i
  comm := by
    unfold Cx.Semi.tot
    rw [← F.tower_sec U]
    exact (F.tower.pack U).comm

section
variable {U : Sh S} {i : ℤ}

@[simp] lemma unpack_pack (s : (F.sec U).tot.E i) :
    (F.unpack U).f i ((F.pack U).f i s) = s :=
  F.tower.unpack_pack s

@[simp] lemma pack_unpack (s : (F.tot.sectionCx U).E i) :
    (F.pack U).f i ((F.unpack U).f i s) = s :=
  F.tower.pack_unpack s

end

class IsLinear (K : Type*) [Ring K] [∀ n, (X n).Scalar K] : Prop where
  linear {n} (i : Fin (n+2)) : (F.face i).Linear K

section
variable [∀ n, (X n).Scalar K] [F.IsLinear K]

lemma linear_face {n} (i : Fin (n+2)) : (F.face i).Linear K :=
  IsLinear.linear i

instance (p : S.pt) : (F.stalk p).IsLinear K where
  linear i := F.linear_face i p

instance (U : Sh S) : (F.sec U).IsLinear K where
  linear i := (F.linear_face i).onSection U

instance : F.tower.IsLinear K where
  linear n p := (F.stalk p).tower.linear_d n

lemma linear_unpack (U : Sh S) : (F.unpack U).Linear K :=
  fun _ _ _ => F.tower.linear_unpack (K := K) U ..

lemma linear_pack (U : Sh S) : (F.pack U).Linear K :=
  fun _ _ _ => F.tower.linear_pack (K := K) U ..

end

lemma eval_ext {U : Sh S} {i : ℤ} {s t : (F.sec U).tot.E i}
    (h : ∀ p x, (F.eval U p x).tot.f i s = (F.eval U p x).tot.f i t) :
    s = t :=
  Cx.Tower.tot_ext fun n => section_ext fun p x =>
    congrArg (Cx.Tower.eval n) (h p x)

/-! ### Maps -/

section
variable {Y : ℕ → CxSh T} {Z : ℕ → CxSh R}
variable {F} {G : Semi Y} {J : Semi Z}

structure Arrow (F : Semi X) (G : Semi Y) where
  base : Geom T S
  stalk (p : T.pt) : (F.stalk (base p)).Hom (G.stalk p)
  map (n : ℕ) (i : ℤ) :
    (base.pullSheets ((X n).sheets i)).Map ((Y n).sheets i)
      (fun p => ((stalk p).app n).f i)

namespace Arrow

@[implicit_reducible]
def tower (f : Arrow F G) : F.tower.Arrow G.tower where
  base := f.base
  stalk p := (f.stalk p).tower
  map := f.map

@[implicit_reducible]
def app (f : Arrow F G) (n : ℕ) : (X n).Arrow (Y n) where
  base := f.base
  app p := (f.stalk p).app n
  map := f.map n

lemma tower_app (f : Arrow F G) (n : ℕ) :
    f.tower.app n = f.app n := rfl

lemma comm (f : Arrow F G) {n} (i : Fin (n+2)) :
    (G.face i).arrow.comp (f.app n) = (f.app (n+1)).comp (F.face i).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm)
    fun p => heq_of_eq ((f.stalk p).comm i)

lemma ext {f g : Arrow F G} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  obtain rfl : b = b' := congrArg CxSh.Arrow.base (h 0)
  obtain rfl : f = g := funext fun p => Cx.Semi.Hom.ext fun n =>
    eq_of_heq (CxSh.Arrow.congr_heq_app (h n) p)
  rfl

@[implicit_reducible]
def id (F : Semi X) : Arrow F F where
  base := .id _
  stalk _ := .id _
  map n := (CxSh.Arrow.id (X n)).map

@[implicit_reducible]
def comp (g : Arrow G J) (f : Arrow F G) : Arrow F J where
  base := f.base.comp g.base
  stalk p := (g.stalk p).comp (f.stalk _)
  map n := ((g.app n).comp (f.app n)).map

lemma app_id (n : ℕ) : (id F).app n = .id _ := rfl

lemma app_comp (g : Arrow G J) (f : Arrow F G) (n : ℕ) :
    (g.comp f).app n = (g.app n).comp (f.app n) := rfl

lemma tower_id : (id F).tower = .id _ := rfl

lemma tower_comp (g : Arrow G J) (f : Arrow F G) :
    (g.comp f).tower = g.tower.comp f.tower := rfl

abbrev tot (f : Arrow F G) : F.tot.Arrow G.tot := f.tower.tot

lemma tot_id : (id F).tot = .id _ := Tower.Arrow.tot_id

lemma tot_comp (g : Arrow G J) (f : Arrow F G) :
    (g.comp f).tot = g.tot.comp f.tot :=
  g.tower.tot_comp f.tower

lemma semilinear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar L] [G.IsLinear L] {σ : K →+* L}
    (f : Arrow F G) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.tower.semilinear_tot h

lemma linear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar K] [G.IsLinear K]
    (f : Arrow F G) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.tower.linear_tot h

lemma proj_tot (f : Arrow F G) (p : T.pt) :
    (G.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (F.proj (f.base p)) :=
  f.tower.proj_tot p

variable {U : Sh S} {V : Sh T}

def sec (f : Arrow F G) (k : Sh.Piece f.base U V) :
    (F.sec U).Hom (G.sec V) where
  app n := (f.app n).onSection k
  comm i := Cx.Hom.ext fun _ _ => section_ext fun p _ =>
    Cx.Hom.congr_f ((f.stalk p).comm i) _

lemma unpack_tot (f : Arrow F G) (k : Sh.Piece f.base U V) :
    (G.unpack V).comp (f.tot.onSection k) = (f.sec k).tot.comp (F.unpack U) :=
  Cx.Hom.ext fun i s => G.eval_ext fun p x =>
    Cx.Hom.congr_f (f.proj_tot p)
      ((F.tot.sectionEval U _ (k.app p x)).f i s)

end Arrow
end

section
variable {Y : ℕ → CxSh S} {Z : ℕ → CxSh S}
variable {F} {G : Semi Y} {J : Semi Z}

structure Hom (F : Semi X) (G : Semi Y) where
  app (n : ℕ) : (X n).Hom (Y n)
  comm {n} (i : Fin (n+2)) :
    (G.face i).comp (app n) = (app (n+1)).comp (F.face i)

namespace Hom

lemma ext {f g : Hom F G} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  obtain rfl : f = g := funext h
  rfl

def stalk (f : Hom F G) (p : S.pt) :
    (F.stalk p).Hom (G.stalk p) where
  app n := (f.app n).app p
  comm i := congrArg (fun g => g.app p) (f.comm i)

@[implicit_reducible]
def arrow (f : Hom F G) : Arrow F G where
  base := .id _
  stalk := f.stalk
  map n := (f.app n).arrow.map

lemma app_arrow (f : Hom F G) (n : ℕ) :
    f.arrow.app n = (f.app n).arrow := rfl

def tower (f : Hom F G) : F.tower.Hom G.tower where
  app := f.app
  comm n := CxSh.Hom.ext fun p => (f.stalk p).tower.comm n

lemma arrow_tower (f : Hom F G) :
    f.tower.arrow = f.arrow.tower := rfl

abbrev tot (f : Hom F G) : F.tot.Hom G.tot := f.tower.tot

lemma arrow_tot (f : Hom F G) : f.tot.arrow = f.arrow.tot := rfl

def sec (f : Hom F G) (U : Sh S) : (F.sec U).Hom (G.sec U) where
  app n := (f.app n).onSection U
  comm i := congrArg (fun g => g.onSection U) (f.comm i)

lemma proj_tot (f : Hom F G) (p : S.pt) :
    (G.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (F.proj p) :=
  f.tower.proj_tot p

lemma unpack_tot (f : Hom F G) (U : Sh S) :
    (G.unpack U).comp (f.tot.onSection U) = (f.sec U).tot.comp (F.unpack U) :=
  f.arrow.unpack_tot (.id U)

def id (F : Semi X) : Hom F F where
  app _ := .id _
  comm _ := rfl

def comp (g : Hom G J) (f : Hom F G) : Hom F J where
  app n := (g.app n).comp (f.app n)
  comm i := by
    rw [← CxSh.Hom.comp_assoc, g.comm, CxSh.Hom.comp_assoc, f.comm]
    rfl

lemma tot_id : (id F).tot = .id _ := Tower.Hom.tot_id

lemma tot_comp (g : Hom G J) (f : Hom F G) :
    (g.comp f).tot = g.tot.comp f.tot :=
  g.tower.tot_comp f.tower

instance : Zero (Hom F G) where
  zero := ⟨fun _ => 0, fun _ => by rw [CxSh.Hom.comp_zero, CxSh.Hom.zero_comp]⟩

instance : Add (Hom F G) where
  add f g := ⟨fun n => f.app n + g.app n, fun _ => by
    rw [CxSh.Hom.comp_add, CxSh.Hom.add_comp, f.comm, g.comm]⟩

lemma tot_zero : (0 : Hom F G).tot = 0 := Tower.Hom.tot_zero

lemma tot_add (f g : Hom F G) : (f + g).tot = f.tot + g.tot :=
  Tower.Hom.tot_add f.tower g.tower

lemma semilinear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar L] [G.IsLinear L] {σ : K →+* L}
    (f : Hom F G) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.tower.semilinear_tot h

lemma linear_tot [∀ n, (X n).Scalar K] [F.IsLinear K]
    [∀ n, (Y n).Scalar K] [G.IsLinear K]
    (f : Hom F G) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.tower.linear_tot h

end Hom
end

/-! ### Augmentations -/

variable {A : CxSh S}

def IsAug (a : A.Hom (X 0)) : Prop := (F.face 0).comp a = (F.face 1).comp a

lemma IsAug.stalk {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) (p : S.pt) :
    (F.stalk p).IsAug (a.app p) :=
  congrArg (fun f : A.Hom (X 1) => f.app p) h

lemma IsAug.sec {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) (U : Sh S) :
    (F.sec U).IsAug (a.onSection U) :=
  congrArg (fun f : A.Hom (X 1) => f.onSection U) h

lemma IsAug.w {F : Semi X} {a : A.Hom (X 0)} (h : F.IsAug a) : (F.tower.d 0).comp a = 0 :=
  CxSh.Hom.ext fun p => (h.stalk p).w

abbrev aug (a : A.Hom (X 0)) (ha : F.IsAug a) : A.Hom F.tot :=
  F.tower.aug a ha.w

variable {F} {a : A.Hom (X 0)}

lemma proj_aug (ha : F.IsAug a) (p : S.pt) :
    (F.proj p).comp ((F.aug a ha).app p) =
      (F.stalk p).aug (a.app p) (ha.stalk p) :=
  F.tower.proj_aug ..

lemma unpack_aug (ha : F.IsAug a) (U : Sh S) :
    (F.unpack U).comp ((F.aug a ha).onSection U) =
      (F.sec U).aug (a.onSection U) (ha.sec U) := by
  refine Cx.Hom.ext fun i s => F.eval_ext fun p x => ?_
  change ((F.proj p).comp ((F.aug a ha).app p)).f i ((A.sectionEval U p x).f i s) = _
  rw [proj_aug]
  exact Cx.Hom.congr_f (Cx.Semi.map_aug (F.eval U p x)
    (ha.sec U) (ha.stalk p) (A.sectionEval U p x) rfl) s

lemma linear_aug [A.Scalar K] [∀ n, (X n).Scalar K] [F.IsLinear K]
    (ha : F.IsAug a) (hl : a.Linear K) : (F.aug a ha).Linear K :=
  F.tower.linear_aug _ _ hl

lemma Arrow.map_aug {B : CxSh T} {Y : ℕ → CxSh T} {G : Semi Y}
    (f : Arrow F G) {b : B.Hom (Y 0)} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A.Arrow B) (h : b.arrow.comp g = (f.app 0).comp a.arrow) :
    (G.aug b hb).arrow.comp g = f.tot.comp (F.aug a ha).arrow :=
  Tower.Arrow.map_aug _ _ _ _ _ f.tower _ h

lemma Hom.map_aug {B : CxSh S} {Y : ℕ → CxSh S} {G : Semi Y}
    (f : Hom F G) {b : B.Hom (Y 0)} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A.Hom B) (h : b.comp g = (f.app 0).comp a) :
    (G.aug b hb).comp g = f.tot.comp (F.aug a ha) :=
  Tower.Hom.map_aug _ _ _ _ _ f.tower _ h

end Semi
end OAI.NumberTheory.Transcendence.CxSh
