module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Tower

/-!
# Maps on product totalization

`CxSh.Tower.Arrow`: map of towers over a change of site.
`CxSh.Tower.Hom`: ordinary map of towers.
Both have functorial `tot`, compatible with stalk/section towers,
and with the projection π to column 0 and the augmentation aug.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

lemma Arrow.congr_heq_app {S : Site} {R : Site} {A : CxSh S} {B : CxSh R}
    {f g : A.Arrow B} (h : f = g) (p : R.pt) : HEq (f.app p) (g.app p) := by rw [h]

namespace Hom

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}

@[simp] lemma comp_zero (g : B.Hom C) : g.comp (0 : A.Hom B) = 0 :=
  ext fun p => Cx.Hom.ext fun i _ => map_zero ((g.app p).f i)

@[simp] lemma zero_comp (f : A.Hom B) : (0 : B.Hom C).comp f = 0 := rfl

lemma comp_add (g : B.Hom C) (f f' : A.Hom B) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext fun p => Cx.Hom.ext fun i _ => map_add ((g.app p).f i) _ _

lemma add_comp (g g' : B.Hom C) (f : A.Hom B) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

def compAdd : B.Hom C →+ A.Hom B →+ A.Hom C where
  toFun g := ⟨⟨g.comp, comp_zero g⟩, comp_add g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def appAdd (p : S.pt) : A.Hom B →+ (A.stalk p ⟶ₖ B.stalk p) where
  toFun f := f.app p
  map_zero' := rfl
  map_add' _ _ := rfl

def onSectionAdd (U : Sh S) : A.Hom B →+ (A.sectionCx U ⟶ₖ B.sectionCx U) where
  toFun f := f.onSection U
  map_zero' := rfl
  map_add' _ _ := rfl

end Hom
namespace Tower

open CategoryTheory

variable {S : Site} {R : Site} {Q : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {X : ℕ → CxSh S} {T : Tower X}

section
variable {Y : ℕ → CxSh R} {Z : ℕ → CxSh Q} {U : Tower Y} {V : Tower Z}

structure Arrow (T : Tower X) (U : Tower Y) where
  base : Geom R S
  stalk (p : R.pt) : (T.stalk (base p)).Hom (U.stalk p)
  map (n : ℕ) (i : ℤ) :
    (base.pullSheets ((X n).sheets i)).Map ((Y n).sheets i)
      (fun p => ((stalk p).app n).f i)

namespace Arrow

@[implicit_reducible]
def app (f : Arrow T U) (n : ℕ) : (X n).Arrow (Y n) where
  base := f.base
  app p := (f.stalk p).app n
  map := f.map n

lemma comm (f : Arrow T U) (n : ℕ) :
    (U.d n).arrow.comp (f.app n) = (f.app (n+1)).comp (T.d n).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm)
    fun p => heq_of_eq ((f.stalk p).comm n)

lemma ext {f g : Arrow T U} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  obtain rfl : b = b' := congrArg CxSh.Arrow.base (h 0)
  obtain rfl : f = g := funext fun p => Cx.Tower.Hom.ext fun n =>
    eq_of_heq (CxSh.Arrow.congr_heq_app (h n) p)
  rfl

@[implicit_reducible]
def id (T : Tower X) : Arrow T T where
  base := .id _
  stalk _ := .id _
  map n := (CxSh.Arrow.id (X n)).map

@[implicit_reducible]
def comp (g : Arrow U V) (f : Arrow T U) : Arrow T V where
  base := f.base.comp g.base
  stalk p := (g.stalk p).comp (f.stalk _)
  map n := ((g.app n).comp (f.app n)).map

lemma app_id (n : ℕ) : (id T).app n = .id _ := rfl

lemma app_comp (g : Arrow U V) (f : Arrow T U) (n : ℕ) :
    (g.comp f).app n = (g.app n).comp (f.app n) := rfl

lemma id_comp (f : Arrow T U) : (id U).comp f = f := ext fun n => by
  simp [app_comp, app_id]
lemma comp_id (f : Arrow T U) : f.comp (id T) = f := ext fun n => by
  simp [app_comp, app_id]

def sec (f : Arrow T U) {A : Sh S} {B : Sh R} (k : Sh.Piece f.base A B) :
    (T.sec A).Hom (U.sec B) where
  app n := (f.app n).onSection k
  comm n := Cx.Hom.ext fun _ _ => section_ext fun p _ =>
    Cx.Hom.congr_f ((f.stalk p).comm n) _

lemma eval_sec (f : Arrow T U) {A : Sh S} {B : Sh R} (k : Sh.Piece f.base A B)
    (p : R.pt) (x : B p) :
    (U.eval B p x).comp (f.sec k) =
      (f.stalk p).comp (T.eval A _ (k.app p x)) := rfl

@[implicit_reducible]
def tot (f : Arrow T U) : T.tot.Arrow U.tot :=
  .ofHom f.base (U.liftHom
    (fun p => (f.stalk p).tot.comp (T.proj (f.base p)))
    (fun i n => (f.map n _).comp (f.base.pull_map (T.component i n).map)))

lemma tot_base (f : Arrow T U) : f.tot.base = f.base := rfl

lemma proj_tot (f : Arrow T U) (p : R.pt) :
    (U.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (T.proj (f.base p)) :=
  U.proj_liftHom ..

lemma unpack_tot (f : Arrow T U) {A : Sh S} {B : Sh R} (k : Sh.Piece f.base A B) :
    (U.unpack B).comp (f.tot.onSection k) = (f.sec k).tot.comp (T.unpack A) :=
  Cx.Hom.ext fun i s => U.eval_ext fun p x =>
    Cx.Hom.congr_f (f.proj_tot p)
      ((T.tot.sectionEval A _ (k.app p x)).f i s)

lemma tot_id : (id T).tot = .id _ :=
  T.arrow_ext rfl fun p => heq_of_eq ((id T).proj_tot p)

lemma tot_comp (g : Arrow U V) (f : Arrow T U) :
    (g.comp f).tot = g.tot.comp f.tot := by
  refine V.arrow_ext rfl fun p => heq_of_eq ?_
  erw [CxSh.Arrow.comp_app, ← Cx.Hom.comp_assoc, proj_tot, proj_tot,
    Cx.Hom.comp_assoc, proj_tot]
  rfl

lemma semilinear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar L] [U.IsLinear L] {σ : K →+* L}
    (f : Arrow T U) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  U.semilinear_arrow_of_proj fun p => by
    rw [proj_tot]
    have hp : (f.stalk p).Semilinear σ := fun n => h n p
    exact hp.tot.comp (T.linear_proj _).semi

lemma linear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar K] [U.IsLinear K]
    (f : Arrow T U) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.semilinear_tot (fun n => (h n).semi)

end Arrow
end

section
variable {Y : ℕ → CxSh S} {Z : ℕ → CxSh S} {U : Tower Y} {V : Tower Z}

structure Hom (T : Tower X) (U : Tower Y) where
  app (n : ℕ) : (X n).Hom (Y n)
  comm (n : ℕ) : (U.d n).comp (app n) = (app (n+1)).comp (T.d n)

namespace Hom

lemma ext {f g : Hom T U} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  obtain rfl : f = g := funext h
  rfl

def stalk (f : Hom T U) (p : S.pt) : (T.stalk p).Hom (U.stalk p) where
  app n := (f.app n).app p
  comm n := congrArg (fun g => g.app p) (f.comm n)

@[implicit_reducible]
def arrow (f : Hom T U) : Arrow T U where
  base := .id _
  stalk := f.stalk
  map n := (f.app n).arrow.map

lemma app_arrow (f : Hom T U) (n : ℕ) : f.arrow.app n = (f.app n).arrow := rfl

def sec (f : Hom T U) (A : Sh S) : (T.sec A).Hom (U.sec A) where
  app n := (f.app n).onSection A
  comm n := congrArg (fun g => g.onSection A) (f.comm n)

def tot (f : Hom T U) : T.tot.Hom U.tot :=
  f.arrow.tot.vertical rfl

lemma arrow_tot (f : Hom T U) : f.tot.arrow = f.arrow.tot := rfl

lemma proj_tot (f : Hom T U) (p : S.pt) :
    (U.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (T.proj p) :=
  f.arrow.proj_tot p

lemma proj_tot_f (f : Hom T U) (p : S.pt) (i x) :
    (U.proj p).f i ((f.tot.app p).f i x) =
      (f.stalk p).tot.f i ((T.proj p).f i x) :=
  Cx.Hom.congr_f (f.proj_tot p) x

lemma unpack_tot (f : Hom T U) (A : Sh S) :
    (U.unpack A).comp (f.tot.onSection A) = (f.sec A).tot.comp (T.unpack A) :=
  f.arrow.unpack_tot (.id A)

def id (T : Tower X) : Hom T T where
  app _ := .id _
  comm _ := rfl

def comp (g : Hom U V) (f : Hom T U) : Hom T V where
  app n := (g.app n).comp (f.app n)
  comm n := by
    rw [← CxSh.Hom.comp_assoc, g.comm, CxSh.Hom.comp_assoc, f.comm]
    rfl

lemma arrow_id : (id T).arrow = .id _ := rfl

lemma arrow_comp (g : Hom U V) (f : Hom T U) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext fun _ => CxSh.Hom.comp_arrow _ _

lemma tot_id : (id T).tot = .id _ :=
  CxSh.Hom.arrow_injective Arrow.tot_id

lemma tot_comp (g : Hom U V) (f : Hom T U) :
    (g.comp f).tot = g.tot.comp f.tot := by
  apply CxSh.Hom.arrow_injective
  rw [arrow_tot, arrow_comp, Arrow.tot_comp, CxSh.Hom.comp_arrow]
  rfl

instance : Zero (Hom T U) where
  zero := ⟨fun _ => 0, by simp⟩

instance : Add (Hom T U) where
  add f g := ⟨fun i => f.app i + g.app i, fun i =>
    (map_add (CxSh.Hom.compAdd (A := X i) (U.d i)) _ _).trans (by
      change ((U.d i).comp (f.app i)) + ((U.d i).comp (g.app i)) = _
      rw [f.comm, g.comm]
      rfl)⟩

instance : Neg (Hom T U) where
  neg f := ⟨fun i => -f.app i, fun i =>
    (map_neg (CxSh.Hom.compAdd (A := X i) (U.d i)) _).trans (by
      change -((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

instance : Sub (Hom T U) where
  sub f g := ⟨fun i => f.app i - g.app i, fun i =>
    (map_sub (CxSh.Hom.compAdd (A := X i) (U.d i)) _ _).trans (by
      change ((U.d i).comp (f.app i)) - ((U.d i).comp (g.app i)) = _
      rw [f.comm, g.comm]
      rfl)⟩

instance : SMul ℕ (Hom T U) where
  smul z f := ⟨fun i => z • f.app i, fun i =>
    (map_nsmul (CxSh.Hom.compAdd (A := X i) (U.d i)) z _).trans (by
      change z • ((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

instance : SMul ℤ (Hom T U) where
  smul z f := ⟨fun i => z • f.app i, fun i =>
    (map_zsmul (CxSh.Hom.compAdd (A := X i) (U.d i)) z _).trans (by
      change z • ((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

lemma app_injective : Function.Injective (app : Hom T U → _) :=
  fun _ _ h => ext (congrFun h)

instance : AddCommGroup (Hom T U) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma app_zero (n : ℕ) : (0 : Hom T U).app n = 0 := rfl
lemma app_add (f g : Hom T U) (n : ℕ) : (f+g).app n = f.app n + g.app n := rfl

lemma tot_zero : (0 : Hom T U).tot = 0 := by
  refine U.hom_ext_apply fun p i x => ?_
  rw [proj_tot_f]
  exact (map_zero ((U.proj p).f i)).symm

lemma tot_add (f g : Hom T U) : (f + g).tot = f.tot + g.tot := by
  refine U.hom_ext_apply fun p i x => ?_
  rw [proj_tot_f]
  change _ = (U.proj p).f i ((f.tot.app p).f i x + (g.tot.app p).f i x)
  rw [map_add, proj_tot_f, proj_tot_f]
  rfl

def totAdd : Hom T U →+ T.tot.Hom U.tot where
  toFun := tot
  map_zero' := tot_zero
  map_add' := tot_add

lemma semilinear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar L] [U.IsLinear L] {σ : K →+* L}
    (f : Hom T U) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.arrow.semilinear_tot h

lemma linear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar K] [U.IsLinear K]
    (f : Hom T U) (h : ∀ n, (f.app n).Linear K) :
    f.tot.Linear K := f.arrow.linear_tot h

end Hom
end

end Tower

lemma map_reindex {S : Site} (A : CxSh S) {i j : ℤ} (h : i=j) :
    (A.sheets i).Map (A.sheets j) (fun p => (A.stalk p).reindex h) := by
  subst j
  exact .id _

namespace Tower

variable {S : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {X : ℕ → CxSh S} {Y : ℕ → CxSh R} (T : Tower X) {U : Tower Y}
open Cx.Tower (vdeg)
open scoped Cx.Tower

/-! ### Projection and augmentation -/

def π : T.tot.Hom (X 0) where
  app p := (T.stalk p).π.comp (T.proj p)
  map i := ((X 0).map_reindex (show vdeg i 0 = i by vomega)).comp (T.component i 0).map

lemma π_stalk (p : S.pt) : T.π.app p = (T.stalk p).π.comp (T.proj p) := rfl

lemma π_section (A : Sh S) :
    T.π.onSection A = (T.sec A).π.comp (T.unpack A) := by
  refine Cx.Hom.ext fun i s => section_ext fun p x => ?_
  exact Cx.Hom.congr_f (Cx.Tower.π_tot (T.eval A p x)) ((T.unpack A).f i s)

lemma linear_π [∀ n, (X n).Scalar K] [T.IsLinear K] :
    T.π.Linear K :=
  fun p => Cx.Tower.linear_π.comp (T.linear_proj p)

lemma Arrow.π_tot {T : Tower X} (f : Arrow T U) :
    U.π.arrow.comp f.tot = (f.app 0).comp T.π.arrow := by
  refine CxSh.Arrow.ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm)
    fun p => heq_of_eq ?_
  change ((U.stalk p).π.comp (U.proj p)).comp (f.tot.app p) =
    ((f.stalk p).app 0).comp ((T.stalk _).π.comp (T.proj _))
  rw [Cx.Hom.comp_assoc, f.proj_tot, ← Cx.Hom.comp_assoc, Cx.Tower.π_tot]
  rfl

lemma Hom.π_tot {T : Tower X} {Y : ℕ → CxSh S} {U : Tower Y} (f : Hom T U) :
    U.π.comp f.tot = (f.app 0).comp T.π := by
  apply CxSh.Hom.arrow_injective
  rw [CxSh.Hom.comp_arrow, CxSh.Hom.comp_arrow]
  exact f.arrow.π_tot

section
variable {A : CxSh S}
variable (a : A.Hom (X 0)) (w : (T.d 0).comp a = 0)

include w in
lemma stalk_aug_cond (p : S.pt) :
    ((T.stalk p).d 0).comp (a.app p) = 0 :=
  congrArg (fun f => f.app p) w

include w in
lemma sec_aug_cond (V : Sh S) :
    ((T.sec V).d 0).comp (a.onSection V) = 0 :=
  congrArg (fun f => f.onSection V) w

def aug : A.Hom T.tot :=
  T.liftHom (fun p => (T.stalk p).aug (a.app p) (T.stalk_aug_cond a w p))
    (by
      intro i n
      by_cases hn : n = 0
      · subst n
        simp only [Cx.Tower.aug_f_apply, Cx.Tower.eval_entry]
        exact ((X 0).map_reindex _).comp (a.map i)
      · simp only [Cx.Tower.aug_f_apply, Cx.Tower.eval_entry_ne hn]
        exact fun _ _ _ => Sheets.good_zero _ _)

lemma proj_aug (p : S.pt) :
    (T.proj p).comp ((T.aug a w).app p) =
      (T.stalk p).aug (a.app p) (T.stalk_aug_cond a w p) :=
  T.proj_liftHom ..

lemma unpack_aug (V : Sh S) :
    (T.unpack V).comp ((T.aug a w).onSection V) =
      (T.sec V).aug (a.onSection V) (T.sec_aug_cond a w V) := by
  refine Cx.Hom.ext fun i s => T.eval_ext fun p x => ?_
  change ((T.proj p).comp ((T.aug a w).app p)).f i ((A.sectionEval V p x).f i s) = _
  rw [T.proj_aug]
  exact Cx.Hom.congr_f (Cx.Tower.map_aug _ (T.sec_aug_cond a w V)
    _ (T.stalk_aug_cond a w p) (T.eval V p x) (A.sectionEval V p x) rfl) s

lemma π_aug : T.π.comp (T.aug a w) = a := by
  refine CxSh.Hom.ext fun p => ?_
  rw [CxSh.Hom.comp_app, π_stalk, Cx.Hom.comp_assoc, proj_aug, Cx.Tower.π_aug]

lemma semilinear_aug [A.Scalar K] [∀ n, (X n).Scalar L] [T.IsLinear L]
    {σ : K →+* L} (ha : a.Semilinear σ) :
    (T.aug a w).Semilinear σ :=
  T.semilinear_of_proj fun p => by
    rw [T.proj_aug]
    exact Cx.Tower.semilinear_aug _ _ (ha p)

lemma linear_aug [A.Scalar K] [∀ n, (X n).Scalar K] [T.IsLinear K]
    (ha : a.Linear K) :
    (T.aug a w).Linear K := T.semilinear_aug a w ha.semi

lemma Hom.map_aug {B : CxSh S} {Y : ℕ → CxSh S} {U : Tower Y}
    (b : B.Hom (Y 0)) (w' : (U.d 0).comp b = 0)
    (f : Hom T U) (g : A.Hom B) (h : b.comp g = (f.app 0).comp a) :
    (U.aug b w').comp g = f.tot.comp (T.aug a w) := by
  refine U.hom_ext fun p => ?_
  rw [CxSh.Hom.comp_app, CxSh.Hom.comp_app, ← Cx.Hom.comp_assoc, proj_aug,
    ← Cx.Hom.comp_assoc, f.proj_tot, Cx.Hom.comp_assoc, proj_aug]
  exact Cx.Tower.map_aug _ _ _ _ _ _ (congrArg (fun k => k.app p) h)

lemma Arrow.map_aug {B : CxSh R} (b : B.Hom (Y 0)) (w' : (U.d 0).comp b = 0)
    (f : Arrow T U) (g : A.Arrow B)
    (h : b.arrow.comp g = (f.app 0).comp a.arrow) :
    (U.aug b w').arrow.comp g = f.tot.comp (T.aug a w).arrow := by
  rcases g with ⟨c,g,hg⟩
  have e := congrArg CxSh.Arrow.base h
  change c.comp (.id _) = (Geom.id _).comp f.base at e
  rw [Geom.comp_id, Geom.id_comp] at e
  subst c
  refine U.arrow_ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm) fun p => heq_of_eq ?_
  change (U.proj p).comp (((U.aug b w').app p).comp (g p)) =
    (U.proj p).comp ((f.tot.app p).comp ((T.aug a w).app (f.base p)))
  erw [← Cx.Hom.comp_assoc, proj_aug, ← Cx.Hom.comp_assoc,
    f.proj_tot, Cx.Hom.comp_assoc, proj_aug]
  have ep : (b.app p).comp (g p) =
      ((f.stalk p).app 0).comp (a.app (f.base p)) :=
    eq_of_heq (CxSh.Arrow.congr_heq_app h p)
  exact Cx.Tower.map_aug _ _ _ _ _ _ ep

end
end Tower
end OAI.NumberTheory.Transcendence.CxSh
