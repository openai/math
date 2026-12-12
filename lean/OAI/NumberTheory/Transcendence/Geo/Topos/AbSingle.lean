module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow
public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear
public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops

/-!
# An abelian sheaf in a single degree

`A.single n` has stalk complexes `Cx.single n _` (subgroups).
This file also records scalar-compatibility lemmas for
`AbSh.Hom` and `AbSh.Arrow`.

* For arrows (varying site) and homs (same site),
  `.single` on morphisms, `.descSingle` and `.liftSingle`.
* `AbSh.single.val` and `mk` component maps,
  `toConst`/`fromConst` and `toPull`/`fromPull`
  (identity on stalks).
* `.constSingle` and `.descConstSingle` variants when mapping
  from constant single coefficients (e.g. periods).
* `AbSh.ShortExact`, `ShortExact.single`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K L M : Type*} [Ring K] [Ring L] [Ring M]
variable {σ : K →+* L} {τ : L →+* M} {n : ℤ}

namespace AbSh

namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

def Semilinear (u : A.Arrow B) (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = σ r • u.app p x

def Linear (u : A.Arrow B) (K : Type*) [Ring K]
    [A.Scalar K] [B.Scalar K] : Prop :=
  ∀ (p : S.pt) (r : K) x, u.app p (r • x) = r • u.app p x

lemma Semilinear.hom [A.Scalar K] [B.Scalar L] (hu : u.Semilinear σ) :
    u.hom.Semilinear σ := hu

lemma Linear.hom [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.hom.Linear K := hu

attribute [local implicit_reducible] Geom.comp

lemma Linear.semi [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.Semilinear (RingHom.id K) := hu

lemma Semilinear.comp [A.Scalar K] [B.Scalar L] [C.Scalar M] {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ := by
  intro p r x
  rw [comp_app, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hu, hv,
    RingHomCompTriple.comp_apply]

lemma Linear.comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K :=
  hv.semi.comp hu.semi

@[simp] lemma linear_id [A.Scalar K] : (id A).Linear K :=
  fun _ _ _ => rfl

end Arrow
namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {u : A.Hom B} {v : B.Hom C}

lemma Semilinear.arrow [A.Scalar K] [B.Scalar L] (hu : u.Semilinear σ) :
    u.arrow.Semilinear σ := hu

lemma Linear.arrow [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.arrow.Linear K := hu

lemma Linear.semi [A.Scalar K] [B.Scalar K] (hu : u.Linear K) :
    u.Semilinear (RingHom.id K) := hu

lemma Semilinear.comp [A.Scalar K] [B.Scalar L] [C.Scalar M] {ρ : K →+* M}
    [RingHomCompTriple σ τ ρ] (hv : v.Semilinear τ) (hu : u.Semilinear σ) :
    (v.comp u).Semilinear ρ := by
  intro p r x
  rw [comp_app, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hu, hv,
    RingHomCompTriple.comp_apply]

lemma Linear.comp [A.Scalar K] [B.Scalar K] [C.Scalar K]
    (hv : v.Linear K) (hu : u.Linear K) :
    (v.comp u).Linear K :=
  hv.semi.comp hu.semi

@[simp] lemma linear_id [A.Scalar K] : (id A).Linear K :=
  fun _ _ _ => rfl

end Hom

lemma open_supported (A : AbSh S) (P : Prop) :
    A.IsOpenSub (fun p => Cx.supported P (A.stalk p)) := by
  by_cases h : P
  · exact A.sheets.open_true.congr fun _ _ =>
      ⟨fun _ hn => (hn h).elim, fun _ => trivial⟩
  · exact (Hom.id A).kernel_open.congr fun _ _ =>
      ⟨fun e _ => e, fun e => e h⟩

@[implicit_reducible]
def single (n : ℤ) (A : AbSh S) : CxSh S where
  stalk p := Cx.single n (A.stalk p)
  sheets i := (A.sub _ (A.open_supported (i=n))).sheets
  additive i := (A.sub _ (A.open_supported (i=n))).additive
  d_map {_ j} _ _ _ _ := (A.sub _ (A.open_supported (j=n))).sheets.good_zero _

instance (n : ℤ) (A : AbSh S) [A.Scalar K] : (A.single n).Scalar K where
  scalar p := inferInstanceAs ((Cx.single n (A.stalk p)).Scalar K)
  map _ r _ _ hs := A.sheets.map_scalar r hs

namespace single

def val (n : ℤ) (A : AbSh S) (i : ℤ) : ((A.single n).term i).Hom A :=
  A.subtype _ (A.open_supported (i=n))

def mk (n : ℤ) (A : AbSh S) : A.Hom ((A.single n).term n) :=
  ⟨fun _ => Cx.single.mk n, fun _ _ hs => hs⟩

lemma val_app (n : ℤ) (A : AbSh S) (i : ℤ) (p) :
    (val n A i).app p = Cx.single.val := rfl

lemma mk_app (n : ℤ) (A : AbSh S) (p) :
    (mk n A).app p = Cx.single.mk n := rfl

@[simp] lemma val_mk (A : AbSh S) :
    (val n A n).comp (mk n A) = Hom.id _ := rfl

@[simp] lemma mk_val (A : AbSh S) :
    (mk n A).comp (val n A n) = Hom.id _ := rfl

@[simp] lemma linear_val (A : AbSh S) [A.Scalar K] (i) : (val n A i).Linear K :=
  fun _ _ _ => rfl

@[simp] lemma linear_mk (A : AbSh S) [A.Scalar K] : (mk n A).Linear K :=
  fun _ _ _ => rfl

end single

/-! ## Functoriality -/
namespace Arrow

variable {A : AbSh T} {B : AbSh S} {C : AbSh R}

@[implicit_reducible]
def single (n : ℤ) (u : A.Arrow B) :
    (A.single n).Arrow (B.single n) where
  base := u.base
  app p := Cx.single.map n (u.app p)
  map i := u.map.comp (u.base.pull_map (AbSh.single.val n A i).map)

lemma single_app (u : A.Arrow B) (p) :
    (u.single n).app p = Cx.single.map n (u.app p) := rfl

@[simp] lemma single_id : (id A).single n = CxSh.Arrow.id _ := rfl

lemma single_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).single n = (v.single n).comp (u.single n) := rfl

lemma semilinear_single_iff [A.Scalar K] [B.Scalar L] (u : A.Arrow B) :
    (u.single n).Semilinear σ ↔ u.Semilinear σ := by
  constructor
  · intro h p r x
    exact congrArg Cx.single.val (h p n r (Cx.single.mk n x))
  · exact fun h p => Cx.single.semilinear_map (h p)

lemma Semilinear.single [A.Scalar K] [B.Scalar L] {u : A.Arrow B} (hu : u.Semilinear σ)
    (n : ℤ) : (u.single n).Semilinear σ :=
  u.semilinear_single_iff.mpr hu

lemma Linear.single [A.Scalar K] [B.Scalar K] {u : A.Arrow B} (hu : u.Linear K)
    (n : ℤ) : (u.single n).Linear K :=
  hu.semi.single n

end Arrow
namespace Hom

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

def single (n : ℤ) (u : A.Hom B) :
    (A.single n).Hom (B.single n) where
  app p := Cx.single.map n (u.app p)
  map i := u.map.comp (AbSh.single.val n A i).map

lemma single_app (u : A.Hom B) (p) :
    (u.single n).app p = Cx.single.map n (u.app p) := rfl

lemma single_arrow (u : A.Hom B) :
    (u.single n).arrow = u.arrow.single n := rfl

@[simp] lemma single_id : (id A).single n = CxSh.Hom.id _ := rfl

lemma single_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).single n = (v.single n).comp (u.single n) := rfl

lemma semilinear_single_iff [A.Scalar K] [B.Scalar L] (u : A.Hom B) :
    (u.single n).Semilinear σ ↔ u.Semilinear σ := by
  constructor
  · intro h p r x
    exact congrArg Cx.single.val (h p n r (Cx.single.mk n x))
  · exact fun h p => Cx.single.semilinear_map (h p)

lemma Semilinear.single [A.Scalar K] [B.Scalar L] {u : A.Hom B} (hu : u.Semilinear σ)
    (n : ℤ) : (u.single n).Semilinear σ :=
  u.semilinear_single_iff.mpr hu

lemma Linear.single [A.Scalar K] [B.Scalar K] {u : A.Hom B} (hu : u.Linear K)
    (n : ℤ) : (u.single n).Linear K :=
  hu.semi.single n

@[simp] lemma single_zero : (0 : A.Hom B).single n = 0 := rfl

@[simp] lemma single_add (u v : A.Hom B) : (u + v).single n = u.single n + v.single n := rfl

def singleAdd (n : ℤ) : A.Hom B →+ ((A.single n).Hom (B.single n)) :=
  ⟨⟨single n, single_zero⟩, single_add⟩

end Hom

/-! ## Maps from or into a single -/

lemma single.semilinear_desc
    {A : Type*} [AddCommGroup A] [Module K A] {X : Cx} [X.Scalar L]
    {f : A →+ X.E n} (hf : ∀ x, X.Cycle (f x))
    (h : ∀ (r : K) x, f (r • x) = σ r • f x) :
    (Cx.single.desc f hf).Semilinear σ := by
  intro i r x
  by_cases e : i = n
  · subst i
    rw [Cx.single.desc_f]
    exact h _ _
  · have := Cx.single.subsingleton (A := A) e
    rw [Subsingleton.elim x 0, smul_zero, map_zero, smul_zero]

lemma single.semilinear_lift
    {A : Type*} [AddCommGroup A] [Module L A] {X : Cx} [X.Scalar K]
    {f : X.E n →+ A} (hf : ∀ x, X.Bdry x → f x = 0)
    (h : ∀ (r : K) x, f (r • x) = σ r • f x) :
    (Cx.single.lift f hf).Semilinear σ := by
  intro i r x
  by_cases e : i = n
  · subst i
    rw [Cx.single.lift_f]
    exact Cx.single.ext (h _ _)
  · exact (Cx.single.subsingleton e).allEq ..

namespace Arrow

section
variable {X : AbSh T} {Y : CxSh S} (f : X.Arrow (Y.term n))
  (hf : ∀ p x, (Y.stalk p).Cycle (f.app p x))

@[implicit_reducible]
def descSingle :
    (X.single n).Arrow Y where
  base := f.base
  app p := Cx.single.desc (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.desc_f]
      exact f.map (f.base.pull_map (AbSh.single.val n X n).map hs)
    · refine ((Y.sheets i).good_zero U).congr fun p x => ?_
      rw [(Cx.single.subsingleton e).allEq (s p x) 0]
      exact (map_zero _).symm

lemma descSingle_app (p) :
    (f.descSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma descSingle_app_f (p) :
    ((f.descSingle hf).app p).f n = (f.app p).comp Cx.single.val :=
  Cx.single.desc_f _ (hf p)

variable {f}

lemma Semilinear.descSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.descSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_desc (hf p) (h p)

end
section
variable {X : CxSh T} {Y : AbSh S} (f : (X.term n).Arrow Y)
  (hf : ∀ p x, (X.stalk (f.base p)).Bdry x → f.app p x = 0)

@[implicit_reducible]
def liftSingle : X.Arrow (Y.single n) where
  base := f.base
  app p := Cx.single.lift (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.lift_f]
      exact f.map hs
    · exact (((Y.single n).sheets i).good_zero U).congr
        (fun _ _ => (Cx.single.subsingleton e).allEq ..)

lemma liftSingle_app (p) :
    (f.liftSingle hf).app p = Cx.single.lift (f.app p) (hf p) := rfl

lemma liftSingle_app_f (p) :
    ((f.liftSingle hf).app p).f n = (Cx.single.mk n).comp (f.app p) :=
  Cx.single.lift_f _ (hf p)

variable {f}

lemma Semilinear.liftSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.liftSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_lift (hf p) (h p)
end
end Arrow

namespace Hom

section
variable {X : AbSh S} {Y : CxSh S} (f : X.Hom (Y.term n))
  (hf : ∀ p x, (Y.stalk p).Cycle (f.app p x))

@[implicit_reducible]
def descSingle :
    (X.single n).Hom Y where
  app p := Cx.single.desc (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.desc_f]
      exact f.map ((AbSh.single.val n X n).map hs)
    · refine ((Y.sheets i).good_zero U).congr fun p x => ?_
      rw [(Cx.single.subsingleton e).allEq (s p x) 0]
      exact (map_zero _).symm

lemma descSingle_app (p) :
    (f.descSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma descSingle_app_f (p) :
    ((f.descSingle hf).app p).f n = (f.app p).comp Cx.single.val :=
  Cx.single.desc_f _ (hf p)

variable {f}

lemma Semilinear.descSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.descSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_desc (hf p) (h p)

end
section
variable {X : CxSh S} {Y : AbSh S} (f : (X.term n).Hom Y)
  (hf : ∀ p x, (X.stalk p).Bdry x → f.app p x = 0)

@[implicit_reducible]
def liftSingle : X.Hom (Y.single n) where
  app p := Cx.single.lift (f.app p) (hf p)
  map i := by
    intro U s hs
    by_cases e : i = n
    · subst i
      simp only [Cx.single.lift_f]
      exact f.map hs
    · exact (((Y.single n).sheets i).good_zero U).congr
        (fun _ _ => (Cx.single.subsingleton e).allEq ..)

lemma liftSingle_app (p) :
    (f.liftSingle hf).app p = Cx.single.lift (f.app p) (hf p) := rfl

lemma liftSingle_app_f (p) :
    ((f.liftSingle hf).app p).f n = (Cx.single.mk n).comp (f.app p) :=
  Cx.single.lift_f _ (hf p)

variable {f}

lemma Semilinear.liftSingle [X.Scalar K] [Y.Scalar L] (h : f.Semilinear σ) :
    (f.liftSingle hf).Semilinear σ :=
  fun p => AbSh.single.semilinear_lift (hf p) (h p)
end
end Hom

lemma single.desc_ext {A : AbSh S} {X : CxSh S} {f g : (A.single n).Hom X}
    (h : ∀ p x, (f.app p).f n (Cx.single.mk n x) = (g.app p).f n (Cx.single.mk n x)) :
    f = g :=
  CxSh.Hom.ext fun p => Cx.single.desc_ext (h p)

lemma single.lift_ext {A : AbSh S} {X : CxSh S} {f g : X.Hom (A.single n)}
    (h : ∀ p x, Cx.single.val ((f.app p).f n x) = Cx.single.val ((g.app p).f n x)) :
    f = g :=
  CxSh.Hom.ext fun p => Cx.single.lift_ext (h p)

/-! ## Constants and pullback -/
namespace single

variable (S n) (X : Type*) [AddCommGroup X]

def fromConst :
    (CxSh.const S (Cx.single n X)).Hom ((AbSh.const S X).single n) where
  app _ := .id _
  map i := Sheets.map_const S (⇑(Cx.single.val (A := X) (n := n) (i := i)))

def toConst :
    ((AbSh.const S X).single n).Hom (CxSh.const S (Cx.single n X)) where
  app _ := .id _
  map i := by
    intro U s hs
    exact (fromConst S n X).map i |>.reflect (fun _ => Function.injective_id) hs

lemma fromConst_app (p) : (fromConst S n X).app p = .id _ := rfl
lemma toConst_app (p) : (toConst S n X).app p = .id _ := rfl

@[simp] lemma fromConst_toConst : (fromConst S n X).comp (toConst S n X) = .id _ := rfl

@[simp] lemma toConst_fromConst : (toConst S n X).comp (fromConst S n X) = .id _ := rfl

@[simp] lemma linear_fromConst [Module K X] : (fromConst S n X).Linear K :=
  fun _ _ _ _ => rfl

@[simp] lemma linear_toConst [Module K X] : (toConst S n X).Linear K :=
  fun _ _ _ _ => rfl

variable {S X} {Y : Type*} [AddCommGroup Y]

lemma toConst_natural (f : Geom S T) (u : X →+ Y) :
    (toConst S n Y).arrow.comp ((Arrow.const f u).single n) =
      (CxSh.Arrow.const f (Cx.single.map n u)).comp (toConst T n X).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

lemma fromConst_natural (f : Geom S T) (u : X →+ Y) :
    (fromConst S n Y).arrow.comp (CxSh.Arrow.const f (Cx.single.map n u)) =
      ((Arrow.const f u).single n).comp (fromConst T n X).arrow :=
  CxSh.Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

variable (f : Geom S T) (A : AbSh T)

def fromPull : (f.pullCx (A.single n)).Hom ((f.pullAb A).single n) where
  app _ := .id _
  map i := f.pull_map (val n A i).map

def toPull : ((f.pullAb A).single n).Hom (f.pullCx (A.single n)) where
  app _ := .id _
  map i := by
    intro U s hs
    exact (fromPull n f A).map i |>.reflect (fun _ => Function.injective_id) hs

lemma fromPull_app (p) : (fromPull n f A).app p = .id _ := rfl
lemma toPull_app (p) : (toPull n f A).app p = .id _ := rfl

@[simp] lemma fromPull_toPull : (fromPull n f A).comp (toPull n f A) = .id _ := rfl

@[simp] lemma toPull_fromPull : (toPull n f A).comp (fromPull n f A) = .id _ := rfl

@[simp] lemma linear_fromPull [A.Scalar K] : (fromPull n f A).Linear K :=
  fun _ _ _ _ => rfl

@[simp] lemma linear_toPull [A.Scalar K] : (toPull n f A).Linear K :=
  fun _ _ _ _ => rfl

lemma fromPull_natural {B : AbSh T} (u : A.Hom B) :
    (fromPull n f B).comp (f.pullCxHom (u.single n)) =
      ((f.pullAbHom u).single n).comp (fromPull n f A) := rfl

end single

variable {X : Type*} [AddCommGroup X]

namespace Arrow

variable {A : AbSh S} {B : CxSh S}

@[implicit_reducible]
def constSingle (n : ℤ) (u : (AbSh.const T X).Arrow A) :
    (CxSh.const T (Cx.single n X)).Arrow (A.single n) where
  base := u.base
  app := (u.single n).app
  map i := ((u.single n).map i).comp
    (u.base.pull_map ((AbSh.single.fromConst T n X).map i))

@[implicit_reducible]
def descConstSingle (f : (AbSh.const T X).Arrow (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) :
    (CxSh.const T (Cx.single n X)).Arrow B where
  base := f.base
  app := (f.descSingle hf).app
  map i := ((f.descSingle hf).map i).comp
    (f.base.pull_map ((AbSh.single.fromConst T n X).map i))

lemma constSingle_app (u : (AbSh.const T X).Arrow A) (p) :
    (u.constSingle n).app p = Cx.single.map n (u.app p) := rfl

lemma descConstSingle_app (f : (AbSh.const T X).Arrow (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (p) :
    (f.descConstSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma Semilinear.constSingle [Module K X] [A.Scalar L]
    {u : (AbSh.const T X).Arrow A} (h : u.Semilinear σ) (n : ℤ) :
    (u.constSingle n).Semilinear σ :=
  h.single n

lemma Semilinear.descConstSingle [Module K X] [B.Scalar L]
    {f : (AbSh.const T X).Arrow (B.term n)}
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (h : f.Semilinear σ) :
    (f.descConstSingle hf).Semilinear σ :=
  h.descSingle hf

end Arrow

namespace Hom

variable {A : AbSh S} {B : CxSh S}

@[implicit_reducible]
def constSingle (n : ℤ) (u : (AbSh.const S X).Hom A) :
    (CxSh.const S (Cx.single n X)).Hom (A.single n) where
  app := (u.single n).app
  map i := ((u.single n).map i).comp
    ((AbSh.single.fromConst S n X).map i)

@[implicit_reducible]
def descConstSingle (f : (AbSh.const S X).Hom (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) :
    (CxSh.const S (Cx.single n X)).Hom B where
  app := (f.descSingle hf).app
  map i := ((f.descSingle hf).map i).comp
    ((AbSh.single.fromConst S n X).map i)

lemma constSingle_app (u : (AbSh.const S X).Hom A) (p) :
    (u.constSingle n).app p = Cx.single.map n (u.app p) := rfl

lemma descConstSingle_app (f : (AbSh.const S X).Hom (B.term n))
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (p) :
    (f.descConstSingle hf).app p = Cx.single.desc (f.app p) (hf p) := rfl

lemma Semilinear.constSingle [Module K X] [A.Scalar L]
    {u : (AbSh.const S X).Hom A} (h : u.Semilinear σ) (n : ℤ) :
    (u.constSingle n).Semilinear σ :=
  h.single n

lemma Semilinear.descConstSingle [Module K X] [B.Scalar L]
    {f : (AbSh.const S X).Hom (B.term n)}
    (hf : ∀ p x, (B.stalk p).Cycle (f.app p x)) (h : f.Semilinear σ) :
    (f.descConstSingle hf).Semilinear σ :=
  h.descSingle hf

end Hom

/-! ## Bounds and exactness -/

lemma single.isGE (A : AbSh S) (n : ℤ) : (A.single n).IsGE n :=
  fun _ => Cx.single.isGE

lemma single.boundedBelow (A : AbSh S) (n : ℤ) : (A.single n).BoundedBelow :=
  (single.isGE A n).boundedBelow

end AbSh

open Function

namespace Cx.single
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma map_f_injective (n i : ℤ) (u : A →+ B) (h : Injective u) :
    Injective ((map n u).f i) :=
  fun _ _ e => ext (h (congrArg val e))

lemma map_f_surjective (n i : ℤ) (u : A →+ B) (h : Surjective u) :
    Surjective ((map n u).f i) := by
  intro y
  by_cases hi : i = n
  · subst i
    obtain ⟨x,e⟩ := h (val y)
    exact ⟨mk n x, ext e⟩
  · exact ⟨0,(subsingleton hi).allEq ..⟩

lemma map_f_exact (n i : ℤ) (u : A →+ B) (v : B →+ C) (h : Exact u v) :
    Exact ((map n u).f i) ((map n v).f i) := by
  intro y
  constructor
  · intro e
    by_cases hi : i = n
    · subst i
      obtain ⟨x,hx⟩ := (h (val y)).mp (congrArg val e)
      exact ⟨mk n x, ext hx⟩
    · exact ⟨0,(subsingleton hi).allEq ..⟩
  · rintro ⟨x,rfl⟩
    exact ext ((h _).mpr ⟨val x,rfl⟩)

lemma shortExact_map (n : ℤ) (u : A →+ B) (v : B →+ C)
    (hi : Injective u) (he : Exact u v) (hs : Surjective v) :
    ShortExact (map n u) (map n v) where
  inj i := map_f_injective n i u hi
  exact i := map_f_exact n i u v he
  surj i := map_f_surjective n i v hs

end Cx.single

namespace AbSh

variable {A : AbSh S} {B : AbSh S} {C : AbSh S}

structure ShortExact (u : A.Hom B) (v : B.Hom C) : Prop where
  inj (p : S.pt) : Injective (u.app p)
  exact (p : S.pt) : Exact (u.app p) (v.app p)
  surj (p : S.pt) : Surjective (v.app p)

namespace ShortExact

variable {u : A.Hom B} {v : B.Hom C}

lemma comp_eq_zero (h : ShortExact u v) : v.comp u = 0 := by
  ext p x
  exact (h.exact p).apply_apply_eq_zero _

lemma single (h : ShortExact u v) (n : ℤ) :
    CxSh.ShortExact (u.single n) (v.single n) :=
  fun p => Cx.single.shortExact_map _ _ _ (h.inj p) (h.exact p) (h.surj p)

lemma sky (h : ShortExact u v) : ShortExact u.sky v.sky where
  inj := u.sky_injective h.inj
  exact := u.sky_exact v h.exact
  surj := v.sky_surjective h.surj

end ShortExact

lemma Hom.shortExact_kernelι (u : A.Hom B) (hs : ∀ p, Surjective (u.app p)) :
    ShortExact u.kernelι u := ⟨u.kernelι_injective, u.kernelι_exact, hs⟩

end AbSh

lemma CxSh.ShortExact.abSh_term {A : CxSh S} {B : CxSh S} {C : CxSh S}
    {f : A.Hom B} {g : B.Hom C} (h : CxSh.ShortExact f g) (i : ℤ) :
    AbSh.ShortExact (f.term i) (g.term i) where
  inj p := (h p).inj i
  exact p := (h p).exact i
  surj p := (h p).surj i

end OAI.NumberTheory.Transcendence
