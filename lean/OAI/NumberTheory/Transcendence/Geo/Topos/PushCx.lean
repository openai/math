module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Push

/-!
# Direct image of complexes

`f.pushCx`: Termwise direct image.
`f.counitCx A`: the arrow from that to A over f.
`f.pushSection A U`: identifies sections of push with sections of A.
The counit is universal, also in the fibered sense
(`f.intoPush`, `f.intoPush_ext`).
This gives the strictly functorial `Arrow.push` over a commuting square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace Geom

variable (f : Geom S T)

@[implicit_reducible]
def pushCx (A : CxSh S) : CxSh T where
  stalk q := {
    E i := (f.pushAb (A.term i)).stalk q
    d h := (f.pushAbHom (A.d h)).app q
    d_d {i j k} h h' t := by
      obtain ⟨U,x,s,rfl⟩ := f.pushGerm_surj (a := A.sheets i) t
      change f.pushGerm (a := A.sheets k) x
        ((A.sectionCx (f.overSh U)).d h' ((A.sectionCx (f.overSh U)).d h s)) = _
      rw [Cx.d_d]
      exact f.pushGerm_zero _ }
  sheets i := f.pushSheets (A.sheets i)
  additive i := show (f.pushSheets (A.sheets i)).Additive from inferInstance
  d_map h := (f.pushAbHom (A.d h)).map

section
variable (A : CxSh S)

/-- Restriction to the source. -/
@[implicit_reducible]
def counitCx : (f.pushCx A).Arrow A where
  base := f
  app p := {
    f i := f.counitAdd (a := A.sheets i) p
    comm {i j} h x := by
      obtain ⟨U,z,s,rfl⟩ := f.pushGerm_surj (a := A.sheets i) x
      rfl }
  map i := (f.counit (A.sheets i)).map

def pushSection (U : Sh T) :
    (f.pushCx A).sectionCx U ⟶ₖ A.sectionCx (f.pullSh U) :=
  (f.counitCx A).onSection (.canonical f U)

lemma pushSection_bijective (U : Sh T) (i : ℤ) :
    Function.Bijective ((f.pushSection A U).f i) :=
  (f.adj U.sheets (A.sheets i)).symm.bijective

def pushGlobalCx : (f.pushCx A).globalCx ⟶ₖ A.globalCx :=
  (f.counitCx A).onSection (.unit f _)

lemma pushGlobalCx_bijective (i : ℤ) :
    Function.Bijective ((f.pushGlobalCx A).f i) := by
  let c : (f.pullSh (Sh.const T Unit)).Hom (Sh.const S Unit) :=
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const S () _⟩
  let d : (Sh.const S Unit).Hom (f.pullSh (Sh.const T Unit)) :=
    (Sh.Piece.unit f (Sh.const S Unit)).hom
  have b : Function.Bijective ((A.res d).f i) :=
    Function.bijective_iff_has_inverse.mpr ⟨(A.res c).f i, fun _ => rfl, fun _ => rfl⟩
  exact b.comp (f.pushSection_bijective A _ i)

variable {U V : T.Obj} {p : S.pt} {q : T.pt}

def pushCxGerm (x : T.ptOver U q) :
    A.sectionCx (f.overSh U) ⟶ₖ (f.pushCx A).stalk q where
  f i := f.pushGermAdd (a := A.sheets i) x
  comm _ _ := rfl

lemma counitCx_germ (x : T.ptOver U (f p)) :
    ((f.counitCx A).app p).comp (f.pushCxGerm A x) = A.sectionEval (f.overSh U) p x :=
  Cx.Hom.ext fun _ _ => rfl

lemma pushCxGerm_res (g : V ⟶ U) (y : T.ptOver V q) (i s) :
    (f.pushCxGerm A y).f i ((A.res (f.overHom g)).f i s) =
      (f.pushCxGerm A (T.map g q y)).f i s :=
  f.pushGerm_res (a := A.sheets i) g y s

lemma pushCxGerm_surj (i : ℤ) (t : ((f.pushCx A).stalk q).E i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (A.sectionCx (f.overSh U)).E i),
      (f.pushCxGerm A x).f i s = t :=
  f.pushGerm_surj (a := A.sheets i) t

lemma pushCxGerm_eq (x : T.ptOver U q) (i s t) :
    (f.pushCxGerm A x).f i s = (f.pushCxGerm A x).f i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
        (A.res (f.overHom g)).f i s = (A.res (f.overHom g)).f i t :=
  f.pushGerm_eq (a := A.sheets i) x s t

variable [A.Scalar K]

instance : (f.pushCx A).Scalar K where
  scalar q := {
    inst i := (inferInstance : Module K (f.Push (A.sheets i) q))
    d_smul h r t := by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A _ t
      change (f.pushCxGerm A x).f _ ((A.sectionCx _).d h (r • s)) =
        (f.pushCxGerm A x).f _ (r • (A.sectionCx _).d h s)
      rw [Cx.d_smul] }
  map i r := (f.pushSheets (A.sheets i)).map_scalar r

lemma counitCx_linear : (f.counitCx A).Linear K :=
  fun _ i _ _ => f.counit_scalar (a := A.sheets i) ..

lemma pushCxGerm_linear (x : T.ptOver U q) :
    (f.pushCxGerm A x).Linear K :=
  fun _ _ _ => rfl

lemma pushSection_linear (U : Sh T) : (f.pushSection A U).Linear K :=
  (f.counitCx_linear (K := K) A).onSection _

lemma pushGlobalCx_linear : (f.pushGlobalCx A).Linear K :=
  (f.counitCx_linear (K := K) A).onSection _

end

end Geom

namespace CxSh

variable (B : CxSh T)
variable {U V : T.Obj} {q : T.pt}

abbrev chartCx (U : T.Obj) := B.sectionCx (T.yon U)

def chartEval (x : T.ptOver U q) : B.chartCx U ⟶ₖ B.stalk q :=
  B.sectionEval (T.yon U) q x

def chartRes (g : V ⟶ U) : B.chartCx U ⟶ₖ B.chartCx V :=
  B.res (T.yonMap g)

lemma chartEval_res (g : V ⟶ U) (y : T.ptOver V q) (i s) :
    (B.chartEval y).f i ((B.chartRes g).f i s) =
      (B.chartEval (T.map g q y)).f i s := rfl

lemma chartEval_linear [B.Scalar K] (x : T.ptOver U q) :
    (B.chartEval x).Linear K :=
  B.sectionEval_linear (T.yon U) q x

lemma chartEval_surj (i) (t : (B.stalk q).E i) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (B.chartCx U).E i),
      (B.chartEval x).f i s = t :=
  (B.sheets i).exists_sec t

lemma chartEval_surj_over (i) (t : (B.stalk q).E i) (x : T.ptOver U q) :
    ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
      ∃ s : (B.chartCx V).E i, (B.chartEval y).f i s = t :=
  (B.sheets i).exists_sec_over x t

lemma chartEval_surj₂ (C : CxSh T) (i j) (z : (B.stalk q).E i) (w : (C.stalk q).E j) :
    ∃ (U : T.Obj) (x : T.ptOver U q) (s : (B.chartCx U).E i) (t : (C.chartCx U).E j),
      (B.chartEval x).f i s = z ∧ (C.chartEval x).f j t = w := by
  obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
  obtain ⟨V,y,g,rfl,t,rfl⟩ := C.chartEval_surj_over j w x
  exact ⟨V,y,_,t,B.chartEval_res g y i s,rfl⟩

lemma chartEval_eq (x : T.ptOver U q) (i s t) :
    (B.chartEval x).f i s = (B.chartEval x).f i t ↔
      ∃ (V : T.Obj) (y : T.ptOver V q) (g : V ⟶ U), T.map g q y = x ∧
        (B.chartRes g).f i s = (B.chartRes g).f i t := by
  refine ⟨Sheets.local_res_eq (a := B.sheets i) x s t, ?_⟩
  rintro ⟨V,y,g,rfl,e⟩
  rw [← chartEval_res, ← chartEval_res, e]

section

variable {Z : Cx} (k : ∀ U, T.ptOver U q → (B.chartCx U ⟶ₖ Z))
variable (h : ∀ ⦃U V⦄ (g : V ⟶ U) y i s,
  (k V y).f i ((B.chartRes g).f i s) = (k U (T.map g q y)).f i s)

def secLiftFn (i : ℤ) : (B.stalk q).E i → Z.E i :=
  Sheets.secLift (a := B.sheets i)
    (fun U x s => (k U x).f i s)
    (fun _ _ g y _ => h g y i _)

lemma secLiftFn_eval (x : T.ptOver U q) (i s) :
    B.secLiftFn k h i ((B.chartEval x).f i s) = (k U x).f i s := by
  unfold secLiftFn
  exact Sheets.secLift_app _ _ x s

def secLift : B.stalk q ⟶ₖ Z where
  f i := {
    toFun := B.secLiftFn k h i
    map_zero' := by
      obtain ⟨U,⟨x⟩⟩ := T.inhabited q
      rw [← map_zero ((B.chartEval x).f i), secLiftFn_eval, map_zero]
    map_add' := by
      intro z w
      obtain ⟨U,x,s,t,rfl,rfl⟩ := B.chartEval_surj₂ B i i z w
      rw [← map_add, secLiftFn_eval, secLiftFn_eval, secLiftFn_eval, map_add] }
  comm {i j} e z := by
    obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Cx.Hom.comm, secLiftFn_eval, secLiftFn_eval, Cx.Hom.comm]

lemma secLift_eval (x : T.ptOver U q) (i s) :
    (B.secLift k h).f i ((B.chartEval x).f i s) = (k U x).f i s :=
  B.secLiftFn_eval k h x i s

end

namespace Arrow

variable {B} (f : Geom S T) {A : CxSh S}
variable (k : Cx.NatX B.presheaf (f.pushPre A))

def ofPresheafApp (p : S.pt) : B.stalk (f p) ⟶ₖ A.stalk p :=
  B.secLift
    (fun U x => (A.sectionEval (f.overSh U) p x).comp (k.app (op U)))
    (by
      intro U V g y i s
      change (A.sectionEval (f.overSh V) p y).f i
        ((k.app _).f i ((B.presheaf.map g.op).f i s)) = _
      rw [← k.naturality_apply]
      rfl)

lemma ofPresheafApp_eval (p : S.pt) (x : T.ptOver U (f p)) (i s) :
    (ofPresheafApp f k p).f i ((B.chartEval x).f i s) =
      (A.sectionEval (f.overSh U) p x).f i ((k.app (op U)).f i s) := by
  rw [ofPresheafApp, secLift_eval]; rfl

@[implicit_reducible]
def ofPresheaf : B.Arrow A where
  base := f
  app := ofPresheafApp f k
  map i := by
    apply f.from_pull
    intro U s V y hy
    exact (A.map_sectionEval (U := f.overSh U) ((k.app (op U)).f i s) hy).congr
      (fun p x => (ofPresheafApp_eval f k p (y p x) i s).symm)

lemma presheaf_ofPresheaf : (ofPresheaf f k).presheaf = k :=
  Cx.NatX.ext fun _ => Cx.Hom.ext fun i s =>
    section_ext fun p x => ofPresheafApp_eval f k p x i s

lemma ofPresheaf_presheaf (u : B.Arrow A) :
    ofPresheaf u.base u.presheaf = u :=
  ext rfl fun p => heq_of_eq (Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
    exact ofPresheafApp_eval u.base u.presheaf p x i s)

lemma presheaf_ext {u v : B.Arrow A} (h : u.base = v.base)
    (h' : HEq u.presheaf v.presheaf) : u = v := by
  rw [← ofPresheaf_presheaf u, ← ofPresheaf_presheaf v]
  congr 1

lemma semilinear_iff_presheaf (u : B.Arrow A) (σ : K →+* L)
    [B.Scalar K] [A.Scalar L] :
    u.Semilinear σ ↔ u.presheaf.Semilinear σ := by
  refine ⟨fun h => h.presheaf, fun h p i r z => ?_⟩
  obtain ⟨U,x,s,rfl⟩ := B.chartEval_surj i z
  exact congrArg ((A.sectionEval (u.base.overSh U) p x).f i)
    (h (op U) i r s)

/-- Replace base by the specified one in the presheaf map. -/
def preOver (u : B.Arrow A) (f : Geom S T) (h : u.base = f) :
    Cx.NatX B.presheaf (f.pushPre A) := h ▸ u.presheaf

lemma ofPresheaf_preOver (u : B.Arrow A) (f : Geom S T) (h : u.base = f) :
    ofPresheaf f (u.preOver f h) = u := by
  subst f; exact ofPresheaf_presheaf u

end Arrow
end CxSh

namespace Geom

variable (f : Geom S T) (g : Geom T R)
variable {B : CxSh R} {A : CxSh S}

/-- The inverse of the counit identification. -/
def sectionsPush (A : CxSh S) (U : Sh T) :
    A.sectionCx (f.pullSh U) ⟶ₖ (f.pushCx A).sectionCx U where
  f i := (f.adjAdd U.sheets (A.sheets i)).toAddMonoidHom
  comm {i j} h z := by
    apply (f.pushSection_bijective A U j).1
    rw [← Cx.Hom.comm]
    change (A.sectionCx (f.pullSh U)).d h
      ((f.adj U.sheets (A.sheets i)).symm (f.adj U.sheets (A.sheets i) z)) =
      (f.adj U.sheets (A.sheets j)).symm (f.adj U.sheets (A.sheets j) _)
    erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] lemma pushSection_sectionsPush (A : CxSh S) (U : Sh T) (i s) :
    (f.pushSection A U).f i ((f.sectionsPush A U).f i s) = s :=
  (f.adj U.sheets (A.sheets i)).symm_apply_apply s

@[simp] lemma sectionsPush_pushSection (A : CxSh S) (U : Sh T) (i s) :
    (f.sectionsPush A U).f i ((f.pushSection A U).f i s) = s :=
  (f.adj U.sheets (A.sheets i)).apply_symm_apply s

def pushPushPre (A : CxSh S) :
    Cx.NatX (g.pushPre (f.pushCx A)) ((g.comp f).pushPre A) where
  app U := f.pushSection A (g.overSh U.unop)
  naturality _ := rfl

def pushPushPreInv (A : CxSh S) :
    Cx.NatX ((g.comp f).pushPre A) (g.pushPre (f.pushCx A)) where
  app U := f.sectionsPush A (g.overSh U.unop)
  naturality {U V} i := Cx.Hom.ext fun j s => by
    apply (f.pushSection_bijective A (g.overSh V.unop) j).1
    change ((f.pushPushPre g A).app V).f _ (((g.pushPre _).map i).f j _) = _
    rw [← Cx.NatX.naturality_apply]
    exact (congrArg ((((g.comp f).pushPre A).map i).f j)
      (f.pushSection_sectionsPush A (g.overSh U.unop) j s)).trans
        (f.pushSection_sectionsPush A (g.overSh V.unop) j _).symm

lemma counit_comp_presheaf (u : B.Arrow (f.pushCx A)) :
    ((f.counitCx A).comp u).presheaf = (f.pushPushPre u.base A).comp u.presheaf := rfl

lemma intoPush_ext {u v : B.Arrow (f.pushCx A)} (h : u.base = v.base)
    (h' : (f.counitCx A).comp u = (f.counitCx A).comp v) : u = v := by
  rcases u with ⟨g,u,hu⟩
  rcases v with ⟨g',v,hv⟩
  change g = g' at h
  subst g'
  let x : B.Arrow (f.pushCx A) := ⟨g,u,hu⟩
  let y : B.Arrow (f.pushCx A) := ⟨g,v,hv⟩
  have hh : HEq ((f.counitCx A).comp x).presheaf ((f.counitCx A).comp y).presheaf := by
    rw [show (f.counitCx A).comp x = _ from h']
  change x = y
  refine CxSh.Arrow.presheaf_ext rfl (heq_of_eq (Cx.NatX.ext fun U => Cx.Hom.ext fun i s => ?_))
  apply (f.pushSection_bijective A (g.overSh U.unop) i).1
  exact congrArg (fun k => (k.app U).f i s) (eq_of_heq hh)

@[implicit_reducible]
def intoPush (u : B.Arrow A) (h : u.base = g.comp f) : B.Arrow (f.pushCx A) :=
  .ofPresheaf g ((f.pushPushPreInv g A).comp (u.preOver _ h))

lemma intoPush_base (u : B.Arrow A) (h) : (f.intoPush g u h).base = g := rfl

lemma counit_intoPush (u : B.Arrow A) (h : u.base = g.comp f) :
    (f.counitCx A).comp (f.intoPush g u h) = u := by
  refine Eq.trans ?_ (u.ofPresheaf_preOver _ h)
  refine CxSh.Arrow.presheaf_ext rfl (heq_of_eq ?_)
  unfold intoPush
  rw [counit_comp_presheaf, CxSh.Arrow.presheaf_ofPresheaf,
    CxSh.Arrow.presheaf_ofPresheaf]
  exact Cx.NatX.ext fun U => Cx.Hom.ext fun i s =>
    f.pushSection_sectionsPush A (g.overSh U.unop) i _

lemma intoPush_unique (u : B.Arrow A) (h : u.base = g.comp f)
    (v : B.Arrow (f.pushCx A)) (hv : v.base = g)
    (e : (f.counitCx A).comp v = u) : f.intoPush g u h = v :=
  f.intoPush_ext hv.symm ((f.counit_intoPush g u h).trans e.symm)

lemma semilinear_of_counit [B.Scalar K] [A.Scalar L] {σ : K →+* L}
    {u : B.Arrow (f.pushCx A)} (h : ((f.counitCx A).comp u).Semilinear σ) :
    u.Semilinear σ := by
  rw [CxSh.Arrow.semilinear_iff_presheaf]
  intro U i r s
  apply (f.pushSection_bijective A (u.base.overSh U.unop) i).1
  rw [f.pushSection_linear (K := L)]
  exact h.presheaf U i r s

end Geom

namespace CxSh

section

variable {A : CxSh T} {B : CxSh T}

lemma Hom.arrow_injective : Function.Injective (arrow : A.Hom B → _) := by
  rintro ⟨⟩ ⟨⟩ e
  cases e
  rfl

/-- Arrow over identity is just a chain map. -/
def Arrow.vertical (u : A.Arrow B) (h : u.base = .id T) : A.Hom B where
  app := (h ▸ u.app : ∀ p : T.pt, A.stalk (Geom.id T p) ⟶ₖ B.stalk p)
  map i := by
    rcases u with ⟨f,u,hu⟩
    change f = _ at h
    subst f
    have e := hu i
    rw [Geom.pull_id] at e
    exact e

@[simp] lemma Arrow.arrow_vertical (u : A.Arrow B) (h) :
    (u.vertical h).arrow = u := by
  rcases u with ⟨f,u,hu⟩
  change f = _ at h
  subst f
  rfl

end

namespace Arrow

variable {S' : Site} {S'' : Site} {T' : Site} {T'' : Site}
variable {A : CxSh S} {B : CxSh S'} {C : CxSh S''}

/-- Direct image map over commuting squares; often called base change. -/
@[implicit_reducible]
def push (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (h : i.comp g = f.comp u.base) :
    (f.pushCx A).Arrow (g.pushCx B) :=
  g.intoPush i (u.comp (f.counitCx A)) h.symm

variable {f : Geom S T} {g : Geom S' T'} {k : Geom S'' T''}
variable {i : Geom T' T} {j : Geom T'' T'}

lemma push_base (u : A.Arrow B) (h) : (u.push f g i h).base = i := rfl

lemma counit_push (u : A.Arrow B) (h) :
    (g.counitCx B).comp (u.push f g i h) = u.comp (f.counitCx A) :=
  g.counit_intoPush ..

lemma push_unique (u : A.Arrow B) (h : i.comp g = f.comp u.base)
    (v : (f.pushCx A).Arrow (g.pushCx B)) (hv : v.base = i)
    (he : (g.counitCx B).comp v = u.comp (f.counitCx A)) :
    u.push f g i h = v :=
  g.intoPush_unique _ _ _ _ hv he

lemma push_congr {u u' : A.Arrow B} {i' : Geom T' T}
    (hu : u = u') (hi : i = i') (h h') :
    u.push f g i h = u'.push f g i' h' := by subst_vars; rfl

@[simp] lemma push_id (h) : (id A).push f f (.id _) h = id _ :=
  push_unique _ _ _ rfl (by simp)

lemma push_comp (v : B.Arrow C) (u : A.Arrow B)
    (hv : j.comp k = g.comp v.base) (hu : i.comp g = f.comp u.base) :
    (v.push g k j hv).comp (u.push f g i hu) =
      (v.comp u).push f k (i.comp j)
        (by rw [Geom.comp_assoc, hv, ← Geom.comp_assoc, hu, Geom.comp_assoc]; rfl) := by
  refine (push_unique _ _ _ rfl ?_).symm
  rw [← comp_assoc, counit_push, comp_assoc, counit_push, comp_assoc]

lemma Semilinear.push [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Arrow B} (hu : u.Semilinear σ) (h) :
    (u.push f g i h).Semilinear σ :=
  g.semilinear_of_counit (by
    rw [counit_push]
    exact hu.comp (f.counitCx_linear A).semi)

lemma Linear.push [A.Scalar K] [B.Scalar K] {u : A.Arrow B}
    (hu : u.Linear K) (h) : (u.push f g i h).Linear K :=
  hu.semi.push h

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable (f : Geom S T)

def push (u : A.Hom B) (f : Geom S T) : (f.pushCx A).Hom (f.pushCx B) where
  app q := {
    f i := (f.pushAbHom (u.term i)).app q
    comm {i j} h x := by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i x
      exact congrArg ((f.pushCxGerm B x).f j)
        ((u.onSection (f.overSh U)).comm h s) }
  map i := (f.pushAbHom (u.term i)).map

lemma push_germ (u : A.Hom B) {q : T.pt} {U : T.Obj} (x : T.ptOver U q) (i s) :
    ((u.push f).app q).f i ((f.pushCxGerm A x).f i s) =
      (f.pushCxGerm B x).f i ((u.onSection (f.overSh U)).f i s) := rfl

lemma counit_push (u : A.Hom B) :
    (f.counitCx B).comp (u.push f).arrow = u.arrow.comp (f.counitCx A) :=
  Arrow.ext ((Geom.id_comp f).trans (Geom.comp_id f).symm) fun p =>
    heq_of_eq (Cx.Hom.ext fun i z => by
      obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
      rfl)

lemma arrow_push (u : A.Hom B) :
    (u.push f).arrow = u.arrow.push f f (.id _) ((Geom.id_comp f).trans (Geom.comp_id f).symm) :=
  (u.arrow.push_unique _ _ rfl (u.counit_push f)).symm

@[simp] lemma push_id : (id A).push f = id _ :=
  arrow_injective (by rw [arrow_push]; exact Arrow.push_id _)

lemma push_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).push f = (v.push f).comp (u.push f) :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    rfl

@[simp] lemma push_zero : (0 : A.Hom B).push f = 0 :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    exact map_zero ((f.pushCxGerm B x).f i)

@[simp] lemma push_add (u v : A.Hom B) : (u+v).push f = u.push f + v.push f :=
  ext fun q => Cx.Hom.ext fun i z => by
    obtain ⟨U,x,s,rfl⟩ := f.pushCxGerm_surj A i z
    exact map_add ((f.pushCxGerm B x).f i)
      ((u.onSection (f.overSh U)).f i s) ((v.onSection (f.overSh U)).f i s)

lemma Semilinear.push [A.Scalar K] [B.Scalar L] {σ : K →+* L}
    {u : A.Hom B} (hu : u.Semilinear σ) : (u.push f).Semilinear σ := by
  change (u.push f).arrow.Semilinear σ
  rw [arrow_push]
  exact hu.arrow.push _

lemma Linear.push [A.Scalar K] [B.Scalar K] {u : A.Hom B} (hu : u.Linear K) :
    (u.push f).Linear K := hu.semi.push f

end Hom

end CxSh

namespace CxSh.Arrow

variable {A : CxSh T} {B : CxSh S}

/-- Map on global sections. -/
def global (u : A.Arrow B) : A.globalCx ⟶ₖ B.globalCx :=
  u.onSection (.unit _ _)

@[simp] lemma global_id : (id A).global = .id _ := rfl

lemma global_comp {C : CxSh R} (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).global = v.global.comp u.global := rfl

lemma push_global {S' : Site} {T' : Site}
    {f : Geom T T'} {g : Geom S S'} {i : Geom S' T'} (u : A.Arrow B) (h) :
    (g.pushGlobalCx B).comp (u.push f g i h).global =
      u.global.comp (f.pushGlobalCx A) :=
  congrArg global (u.counit_push h)

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
