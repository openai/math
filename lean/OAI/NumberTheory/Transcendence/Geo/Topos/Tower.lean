module

public import OAI.NumberTheory.Transcendence.Geo.Topos.PushCx
public import OAI.NumberTheory.Transcendence.Geo.Cx.Tower

/-!
# Double complexes and product totalization

`CxSh.Tower X` analogous to `Cx.Tower`.
Key API:
* `T.stalk p`, `T.sec U` extracted towers of abelian groups;
* `T.tot`, with
* sections `T.unpack U` bijective onto totals of `T.sec U`;
* stalk map `T.proj p` to total of `T.stalk p` (not in general bijective);
* `T.hom_ext` for maps into the total, via stalk projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

variable {S : Site}
variable {K : Type*} [Ring K]

lemma Site.yonMap_id (S : Site) (U : S.Obj) :
    S.yonMap (𝟙 U) = (S.yon U).sheets.id :=
  Sheets.Hom.ext (funext fun p => funext (S.map_id p))

lemma Site.yonMap_comp (S : Site) {U V W : S.Obj} (f : U ⟶ V) (g : V ⟶ W) :
    S.yonMap (f ≫ g) = (S.yonMap g).comp (S.yonMap f) :=
  Sheets.Hom.ext (funext fun p => funext (S.map_comp f g p))

namespace CxSh

section
variable {A : CxSh S} {B : CxSh S}
variable {U : Sh S} {i : ℤ}

lemma res_id : A.res (V := U) (U := U) (Sheets.id U.sheets) = .id _ := rfl

lemma section_ext_charts {s t : (A.sectionCx U).E i}
    (h : ∀ V (v : (S.yon V).Hom U), (A.res v).f i s = (A.res v).f i t) : s = t :=
  section_ext fun p x => by
    obtain ⟨V,y,v,rfl⟩ := U.sheets.exists_sec x
    exact congrArg ((A.chartEval y).f i) (h V v)

/-- Section specified by tests on charts. -/
def ofCharts (A : CxSh S)
    (z : ∀ V, (S.yon V).Hom U → (A.chartCx V).E i)
    (h : ∀ ⦃V W⦄ (j : W ⟶ V) v, (A.chartRes j).f i (z V v) = z W (v.comp (S.yonMap j))) :
    (A.sectionCx U).E i :=
  Sheets.ofCharts (b := A.sheets i) z (fun _ _ j v => (h j v).symm)

lemma res_ofCharts (A : CxSh S)
    (z : ∀ V, (S.yon V).Hom U → (A.chartCx V).E i) (h) (V) (v : (S.yon V).Hom U) :
    (A.res v).f i (A.ofCharts z h) = z V v :=
  Sheets.ofCharts_comp (b := A.sheets i) z (fun _ _ j v => (h j v).symm) v

namespace Hom

lemma onSection_zero (U : Sh S) : (0 : A.Hom B).onSection U = 0 := rfl

lemma onSection_add (f g : A.Hom B) (U : Sh S) :
    (f+g).onSection U = f.onSection U + g.onSection U := rfl

def ofPresheaf (k : Cx.NatX A.presheaf B.presheaf) : A.Hom B :=
  (Arrow.ofPresheaf (.id S) (A := B) k).vertical rfl

lemma presheaf_ofPresheaf (k : Cx.NatX A.presheaf B.presheaf) :
    (ofPresheaf k).presheaf = k :=
  Arrow.presheaf_ofPresheaf (.id S) (A := B) k

lemma ofPresheaf_presheaf (f : A.Hom B) : ofPresheaf f.presheaf = f :=
  arrow_injective (Arrow.ofPresheaf_presheaf f.arrow)

lemma presheaf_injective : Function.Injective (presheaf : A.Hom B → _) :=
  Function.LeftInverse.injective ofPresheaf_presheaf

lemma onSection_ext {f g : A.Hom B}
    (h : ∀ V, f.onSection (S.yon V) = g.onSection (S.yon V)) : f = g :=
  presheaf_injective (Cx.NatX.ext fun U => h U.unop)

lemma semilinear_iff_presheaf (f : A.Hom B) {L : Type*} [Ring L] (σ : K →+* L)
    [A.Scalar K] [B.Scalar L] :
    f.Semilinear σ ↔ f.presheaf.Semilinear σ :=
  f.arrow.semilinear_iff_presheaf σ

lemma linear_iff_presheaf (f : A.Hom B) [A.Scalar K] [B.Scalar K] :
    f.Linear K ↔ f.presheaf.Linear K :=
  f.semilinear_iff_presheaf (.id K)

end Hom

end

end CxSh

namespace Site

lemma assocCx_map (S : Site) (P : S.Objᵒᵖ ⥤ Cx) {Z : S.pt → Type*} {z : Sheets Z} (i : ℤ)
    {m : ∀ p, ((S.assocCx P).stalk p).E i → Z p}
    (h : ∀ U (s : (P.obj (op U)).E i), z.Good
      (fun p x => m p ((S.cxGerm P x).f i s))) :
    ((S.assocCx P).sheets i).Map z m :=
  S.assoc_map ((Cx.familyAt P i) ⋙ forget _) h

lemma assocUnit_ext (S : Site) (P : S.Objᵒᵖ ⥤ Cx) {A : CxSh S}
    {f g : Cx.NatX (S.assocCx P).presheaf A.presheaf}
    (h : f.comp (S.assocUnit P) = g.comp (S.assocUnit P)) :
    f = g := by
  obtain ⟨f,rfl⟩ := (show Function.Surjective (CxSh.Hom.presheaf (A := S.assocCx P) (B := A))
    from fun k => ⟨_,CxSh.Hom.presheaf_ofPresheaf k⟩) f
  obtain ⟨g,rfl⟩ := (show Function.Surjective (CxSh.Hom.presheaf (A := S.assocCx P) (B := A))
    from fun k => ⟨_,CxSh.Hom.presheaf_ofPresheaf k⟩) g
  rw [← S.liftHom_ofHom P f, ← S.liftHom_ofHom P g, h]

lemma assocUnit_comp (S : Site) (P : S.Objᵒᵖ ⥤ Cx)
    (r : Cx.NatX (S.assocCx P).presheaf P)
    (h : r.comp (S.assocUnit P) = .id _) :
    (S.assocUnit P).comp r = .id _ := by
  apply S.assocUnit_ext P
  change (S.assocUnit P).comp (r.comp _) = _
  rw [h]
  rfl

end Site

namespace CxSh

structure Tower (X : ℕ → CxSh S) where
  d (n : ℕ) : (X n).Hom (X (n+1))
  d_d (n : ℕ) : (d (n+1)).comp (d n) = 0

namespace Tower

variable {X : ℕ → CxSh S} (T : Tower X)

@[implicit_reducible]
def stalk (p : S.pt) : Cx.Tower (fun n => (X n).stalk p) where
  d n := (T.d n).app p
  d_d n := congrArg (fun f => f.app p) (T.d_d n)

@[implicit_reducible]
def sec (U : Sh S) : Cx.Tower (fun n => (X n).sectionCx U) where
  d n := (T.d n).onSection U
  d_d n := congrArg (fun f => f.onSection U) (T.d_d n)

def eval (U : Sh S) (p : S.pt) (x : U p) : (T.sec U).Hom (T.stalk p) where
  app n := (X n).sectionEval U p x
  comm _ := rfl

def res {U : Sh S} {V : Sh S} (v : V.Hom U) : (T.sec U).Hom (T.sec V) where
  app n := (X n).res v
  comm _ := rfl

variable {U : Sh S} {V : Sh S} {p : S.pt} {i : ℤ}

lemma eval_res (v : V.Hom U) (x : V p) :
    (T.eval V p x).comp (T.res v) = T.eval U p (v p x) := rfl

lemma eval_res_tot (v : V.Hom U) (x : V p) :
    (T.eval V p x).tot.comp (T.res v).tot = (T.eval U p (v p x)).tot := rfl

lemma eval_ext {s t : (T.sec U).tot.E i}
    (h : ∀ p x, (T.eval U p x).tot.f i s = (T.eval U p x).tot.f i t) : s = t :=
  Cx.Tower.tot_ext fun n => section_ext fun p x =>
    congrArg (Cx.Tower.eval n) (h p x)

lemma charts_ext {s t : (T.sec U).tot.E i}
    (h : ∀ W (w : (S.yon W).Hom U), (T.res w).tot.f i s = (T.res w).tot.f i t) : s = t :=
  Cx.Tower.tot_ext fun n => section_ext_charts fun W w =>
    congrArg (Cx.Tower.eval n) (h W w)

@[implicit_reducible]
def pre : S.Objᵒᵖ ⥤ Cx where
  obj W := (T.sec (S.yon W.unop)).tot
  map j := (T.res (S.yonMap j.unop)).tot
  map_id W := by
    change (T.res (S.yonMap (𝟙 _))).tot = _
    rw [S.yonMap_id]
    rfl
  map_comp j k := by
    change (T.res (S.yonMap (k.unop ≫ j.unop))).tot = _
    rw [S.yonMap_comp]
    rfl

@[implicit_reducible]
def tot : CxSh S := S.assocCx T.pre

variable {W : S.Obj}

def germ (x : S.ptOver W p) :
    (T.sec (S.yon W)).tot ⟶ₖ T.tot.stalk p :=
  S.cxGerm T.pre x

lemma germ_surj (z : (T.tot.stalk p).E i) :
    ∃ (W : S.Obj) (x : S.ptOver W p) (s : (T.sec (S.yon W)).tot.E i), (T.germ x).f i s = z :=
  S.cxGerm_surj T.pre i z

def proj (p : S.pt) : T.tot.stalk p ⟶ₖ (T.stalk p).tot :=
  S.germCxLift T.pre (fun W x => (T.eval (S.yon W) p x).tot) (fun _ _ _ _ _ _ => rfl)

lemma proj_germ (x : S.ptOver W p) :
    (T.proj p).comp (T.germ x) = (T.eval (S.yon W) p x).tot := rfl

lemma proj_germ_f (x : S.ptOver W p) (i s) :
    (T.proj p).f i ((T.germ x).f i s) = (T.eval (S.yon W) p x).tot.f i s := rfl

/-- Entry projection. -/
def component (i : ℤ) (n : ℕ) :
    (T.tot.term i).Hom ((X n).term (Cx.Tower.vdeg i n)) where
  app p := (Cx.Tower.eval n).comp ((T.proj p).f i)
  map := S.assocCx_map T.pre i fun W s =>
    ((X n).map_sectionEval (U := S.yon W) (Cx.Tower.eval n s)).good

def unpackVal (U : Sh S) (s : (T.tot.sectionCx U).E i) : (T.sec U).tot.E i :=
  Cx.Tower.pack _ fun n => (X n).mkSection _ ((T.component i n).map.comp (T.tot.map_sectionEval s))

lemma eval_unpackVal (x : U p) (s : (T.tot.sectionCx U).E i) :
    (T.eval U p x).tot.f i (T.unpackVal U s) =
      (T.proj p).f i ((T.tot.sectionEval U p x).f i s) := rfl

def unpack (U : Sh S) : T.tot.sectionCx U ⟶ₖ (T.sec U).tot where
  f i := {
    toFun := T.unpackVal U
    map_zero' := T.eval_ext fun p x => by rw [eval_unpackVal, map_zero, map_zero, map_zero]
    map_add' := fun s t => T.eval_ext fun p x => by
      rw [map_add, eval_unpackVal, eval_unpackVal, eval_unpackVal, map_add, map_add] }
  comm h s := T.eval_ext fun p x => by
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Cx.Hom.comm, eval_unpackVal, eval_unpackVal, ← Cx.Hom.comm, ← Cx.Hom.comm]

lemma eval_unpack (x : U p) :
    (T.eval U p x).tot.comp (T.unpack U) =
      (T.proj p).comp (T.tot.sectionEval U p x) := rfl

lemma eval_unpack_f (x : U p) (i s) :
    (T.eval U p x).tot.f i ((T.unpack U).f i s) =
      (T.proj p).f i ((T.tot.sectionEval U p x).f i s) := rfl

lemma unpack_res (v : V.Hom U) :
    (T.unpack V).comp (T.tot.res v) = (T.res v).tot.comp (T.unpack U) := rfl

def unpackPre : Cx.NatX T.tot.presheaf T.pre where
  app W := T.unpack (S.yon W.unop)
  naturality _ := rfl

lemma unpack_unit :
    T.unpackPre.comp (S.assocUnit T.pre) = .id _ := rfl

lemma unit_unpack :
    (S.assocUnit T.pre).comp T.unpackPre = .id _ :=
  S.assocUnit_comp T.pre T.unpackPre T.unpack_unit

lemma unpack_injective_chart (W : S.Obj) (i : ℤ) :
    Function.Injective ((T.unpack (S.yon W)).f i) :=
  Function.LeftInverse.injective
    (g := ((S.assocUnit T.pre).app (op W)).f i)
    (fun s => congrArg (fun k => (k.app (op W)).f i s) T.unit_unpack)

lemma unpack_injective (U : Sh S) (i : ℤ) :
    Function.Injective ((T.unpack U).f i) :=
  fun _ _ e => section_ext_charts fun W w =>
    T.unpack_injective_chart W i (congrArg ((T.res w).tot.f i) e)

lemma unpack_surjective (U : Sh S) (i : ℤ) :
    Function.Surjective ((T.unpack U).f i) := by
  intro s
  let z : ∀ W, (S.yon W).Hom U → (T.tot.chartCx W).E i :=
    fun W w => ((S.assocUnit T.pre).app (op W)).f i ((T.res w).tot.f i s)
  have h : ∀ ⦃V W⦄ (j : W ⟶ V) w, (T.tot.chartRes j).f i (z V w) = z W (w.comp (S.yonMap j)) :=
    fun _ _ j w => (S.assocUnit T.pre).naturality_apply j.op ((T.res w).tot.f i s)
  exact ⟨T.tot.ofCharts z h, T.charts_ext fun W w =>
    congrArg ((T.unpack (S.yon W)).f i) (T.tot.res_ofCharts z h W w)⟩

lemma unpack_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective ((T.unpack U).f i) :=
  ⟨T.unpack_injective U i, T.unpack_surjective U i⟩

def pack (U : Sh S) : (T.sec U).tot ⟶ₖ T.tot.sectionCx U :=
  (T.unpack U).inverse (T.unpack_bijective U)

@[simp] lemma unpack_pack (s : (T.sec U).tot.E i) :
    (T.unpack U).f i ((T.pack U).f i s) = s :=
  Cx.Hom.f_inverse_apply ..

@[simp] lemma pack_unpack (s : (T.tot.sectionCx U).E i) :
    (T.pack U).f i ((T.unpack U).f i s) = s :=
  Cx.Hom.inverse_f_apply ..

def iso (U : Sh S) : T.tot.sectionCx U ≅ (T.sec U).tot where
  hom := T.unpack U
  inv := T.pack U
  hom_inv_id := Cx.Hom.ext fun _ => T.pack_unpack
  inv_hom_id := Cx.Hom.ext fun _ => T.unpack_pack

lemma section_ext_proj {s t : (T.tot.sectionCx U).E i}
    (h : ∀ p x, (T.proj p).f i ((T.tot.sectionEval U p x).f i s) =
      (T.proj p).f i ((T.tot.sectionEval U p x).f i t)) : s = t :=
  T.unpack_injective U i (T.eval_ext h)

lemma sheets_ext_proj {A : S.pt → Type*} {a : Sheets A}
    {s t : a.Hom (T.tot.sheets i)}
    (h : ∀ p x, (T.proj p).f i (s p x) = (T.proj p).f i (t p x)) :
    s = t :=
  T.section_ext_proj (U := ⟨_,a⟩) h

lemma hom_ext_apply {A : CxSh S} {f g : A.Hom T.tot}
    (h : ∀ p i x, (T.proj p).f i ((f.app p).f i x) = (T.proj p).f i ((g.app p).f i x)) :
    f = g :=
  Hom.onSection_ext fun _ => Cx.Hom.ext fun _ _ => T.section_ext_proj fun _ _ => h ..

lemma hom_ext {A : CxSh S} {f g : A.Hom T.tot}
    (h : ∀ p, (T.proj p).comp (f.app p) = (T.proj p).comp (g.app p)) : f = g :=
  T.hom_ext_apply fun p _ x => Cx.Hom.congr_f (h p) x

lemma arrow_ext {R : Site} {A : CxSh R} {f g : A.Arrow T.tot}
    (e : f.base = g.base)
    (h : ∀ p, HEq ((T.proj p).comp (f.app p)) ((T.proj p).comp (g.app p))) :
    f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  change b = b' at e
  subst b'
  exact congrArg (Arrow.ofHom b)
    (show (⟨f,hf⟩ : (b.pullCx A).Hom T.tot) = ⟨g,hg⟩ from
      T.hom_ext fun p => eq_of_heq (h p))

/-! ### Scalar actions -/

class IsLinear (T : Tower X) (K : Type*) [Ring K] [∀ n, (X n).Scalar K] : Prop where
  linear (n : ℕ) : (T.d n).Linear K

section
variable [∀ n, (X n).Scalar K] [T.IsLinear K]

lemma linear_d (n : ℕ) : (T.d n).Linear K := IsLinear.linear n

instance (p : S.pt) : (T.stalk p).IsLinear K where
  linear n := T.linear_d n p

instance (U : Sh S) : (T.sec U).IsLinear K where
  linear n := (T.linear_d n).onSection U

omit [T.IsLinear K] in
lemma linear_eval (x : U p) : (T.eval U p x).Linear K :=
  fun n => (X n).sectionEval_linear U p x

omit [T.IsLinear K] in
lemma linear_res (v : V.Hom U) : (T.res v).Linear K :=
  fun n => (X n).res_linear v

instance : Cx.ScalarF K T.pre where
  scalar W := (inferInstance : (T.sec (S.yon W.unop)).tot.Scalar K)
  linear j := (T.linear_res (S.yonMap j.unop)).tot

instance scalarTot : T.tot.Scalar K := S.assocCxScalar T.pre

lemma linear_germ (x : S.ptOver W p) : (T.germ x).Linear K :=
  fun _ _ _ => rfl

lemma linear_proj (p : S.pt) : (T.proj p).Linear K := by
  intro i r z
  obtain ⟨W,x,s,rfl⟩ := T.germ_surj z
  exact (T.linear_eval (U := S.yon W) x).tot i r s

lemma linear_component (i : ℤ) (n : ℕ) : (T.component i n).Linear K :=
  fun p r x => congrArg (Cx.Tower.eval n) (T.linear_proj p i r x)

lemma linear_unpack (U : Sh S) : (T.unpack U).Linear K :=
  fun i r _ => T.eval_ext fun p _ => T.linear_proj p i r _

lemma linear_pack (U : Sh S) : (T.pack U).Linear K :=
  (T.linear_unpack U).inverse _

end

attribute [local instance] CxSh.scalarInt in
lemma linear_int : T.IsLinear ℤ where
  linear _ := Hom.linear_int _

/-! ### Lifting on stalks -/

lemma good_ext_proj {s t : S.Fam (fun p => (T.tot.stalk p).E i) W}
    (hs : (T.tot.sheets i).Good s) (ht : (T.tot.sheets i).Good t)
    (h : ∀ p x, (T.proj p).f i (s p x) = (T.proj p).f i (t p x)) :
    ∀ p x, s p x = t p x :=
  fun p x => congrArg (fun z => z p x)
    (T.sheets_ext_proj (s := ⟨_,hs.map⟩) (t := ⟨_,ht.map⟩) h)

section
variable {A : S.pt → Type*} (a : Sheets A)
variable (z : ∀ p, A p → (T.stalk p).tot.E i)
variable (h : ∀ n, a.Map ((X n).sheets (Cx.Tower.vdeg i n))
  (fun p x => Cx.Tower.eval n (z p x)))

def liftSheets : a.Hom (T.tot.sheets i) :=
  (T.pack ⟨_,a⟩).f i (Cx.Tower.pack _ fun n => (X n).mkSection _ (h n))

lemma proj_liftSheets (x : A p) :
    (T.proj p).f i (T.liftSheets a z h p x) = z p x :=
  congrArg ((T.eval ⟨_,a⟩ p x).tot.f i)
    (T.unpack_pack (Cx.Tower.pack _ fun n => (X n).mkSection _ (h n)))

end

section
variable {A : CxSh S}
variable (z : ∀ p, A.stalk p ⟶ₖ (T.stalk p).tot)
variable (h : ∀ i n, (A.sheets i).Map ((X n).sheets (Cx.Tower.vdeg i n))
  (fun p x => Cx.Tower.eval n ((z p).f i x)))

def liftSec (i : ℤ) : (A.sheets i).Hom (T.tot.sheets i) :=
  T.liftSheets _ _ (h i)

lemma proj_liftSec (x : (A.stalk p).E i) :
    (T.proj p).f i (T.liftSec z h i p x) = (z p).f i x :=
  T.proj_liftSheets _ _ (h i) x

lemma liftSec_zero : T.liftSec z h i p 0 = 0 := by
  obtain ⟨W,⟨x⟩⟩ := S.inhabited p
  refine T.good_ext_proj
    ((T.liftSec z h i).map ((A.sheets i).good_zero W))
    (Sheets.good_zero _ W) ?_ p x
  intro q y
  change (T.proj q).f i (T.liftSec z h i q 0) = (T.proj q).f i 0
  rw [proj_liftSec, map_zero, map_zero]

lemma liftSec_add (x y : (A.stalk p).E i) :
    T.liftSec z h i p (x+y) = T.liftSec z h i p x + T.liftSec z h i p y := by
  obtain ⟨W,w,s,t,rfl,rfl⟩ := A.chartEval_surj₂ A i i x y
  have gs := (A.map_sectionEval s).good
  have gt := (A.map_sectionEval t).good
  refine T.good_ext_proj
    ((T.liftSec z h i).map (gs.add gt))
    (((T.liftSec z h i).map gs).add ((T.liftSec z h i).map gt)) ?_ p w
  intro q v
  simp only [Pi.add_apply, proj_liftSec, map_add]
  exact map_add _ _ _

lemma liftSec_d {j : ℤ} (e : i+1=j) (x : (A.stalk p).E i) :
    (T.tot.stalk p).d e (T.liftSec z h i p x) =
      T.liftSec z h j p ((A.stalk p).d e x) := by
  obtain ⟨W,w,s,rfl⟩ := A.chartEval_surj i x
  have gs := (A.map_sectionEval s).good
  refine T.good_ext_proj (T.tot.d_map e ((T.liftSec z h i).map gs))
    ((T.liftSec z h j).map (A.d_map e gs)) ?_ p w
  intro q v
  rw [← Cx.Hom.comm, proj_liftSec, proj_liftSec, Cx.Hom.comm]

/-- Map into the total from maps on stalks to totals on stalks; compatibility
with the sheet structure can be checked componentwise. -/
def liftHom : A.Hom T.tot where
  app p := {
    f i := {
      toFun := T.liftSec z h i p
      map_zero' := T.liftSec_zero z h
      map_add' := T.liftSec_add z h }
    comm := T.liftSec_d z h }
  map i := (T.liftSec z h i).map

lemma proj_liftHom (p : S.pt) :
    (T.proj p).comp ((T.liftHom z h).app p) = z p :=
  Cx.Hom.ext fun _ => T.proj_liftSec z h

end

variable {L : Type*} [Ring L] [∀ n, (X n).Scalar L] [T.IsLinear L]

lemma semilinear_of_proj {A : CxSh S} [A.Scalar K]
    {f : A.Hom T.tot} {σ : K →+* L}
    (h : ∀ p, ((T.proj p).comp (f.app p)).Semilinear σ) :
    f.Semilinear σ := by
  intro p i r x
  obtain ⟨W,w,s,rfl⟩ := A.chartEval_surj i x
  have gs := (A.map_sectionEval s).good
  refine T.good_ext_proj (f.map i (gs.scalar r))
    ((f.map i gs).scalar (σ r)) ?_ p w
  intro q v
  change _ = (T.proj q).f i (σ r • (f.app q).f i ((A.chartEval v).f i s))
  rw [T.linear_proj (K := L)]
  exact h q i r _

lemma semilinear_arrow_of_proj {R : Site} {A : CxSh R} [A.Scalar K]
    {f : A.Arrow T.tot} {σ : K →+* L}
    (h : ∀ p, ((T.proj p).comp (f.app p)).Semilinear σ) :
    f.Semilinear σ :=
  T.semilinear_of_proj (f := f.hom) h

end Tower
end CxSh
end OAI.NumberTheory.Transcendence
