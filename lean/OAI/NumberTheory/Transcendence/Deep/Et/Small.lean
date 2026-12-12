module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
import OAI.NumberTheory.Transcendence.Deep.Et.Detect
import OAI.NumberTheory.Transcendence.Deep.Et.Basis
import OAI.NumberTheory.Transcendence.Geo.Topos.AbExactOn
import OAI.NumberTheory.Transcendence.Geo.Topos.AbQuot
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Size of étale cohomology

Even though the point-family is large, étale cohomology of a small-stalk
sheaf is small. The proof is dimension shifting with a small subproduct
of Godement skyscrapers (one geometric point per center). Its stalks
remain small via a small cofinal family of neighborhoods.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory
open Site (G)
open OverPoint (ofPoint)

universe u v

namespace EtSite
variable {X : Scheme.{0}} (A : AbSh (EtSite X))

public lemma small_sections (h : ∀ x, Small.{u} (A.stalk x)) :
    Small.{u} A.Sections := by
  let e : A.Sections → (x : X) → A.stalk (ofPoint x) :=
    fun s x => s (ofPoint x) ()
  refine small_of_injective (f := e) ?_
  intro s t hst
  ext p k
  let g := Site.Gen.ofCenter (x := ofPoint p.center) (y := p) (by simp)
  exact (g.act_nat s k).symm.trans
    ((congrArg _ (congrFun hst p.center)).trans (g.act_nat t k))

/-- The skyscraper factors we keep. -/
abbrev fibers (p : (EtSite X).pt) :=
  PLift (p ∈ Set.range ofPoint) → A.stalk p

/-- Small product of skyscrapers. Analog of AbSh.sky. -/
abbrev sky : AbSh (EtSite X) where
  stalk p := .of (G (fibers A) p)
  sheets := G.sheets _
  additive := inferInstanceAs (Sheets.Additive (G.sheets (fibers A)))

def proj (p : (EtSite X).pt) : A.stalk p →+ fibers A p where
  toFun x _ := x
  map_zero' := rfl
  map_add' _ _ := rfl

def skyProj : A.sky.Hom (sky A) :=
  ⟨fun _ => G.mapAddHom (proj A), G.sheets_map _⟩

def unit : A.Hom (sky A) :=
  (skyProj A).comp A.coact

lemma extract_unit (p : X.GeomPt) (a : A.stalk p) :
    G.extract ((unit A).app p a) = proj A p a := by
  change G.extract (G.map (fun q => proj A q) (A.sheets.coact p a)) = _
  simp

lemma injective_unit (p : X.GeomPt) :
    Function.Injective ((unit A).app p) := by
  let q := ofPoint p.center
  have e : p.center = q.center := by simp [q]
  let g := Site.Gen.ofCenter e
  intro a b h
  refine ((Site.Gen.isIso_ofCenter e).act_bijective A.sheets).1 ?_
  replace h := congrArg (g.act (sky A).sheets) h
  rw [g.act_map (unit A).map, g.act_map (unit A).map] at h
  replace h := congrArg G.extract h
  rw [extract_unit, extract_unit] at h
  exact congrFun h ⟨_,rfl⟩

lemma split_sky : (sky A).SkySplit := by
  -- Same as AbSh.skySplit_sky
  refine ⟨⟨fun _ => G.mapAddHom (fun _ => G.extractAddHom), G.sheets_map _⟩, ?_⟩
  ext p x
  change G.map (fun _ => G.extract) ((G.sheets (fibers A)).coact p x) = x
  rw [G.coact_sheets]
  exact G.map_extract_dup x

lemma small_sky (h : ∀ x, Small.{u} (A.stalk x)) (p : X.GeomPt) :
    Small.{u} ((sky A).stalk p) := by
  let B := p.basis
  let U (i : B.Idx) : (EtSite X).Obj := Scheme.EtChart.of (B.map i)
  let F (i : B.Idx) := (EtSite X).Fam (fibers A) (U i)
  have hs (i) : Small.{u} (F i) := by
    let test : F i → (x : X) → (EtSite X).ptOver (U i) (ofPoint x) → A.stalk (ofPoint x) :=
      fun s x y => s (ofPoint x) y ⟨x,rfl⟩
    refine small_of_injective (f := test) ?_
    intro s t h
    funext z y hz
    obtain ⟨x,rfl⟩ := hz.down
    exact congrFun (congrFun h x) y
  let lift : (Σ i, F i) → G (fibers A) p :=
    fun w => G.germ (S := EtSite X) (U := U w.1) w.2 (B.pt w.1)
  refine small_of_surjective (f := lift) ?_
  intro a
  induction a using G.inductionOn with | _ V s x =>
    obtain ⟨i,f,hf,e⟩ := B.exists_factor x
    let g : U i ⟶ V := ⟨f,hf⟩
    obtain rfl : (EtSite X).map g p (B.pt i) = x := OverPoint.Lift.ext e
    exact ⟨⟨i,_⟩, G.germ_res s g _⟩

lemma small_H_step (A : AbSh.{1,v} (EtSite X))
    (h : ∀ x, Small.{u} (A.stalk x)) (j : ℤ)
    (ih : 0 < j → ∀ B : AbSh.{1, max 1 v} (EtSite X),
      (∀ x, Small.{u} (B.stalk x)) → Small.{u} (B.H (j-1))) :
    Small.{u} (A.H j) := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have := A.H_neg hj
    exact small_of_injective (f := fun _ => ()) (fun _ _ _ => Subsingleton.elim ..)
  · have := small_sections A h
    exact small_of_surjective A.hZero.surjective
  let f := unit A
  have s : AbSh.ShortExact f f.cokernelπ :=
    ⟨injective_unit A, f.cokernelπ_exact, f.cokernelπ_surjective⟩
  have := ih hj f.cokernel fun x => by
    have := small_sky A h x
    exact small_of_surjective (s.surj x)
  exact small_of_surjective
    (Cx.surj_of_exact_zero (s.les.left (sub_add_cancel j 1)) ((split_sky A).acyclic j hj))

lemma small_H_aux (A : AbSh.{1,max 1 v} (EtSite X)) (h : ∀ x, Small.{u} (A.stalk x))
    (j : ℤ) : Small.{u} (A.H j) := by
  induction j using (measure Int.toNat).wf.induction generalizing A with | _ j ih =>
    exact small_H_step A h j fun hj =>
      ih (j-1) (show (j-1).toNat < j.toNat by omega)

public lemma small_H (h : ∀ x, Small.{u} (A.stalk x)) (j : ℤ) :
    Small.{u} (A.H j) :=
  small_H_step A h j (fun _ B hB => small_H_aux B hB _)

end EtSite

public lemma Et.small_cohom (M : Type*) [AddCommGroup M] [Small.{u} M] (X : Scheme.{0})
    (j : ℤ) : Small.{u} (cohom M X j) := by
  let f := AbSh.single.toConst (EtSite X) 0 M
  let g := AbSh.single.fromConst (EtSite X) 0 M
  have := EtSite.small_H (AbSh.const (EtSite X) M) (fun _ => ‹Small.{u} M›) j
  have surj : Function.Surjective (f.rg.H j) := by
    intro y
    refine ⟨g.rg.H j y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp,
      AbSh.single.toConst_fromConst, CxSh.Hom.rg_id]
    simp
  exact small_of_surjective surj

end OAI.NumberTheory.Transcendence
