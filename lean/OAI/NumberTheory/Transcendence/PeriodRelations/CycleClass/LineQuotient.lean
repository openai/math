module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Projectivization
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Resolution

import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth

/-!
# Line quotients and projectivizations; extensions of bundles

Proof of ProjectiveBundles. After twisting, write our bundle as a quotient of a finite
free module. Cut out its projectivization in standard projective space by
the corresponding relative linear equations (vanishing on the kernel).
The universal property itself implies local triviality.
-/
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open Function Topology Filter

public theorem os_local {X : Scheme.{0}} (x : X) : IsLocalRing (X.𝒪 x) :=
  inferInstanceAs (IsLocalRing (X.Os x))

attribute [local instance] os_local

namespace SES

variable {X : Scheme.{0}} {A B C : SheafM X} {i : A.Hom B} {p : B.Hom C}

public lemma split (h : SES i p) (x : X) (hc : C.VBAt x) :
    ∃ f, (A.prod C).HomRegAt B x f ∧ ∀ᶠ y in 𝓝 x, Bijective (f y) := by
  have := hc.free
  obtain ⟨t, ht⟩ := Module.projective_lifting_property (p x) .id (h.surj x)
  obtain ⟨s,hs,rfl⟩ := hc.fpAt.exists_homRegAt t
  refine ⟨fun y => (i y).coprod (s y), ?_, ?_⟩
  · apply hs.mono
    intro y hy z hz
    exact (i.regAt ((A.fst C).regAt hz)).add (hy ((A.snd C).regAt hz))
  · apply (hc.ftAt.eventually_eq ((p.homRegAt x).comp hs) (C.homRegAt_id x) ht).mono
    intro y hy
    exact ((h.exact y).splitSurjectiveEquiv (h.inj y) ⟨_,hy⟩).1.symm.bijective

public lemma vb_middle (h : SES i p) (ha : A.VB) (hc : C.VB) : B.VB := by
  intro x
  obtain ⟨f,hf,he⟩ := h.split x (hc x)
  exact ((ha x).prod (hc x)).of_bijective hf he

private lemma vb_fst (x : X) (h : (A.prod C).VBAt x) (hc : C.VBAt x) :
    A.VBAt x := by
  have := h.finite
  have := h.free
  have := Module.Finite.of_surjective (A.fst C x) fun a => ⟨⟨a,0⟩,rfl⟩
  have := Module.Projective.of_split (A.inl C x) (A.fst C x) rfl
  have : Module.Free (X.𝒪 x) (A x) := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (X.𝒪 x) (A x)
  let F := X.𝒪.free (Module.Free.ChooseBasisIndex (X.𝒪 x) (A x))
  have hF : F.VBAt x := X.𝒪.vb_free _ x
  obtain ⟨g,hg,hx⟩ := hF.fpAt.exists_homRegAt (N := A) b.repr.symm.toLinearMap
  have hg' : (F.prod C).HomRegAt (A.prod C) x (fun y => (g y).prodMap .id) := by
    apply hg.mono
    intro y hy z hz
    rw [ModSh.regAt_prod_iff] at hz ⊢
    exact ⟨hy hz.1,hz.2⟩
  apply hF.of_bijective hg
  refine (h.fpAt.eventually_bijective (hF.prod hc).ftAt hg' ?_).mono fun y hy =>
    ((Prod.map_bijective (f := g y) (g := id (α := C y))).mp hy).1
  rw [hx]
  change Bijective (Prod.map b.repr.symm (id (α := C x)))
  exact Prod.map_bijective.mpr ⟨b.repr.symm.bijective, bijective_id⟩

public lemma vb_left (h : SES i p) (hb : B.VB) (hc : C.VB) : A.VB := by
  intro x
  obtain ⟨f,hf,he⟩ := h.split x (hc x)
  obtain ⟨g,hg,he'⟩ := hf.exists_inverse he
  exact vb_fst x ((hb x).of_bijective hg (he'.mono fun y hy =>
    ⟨hy.2.injective,hy.1.surjective⟩)) (hc x)

public lemma rank (h : SES i p) (ha : A.VB) (hc : C.VB) (x : X) :
    Module.finrank (X.𝒪 x) (B x) =
      Module.finrank (X.𝒪 x) (A x) + Module.finrank (X.𝒪 x) (C x) := by
  obtain ⟨f,_,he⟩ := h.split x (hc x)
  have := (ha x).finite
  have := (hc x).finite
  have := (ha x).free
  have := (hc x).free
  exact (LinearEquiv.ofBijective _ he.self_of_nhds).finrank_eq.symm.trans Module.finrank_prod

public lemma rank_middle (h : SES i p) {m n} (ha : A.VBOfRank m) (hc : C.VBOfRank n) :
    B.VBOfRank (m + n) := by
  rw [ModSh.vbOfRank_iff_vb_finrank] at *
  refine ⟨h.vb_middle ha.1 hc.1, fun x => ?_⟩
  rw [h.rank ha.1 hc.1, ha.2, hc.2]

public lemma rank_left (h : SES i p) {m n} (hb : B.VBOfRank (m + n)) (hc : C.VBOfRank n) :
    A.VBOfRank m := by
  rw [ModSh.vbOfRank_iff_vb_finrank] at *
  have ha := h.vb_left hb.1 hc.1
  refine ⟨ha, fun x => ?_⟩
  simpa [hb.2, hc.2] using (h.rank ha hc.1 x).symm

end SES

@[expose] public section
variable {X Y T P R : Scheme.{0}} {E : SheafM X}
  {f : T ⟶ X} {π : P ⟶ X} {M : T.Line} {L : P.Line}

namespace LineQuotient

lemma gen_on (q : LineQuotient E f M) (x : T) {s : Set (E (f x))}
    (hs : Submodule.span (X.𝒪 (f x)) s = ⊤) :
    ∃ m ∈ s, IsUnit (show T.𝒪 x from q.u x m) := by
  by_contra! h
  have hc : (⊤ : Submodule (X.𝒪 (f x)) (E (f x))) ≤
      Submodule.comap (q.u x) (IsLocalRing.maximalIdeal (T.𝒪 x)) :=
    hs ▸ Submodule.span_le.mpr h
  obtain ⟨m,hm⟩ := q.gen x
  exact hc (show m ∈ _ from trivial) hm

def ofHom {A : X.Line} (a : E.Hom A.toMod) (ha : ∀ x, Surjective (a x)) :
    LineQuotient E (𝟙 X) A where
  u := (.schemeId E : ModSh.Map ..).postcomp a
  gen x := by
    obtain ⟨m,hm⟩ := ha x (1 : X.𝒪 x)
    exact ⟨m, ⟨1,hm.symm⟩⟩

def comp (q : LineQuotient E f M) {g : X ⟶ Y} {F : SheafM Y}
    (a : ModSh.Map g.map𝒪 F E)
    (ha : ∀ x, Submodule.span (X.𝒪 x) (Set.range (a x)) = ⊤) :
    LineQuotient F (f ≫ g) M where
  u := q.u.schemeComp a
  gen x := by
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := q.gen_on x (ha _)
    exact ⟨m,hm⟩

def precomp (q : LineQuotient E f M) {F : SheafM X}
    (a : F.Hom E) (ha : ∀ x, Surjective (a x)) :
    LineQuotient F f M where
  u := q.u.precomp a
  gen x := by
    obtain ⟨m,hm⟩ := q.gen x
    obtain ⟨m,rfl⟩ := ha _ m
    exact ⟨m,hm⟩

lemma surj (q : LineQuotient E f M) (x : T) : Surjective (q.u.fromPull x) := by
  intro a
  change T.Os x at a
  obtain ⟨m,hm⟩ := q.gen x
  obtain ⟨r,hr⟩ := (dvd_iff_exists_eq_mul_left).mp (hm.dvd (a := a))
  refine ⟨(show T.𝒪 x from r) • f.map𝒪.unitMod E x m, ?_⟩
  rw [map_smul, ModSh.Map.fromPull_unitMod]
  exact hr.symm

lemma Factors.iso {q : LineQuotient E π L} {r : LineQuotient E f M} {t : T ⟶ P}
    (h : q.Factors r t) : (t.lineMap L).Isomorphic M := by
  obtain ⟨_,a,e,_⟩ := h
  exact LineBundle.isomorphic_iff.mpr ⟨a,e⟩

end LineQuotient

lemma line_rank (L : X.Line) : L.toMod.VBOfRank 1 := by
  refine ModSh.vbOfRank_iff_vb_finrank.mpr ⟨L.vb, fun x => ?_⟩
  exact Module.finrank_self _

namespace Projectivizes

lemma lift (h : Projectivizes E π L) (r : LineQuotient E f M) :
    ∃ t : T ⟶ P, t ≫ π = f ∧ (t.lineMap L).Isomorphic M := by
  obtain ⟨_,hq⟩ := h
  obtain ⟨t,ht⟩ := (hq _ _ _ r).exists
  exact ⟨t,ht.1,ht.iso⟩

lemma kernel (h : Projectivizes E π L) {n} (he : E.VBOfRank (n+1)) :
    ∃ (F : SheafM P) (_ : F.VBOfRank n) (i : F.Hom (π.map𝒪.pullMod E))
      (p : (π.map𝒪.pullMod E).Hom L.toMod), SES i p := by
  obtain ⟨q,_⟩ := h
  have s := SES.ker q.surj
  exact ⟨_,s.rank_left (pullrk π he) (line_rank L),_,_,s⟩

end Projectivizes

namespace LineQuotient

variable {q : LineQuotient E π L} {r : LineQuotient E f M} {t : T ⟶ P}

def pull (q : LineQuotient E π L) (t : T ⟶ P) :
    LineQuotient E (t ≫ π) (t.lineMap L) where
  u := (t.map𝒪.mapLine L).schemeComp q.u
  gen x :=
    let ⟨m,hm⟩ := q.gen (t x)
    ⟨m,hm.map (t.mapOs x)⟩

lemma factors_iff :
    q.Factors r t ↔ t ≫ π = f ∧ ∃ a : T.Rawˣ,
      ∀ s, a.val * t.rawMap (q.eval s) = r.eval s := by
  refine ⟨by rintro ⟨w,a,_,h⟩; exact ⟨w,a,h⟩, ?_⟩
  rintro ⟨rfl,a,h⟩
  refine ⟨rfl,a,LineBundle.ext_unit (fun x => ?_),h⟩
  obtain ⟨m,hm⟩ := r.gen x
  obtain ⟨s,hs,rfl⟩ := E.exists_regAt m
  refine ⟨r.eval s, ?_, r.u.regAt hs, hm⟩
  rw [← h]
  exact LineBundle.regAt_principal_mul.mpr ((q.pull t).u.regAt hs)

lemma factors_pull (q : LineQuotient E π L) (t : T ⟶ P) :
    q.Factors (q.pull t) t :=
  factors_iff.mpr ⟨rfl, 1, fun _ => one_mul _⟩

lemma Factors.comp_iff (h : q.Factors r t)
    {k : R ⟶ X} {N : R.Line} {b : LineQuotient E k N} (v : R ⟶ T) :
    q.Factors b (v ≫ t) ↔ r.Factors b v := by
  obtain ⟨w,a,ha⟩ := factors_iff.mp h
  let u : R.Rawˣ := Units.map v.rawMap.toMonoidHom a
  have e (s) :
      (u : R.Raw) * (v ≫ t).rawMap (q.eval s) = v.rawMap (r.eval s) := by
    rw [Scheme.Hom.comp_rawMap, ← ha, map_mul]; rfl
  rw [factors_iff,factors_iff,Category.assoc,w]
  apply and_congr_right
  intro _
  rw [(Equiv.mulRight u).symm.exists_congr_left]
  simp [mul_assoc, e, -Scheme.Hom.comp_rawMap]

end LineQuotient

variable {ι : Type}

/-- Regular basis along a subset. -/
structure OnFrame (s : ι → E.Raw) (U : Set X) : Prop where
  reg (i : ι) : E.RegOn U (s i)
  basis (x : X) (hx : x ∈ U) : ∃ b : Module.Basis ι (X.𝒪 x) (E x), ∀ i, b i = s i x

namespace OnFrame

variable {s : ι → E.Raw} {U : Set X} (h : OnFrame s U) (hf : Set.range f ⊆ U)

lemma span (x : X) (hx : x ∈ U) (h : OnFrame s U) :
    Submodule.span (X.𝒪 x) (Set.range fun i => s i x) = ⊤ := by
  obtain ⟨b,hb⟩ := h.basis x hx
  rw [← funext hb, b.span_eq]

include h hf

lemma pull {F : SheafM T} (u : ModSh.Map f.map𝒪 E F) (hu : u.IsBC) :
    OnFrame (fun i => u.rawMap (s i)) Set.univ where
  reg i _ _ := u.regAt (h.reg i (hf ⟨_,rfl⟩))
  basis x _ :=
    let ⟨b,hb⟩ := h.basis _ (hf ⟨x,rfl⟩)
    ⟨_, fun i => ((hu x).basis_apply b i).trans (congrArg _ (hb i))⟩

lemma gen (q : LineQuotient E f M) : M.Generates (fun i => q.eval (s i)) where
  reg i x := q.u.regAt (h.reg i (hf ⟨_,rfl⟩))
  exists_isUnit x := by
    obtain ⟨_,⟨i,rfl⟩,e⟩ := q.gen_on x (h.span _ (hf ⟨_,rfl⟩))
    exact ⟨i,e⟩

lemma exists_map {F : SheafM T} {v : ι → F.Raw} (hv : ∀ i, F.RegOn Set.univ (v i)) :
    ∃ u : ModSh.Map f.map𝒪 E F, ∀ i, u.rawMap (s i) = v i := by
  let a := f.map𝒪.unitMod E
  have hs := h.pull hf a (f.map𝒪.isBC_unitMod E)
  choose b hb using fun x => hs.basis x trivial
  let g x := (b x).constr (T.𝒪 x) (fun i => v i x)
  have e (i) : (fun x => g x (a.rawMap (s i) x)) = v i := by
    funext x
    rw [← hb x i, Module.Basis.constr_basis]
  have hg : (f.map𝒪.pullMod E).HomRegOn F Set.univ g :=
    ModSh.homRegOn_of_span hs.reg (fun x hx => hs.span x hx)
      (fun i => by rw [e]; exact hv i)
  exact ⟨a.postcomp hg.hom, e⟩

lemma exists_quot {v : ι → T.Raw} (hv : M.Generates v) :
    ∃ q : LineQuotient E f M, ∀ i, q.eval (s i) = v i := by
  obtain ⟨u,e⟩ := h.exists_map hf (F := M.toMod) (v := v) fun i x _ => hv.reg i x
  refine ⟨⟨u, fun x => ?_⟩,e⟩
  obtain ⟨i,hi⟩ := hv.exists_isUnit x
  refine ⟨s i _, ?_⟩
  rw [← e i] at hi
  exact hi

lemma factors_iff {q : LineQuotient E π L} {r : LineQuotient E f M} {t : T ⟶ P}
    (e : t ≫ π = f) :
    q.Factors r t ↔ ∃ a : T.Rawˣ, ∀ i, a.val * t.rawMap (q.eval (s i)) = r.eval (s i) := by
  rw [LineQuotient.factors_iff, and_iff_right e]
  subst f
  apply exists_congr
  intro a
  refine ⟨fun w i => w _, fun w z => ?_⟩
  funext x
  let u : E ((t ≫ π) x) →ₛₗ[(t ≫ π).map𝒪 x] M.toMod x :=
    (show T.𝒪 x from a.val x) • (q.pull t).u x
  obtain ⟨b,hb⟩ := h.basis _ (hf ⟨x,rfl⟩)
  have : u = r.u x := b.ext fun i => by
    rw [hb]; exact congrFun (w i) x
  exact DFunLike.congr_fun this (z _)

lemma factors_coords {q : LineQuotient E π L} {p : P ⟶ PSpace ι}
    (hq : ∀ i, q.eval (s i) = p.rawMap (PSpace.X i))
    {r : LineQuotient E f M} {t : T ⟶ P} (e : t ≫ π = f) :
    q.Factors r t ↔ t ≫ p = (h.gen hf r).hom := by
  rw [h.factors_iff hf e, eq_comm, LineBundle.Generates.hom_eq_iff]
  simp [hq, PSpace.HasCoords]

open Limits

lemma chart (hp : Projectivizes E π L) :
    ∃ t : T ⨯ PSpace ι ⟶ P, IsPullback t prod.fst π f ∧
      (t.lineMap L).Isomorphic (Scheme.Hom.lineMap prod.snd (PSpace.O1 ι)) := by
  obtain ⟨q,hq⟩ := hp
  have hi : Set.range (prod.fst ≫ f : T ⨯ PSpace ι ⟶ X) ⊆ U := by
    rintro _ ⟨x,rfl⟩; exact hf ⟨_,rfl⟩
  obtain ⟨r,hr⟩ := h.exists_quot hi (PSpace.generates_pull_X prod.snd)
  obtain ⟨t,ht⟩ := (hq _ _ _ r).exists
  refine ⟨t, ?_, ht.iso⟩
  apply IsPullback.mk' ht.1
  · intro S a b e e'
    have h₁ := (ht.comp_iff a).mp (q.factors_pull _)
    have h₂ : r.Factors (q.pull (a ≫ t)) b := (ht.comp_iff b).mp (e ▸ q.factors_pull _)
    have hu : Set.range ((a ≫ t) ≫ π) ⊆ U := by
      rw [← h₁.1]; rintro _ ⟨x,rfl⟩; exact hi ⟨_,rfl⟩
    apply prod.hom_ext e'
    exact ((h.factors_coords hu hr h₁.1).mp h₁).trans
      ((h.factors_coords hu hr h₂.1).mp h₂).symm
  · intro S a b e
    have hu : Set.range (a ≫ π) ⊆ U := by
      rw [e]; rintro _ ⟨x,rfl⟩; exact hf ⟨_,rfl⟩
    refine ⟨prod.lift b (h.gen hu (q.pull a)).hom,
      (hq ..).unique ?_ (q.factors_pull a), prod.lift_fst ..⟩
    rw [ht.comp_iff, h.factors_coords hu hr (by rw [← Category.assoc, prod.lift_fst, e])]
    exact prod.lift_snd ..

end OnFrame

lemma Projectivizes.family {n} (h : Projectivizes E π L) (he : E.VBOfRank n) :
    FamilySpace π n L := by
  intro x
  obtain ⟨U,hU,hfr⟩ := he x
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨s,hs,hb⟩ := ModSh.freeOn_iff_basis.mp (hfr.mono hV)
  exact ⟨⟨V,ho⟩,hx,fun _ _ hi => (OnFrame.mk hs hb).chart hi h⟩

open Limits

lemma projectivizes_trivial (he : E.FreeOn Set.univ ι) :
    Projectivizes E (prod.fst : X ⨯ PSpace ι ⟶ X) (PSpace.relO1 X ι) := by
  obtain ⟨s,hs,hb⟩ := ModSh.freeOn_iff_basis.mp he
  have h := OnFrame.mk hs hb
  obtain ⟨q,hq⟩ := h.exists_quot (f := prod.fst) (Set.subset_univ _)
    (PSpace.generates_pull_X prod.snd)
  refine ⟨q, fun T f M r => ?_⟩
  refine ⟨prod.lift f (h.gen (Set.subset_univ _) r).hom,
    (h.factors_coords (Set.subset_univ _) hq (prod.lift_fst ..)).mpr (prod.lift_snd ..),
    fun t ht => ?_⟩
  exact prod.hom_ext (ht.1.trans (prod.lift_fst ..).symm)
    (((h.factors_coords (Set.subset_univ _) hq ht.1).mp ht).trans (prod.lift_snd ..).symm)

def LineQuotient.twist (q : LineQuotient E f M) (K : X.Line) :
    LineQuotient (E.twist K) f (f.lineMap K * M) where
  u := q.u.twist K
  gen := q.gen

def LineQuotient.untwist {K : X.Line} (q : LineQuotient (E.twist K) f M) :
    LineQuotient E f (f.lineMap K⁻¹ * M) where
  u := {
    stalk := q.u.stalk
    good := Sheets.map_pull_iff.mpr fun _ _ h => (q.u.twist K⁻¹).regAt
      (ModSh.twist_twist_regAt.mpr (by simpa using h))
  }
  gen := q.gen

lemma Projectivizes.twist (h : Projectivizes E π L) (K : X.Line) :
    Projectivizes (E.twist K) π (π.lineMap K * L) := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q.twist K, fun _ _ _ r => (existsUnique_congr ?_).mp (hq _ _ _ r.untwist)⟩
  intro t
  rw [LineQuotient.factors_iff, LineQuotient.factors_iff]
  rfl

variable {B : SheafM X}

lemma exists_desc {F : SheafM T} {p : B.Hom E} (hp : ∀ x, Surjective (p x))
    (u : ModSh.Map f.map𝒪 B F)
    (hu : ∀ x, LinearMap.ker (p (f x)) ≤ LinearMap.ker (u x)) :
    ∃ v : ModSh.Map f.map𝒪 E F, v.precomp p = u := by
  choose g hg using fun x => QC.exists_desc_of_ker_le (hp _) (hu x)
  refine ⟨⟨g,Sheets.map_pull_iff.mpr ?_⟩, ?_⟩
  · intro x t ht
    obtain ⟨b,hb⟩ := hp _ (t _)
    obtain ⟨s,hs,rfl⟩ := B.exists_regAt b
    refine (u.regAt hs).congr ?_
    apply ((f.continuous.tendsto x).eventually ((p.regAt hs).eventuallyEq ht hb)).mono
    intro y hy
    exact (DFunLike.congr_fun (hg y) _).symm.trans (congrArg _ hy)
  · exact ModSh.Map.ext (funext hg)

namespace LineQuotient

variable (p : B.Hom E) (hp : ∀ x, Surjective (p x))

lemma desc (q : LineQuotient B f M)
    (hq : ∀ x, LinearMap.ker (p (f x)) ≤ LinearMap.ker (q.u x)) :
    ∃ r : LineQuotient E f M, r.precomp p hp = q := by
  obtain ⟨u,hu⟩ := q
  obtain ⟨v,rfl⟩ := exists_desc hp u hq
  refine ⟨⟨v,fun x => ?_⟩,rfl⟩
  obtain ⟨m,hm⟩ := hu x
  exact ⟨p _ m,hm⟩

lemma precomp_factors_iff (q : LineQuotient E π L) (r : LineQuotient E f M) (t : T ⟶ P) :
    (q.precomp p hp).Factors (r.precomp p hp) t ↔ q.Factors r t := by
  rw [factors_iff,factors_iff]
  refine and_congr_right fun _ => exists_congr fun _ => ⟨fun h => ?_, fun h s => h (p.rawMap s)⟩
  have surj : Surjective p.rawMap := Surjective.piMap hp
  exact surj.forall.mpr h

lemma kernel_le {q : LineQuotient B π L} {r : LineQuotient E f M} {t : T ⟶ P}
    (h : q.Factors (r.precomp p hp) t) (x : T) :
    LinearMap.ker (p ((t ≫ π) x)) ≤ LinearMap.ker ((q.pull t).u x) := by
  obtain ⟨rfl,a,e⟩ := factors_iff.mp h
  intro b hb
  obtain ⟨s,_,rfl⟩ := B.exists_regAt b
  apply (Pi.isUnit_iff.mp a.isUnit x).mul_right_eq_zero.mp
  exact (congrFun (e s) x).trans ((congrArg (r.u x) hb).trans (map_zero _))

end LineQuotient
end

variable {X P : Scheme.{0}} {B E : SheafM X} {π : P ⟶ X} {L : P.Line}

open Scheme.IdealSheafData

lemma fgAt_image (he : E.FT) (a : ModSh.Map π.map𝒪 E L.toMod) (x : P) :
    FGAt x (fun y => Ideal.span (Set.range (a y))) := by
  obtain ⟨ι,_,U,hU,hg⟩ := he (π x)
  obtain ⟨s,hs,hsp⟩ := ModSh.genOn_iff_span.mp hg
  obtain ⟨u,hu⟩ := L.exists_frame' x
  apply (fgAt_span fun i => hu.frame_iff'.mp
    (a.regAt (hs i (mem_of_mem_nhds hU)))).congr
  filter_upwards [(π.continuous.tendsto x) hU] with y hy
  have hunit := Pi.isUnit_iff.mp (u⁻¹).isUnit y
  apply eq_of_forall_ge_iff
  intro I
  rw [Ideal.span_le,Ideal.span_le]
  constructor
  · intro h
    have hle : (⊤ : Submodule (X.𝒪 (π y)) (E (π y))) ≤ Submodule.comap (a y) I := by
      rw [← hsp _ hy,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact (Submodule.smul_mem_iff_of_isUnit I hunit).mp (h ⟨i,rfl⟩)
    rintro _ ⟨m,rfl⟩
    exact hle (show m ∈ _ from trivial)
  · rintro h _ ⟨i,rfl⟩
    exact I.mul_mem_left _ (h ⟨_,rfl⟩)

lemma quotient_pb (p : B.Hom E) (hp : ∀ x, Surjective (p x))
    (hk : p.ker.mod.FT) (h : Projectivizes B π L) :
    ∃ (Q : Scheme.{0}) (i : Q ⟶ P), IsClosedImmersion i ∧
      Projectivizes E (i ≫ π) (i.lineMap L) := by
  obtain ⟨q,hq⟩ := h
  let I := ofStalk _ fun x => (fgAt_image hk (q.u.precomp p.ker.subtype) x).qcAt
  have test {T : Scheme.{0}} (t : T ⟶ P) :
      I.subschemeι.ker ≤ t.ker ↔
        ∀ x, LinearMap.ker (p ((t ≫ π) x)) ≤ LinearMap.ker ((q.pull t).u x) := by
    rw [ker_subschemeι,Scheme.Hom.le_ker_iff_stalk]
    unfold I
    rw [stalk_ofStalk]
    refine forall_congr' fun x => ?_
    rw [Ideal.span_le]
    exact ⟨fun e m hm => e ⟨⟨m,hm⟩,rfl⟩, by rintro e _ ⟨m,rfl⟩; exact e m.2⟩
  obtain ⟨r,hr⟩ := (q.pull I.subschemeι).desc p hp ((test _).mp le_rfl)
  refine ⟨_, I.subschemeι, inferInstance, r, fun T f M u => ?_⟩
  obtain ⟨t,ht,hu⟩ := hq _ _ _ (u.precomp p hp)
  have iff (s) : r.Factors u s ↔ q.Factors (u.precomp p hp) (s ≫ I.subschemeι) := by
    rw [(q.factors_pull _).comp_iff, ← hr, LineQuotient.precomp_factors_iff]
  have hle := (test t).mpr (LineQuotient.kernel_le p hp ht)
  refine ⟨IsClosedImmersion.lift _ _ hle, ?_, fun s hs => ?_⟩
  · dsimp only
    rw [iff, IsClosedImmersion.lift_fac]; exact ht
  · rw [← cancel_mono I.subschemeι, IsClosedImmersion.lift_fac]
    exact hu _ ((iff s).mp hs)

public lemma FamilySpace.smooth_pb {n} (h : FamilySpace π n L) : Smooth π := by
  have hLocal (P : MorphismProperty Scheme.{0}) [HasRingHomProperty P RingHom.Smooth] :
      IsZariskiLocalAtTarget P := inferInstance
  have := hLocal @Smooth.{0}
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @AlgebraicGeometry.Smooth.{0}) (f := π) (fun x => ?_)
  obtain ⟨U,hx,hU⟩ := h x
  obtain ⟨t,ht,_⟩ := hU _ U.ι (by simp)
  refine ⟨U,hx,?_⟩
  rw [← (isPullback_morphismRestrict π U).flip.isoIsPullback_hom_snd _ _ ht]
  infer_instance

/-- An ample base admits projectivizations of vector bundles; these are
projective in the global sense. -/
lemma exists_projectivizes (he : E.VB) {A : X.Line} (hA : A.IsAmple) :
    ∃ (P : Scheme.{0}) (π : P ⟶ X) (L : P.Line),
      IsProjective π ∧ Projectivizes E π L := by
  have := hA.compactSpace
  obtain ⟨r,hr⟩ := (hA.eventually_generated he.fp.qc he.ft).exists
  obtain ⟨n,p,hp⟩ := free_cover (he.ft.twist _) hr
  obtain ⟨Q,i,hi,h⟩ := quotient_pb p hp
    ((SES.ker hp).vb_left (X.𝒪.vb_free _) (he.twist _)).ft
    (projectivizes_trivial (X.𝒪.freeOn_free _ _))
  have e := h.twist (A^r)⁻¹
  rw [ModSh.twist_twist, inv_mul_cancel, ModSh.twist_one] at e
  refine ⟨_,_,_,⟨Fin n,inferInstance,i ≫ Limits.prod.snd,?_⟩,e⟩
  rwa [← Limits.prod.comp_lift, Limits.prod.lift_fst_snd, Category.comp_id]

public theorem ProjectiveBundles.assemblyStep : ProjectiveBundles where
  exists_pb X _ E _ he := by
    obtain ⟨_,hA⟩ := IsQuasiProjective.exists_isAmple X.π
    obtain ⟨P,π,L,hp,h⟩ := exists_projectivizes he.vb hA
    have := IsProjective.isProper π
    have : IsSFT (π ≫ X.π) := .mk
    have hf := h.family he
    exact ⟨⟨P,π ≫ X.π⟩, ⟨π,rfl⟩, L, h,hf,hf.smooth_pb,hp⟩
  kernel h he := h.kernel he

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
