module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports.Localization
public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushCart
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushCart
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
/-!
# Compact supports: étale

For bounded below torsion sheaf complexes, pulled from the base.

The excision argument generalizes Deep/PBC/ProperBC;
there constant coefficients.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports
open CategoryTheory Limits AlgebraicGeometry
open EtSite (map cart)
open CxSh
universe l m n

/-- For compact supports, proper base change and integral BC
at a coefficient universe. -/
public class EtSetup : Prop where
  [pbc : EtProperBaseChange.{l}]
  [ibc : EtIntegralBC.{l}]

public theorem EtSetup.assemblyStep
    [EtProperBaseChange.{l}] [EtIntegralBC.{l}] : EtSetup.{l} := ⟨⟩

attribute [local instance] EtSetup.pbc EtSetup.ibc

variable {S T V : Scheme.{0}}

/-- Cartesian coefficients, with specified models of pullbacks on SFTs.
The flexibility gives definitional agreement with constant cohomology. -/
public structure EtCoeff (S : Scheme.{0}) where
  obj (X : SFT S) : CxSh.{_,l} (EtSite X.X)
  res {X Y} : (X ⟶ Y) → (obj Y).Arrow (obj X)
  base {X Y} (f : X ⟶ Y) : (res f).base = map f.hom
  comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) : (res f).comp (res g) = res (f ≫ g)
  pull {X Y} (f : X ⟶ Y) : (res f).IsPull
  bd (X) : (obj X).BoundedBelow
  tors (X) : (obj X).IsTorsion

namespace EtCoeff
open AlgebraicGeometry.SFT

section Excision
variable [EtSetup.{l}] (K : EtCoeff.{l} S)
  {X Y Z W : SFT S} {f : Y ⟶ X} {a : X.X ⟶ T}

lemma comp_lift {X Y : Scheme} (f : Y ⟶ X) [IsProper f]
    {A : CxSh.{_,l} (EtSite X)} (b : A.BoundedBelow)
    (h : ∀ ⦃k : Type⦄ [Field k] (x : X.pt k), ∃! y, f.pt y = x) :
    (map f).Compare A := by
  have : Surjective f := by
    constructor
    intro x
    obtain ⟨y,e,-⟩ := h ⟨X.fromSpecResidueField x⟩
    refine ⟨y.support, ?_⟩
    rw [← Scheme.pt.support_pt, e]
    exact Scheme.fromSpecResidueField_apply ..
  have : UniversallyInjective f := by
    apply ((tfae_universallyInjective f).out 1 2).mpr
    intro K _ g g' e
    exact congrArg Scheme.pt.hom
      ((h (f.pt ⟨g'⟩)).unique (show f.pt ⟨g⟩ = _ from Scheme.pt.ext e) rfl)
  have : LocallyQuasiFinite f :=
    .of_finite_preimage_singleton _ fun x =>
      (Set.finite_singleton x).preimage f.injective.injOn
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  exact EtIntegralBC.compare f b

@[expose] public def LiftAt (f : Y ⟶ X) (a : X.X ⟶ T) (p : T) : Prop :=
  ∀ ⦃k : Type⦄ [Field k] (x : X.X.pt k), a x.support = p → ∃! y, f.hom.pt y = x

omit [EtSetup.{l}] in
lemma res_sq (f : Y ⟶ X) {b : Y.X ⟶ T} (e : f.hom ≫ a = b) :
    map b = (map a).comp (K.res f).base := by rw [K.base, ← e, EtSite.map_comp]

lemma qiso_res [IsProper a] [IsProper f.hom] {b : Y.X ⟶ T}
    (e : f.hom ≫ a = b) (p : T.GeomPt) (l : LiftAt f a p.center) :
    (((K.res f).RpushOver (res_sq K f e)).app p).Qiso := by
  subst b
  -- X', Y' fibers
  let j := pullback.fst a p.hom
  let g := pullback.snd f.hom j
  have s := IsPullback.of_hasPullback a p.hom
  have t := IsPullback.of_hasPullback f.hom j
  -- BC for Y' → X' over identity (g compares by field points)
  have e' : (Geom.id _).comp (map (g ≫ pullback.snd a p.hom)) =
      (map (pullback.snd a p.hom)).comp (map g) := by
    rw [Geom.id_comp, EtSite.map_comp]
  have h : Geom.BaseChange e' ((map j).pullCx (K.obj X)) := by
    intro q
    have hq : (EtSite _).IsCenter q := (isStrictCenter_field _).etCenter
    apply (Geom.qiso_bcArrow_app_iff _ hq hq).mpr
    apply comp_lift g ((K.bd X).imp fun _ h _ => h _)
    intro k _ x
    obtain ⟨y,hy,h'⟩ := l (j.pt x) (by
      change (pullback.fst a p.hom ≫ a) _ = _
      rw [s.w, Scheme.Hom.comp_apply]
      exact congrArg p.hom (Subsingleton.elim ..))
    exact ⟨_,t.ptLift_snd y x hy,fun z hz =>
      t.pt_ext ((h' _ ((t.pt_comm z).trans (congrArg j.pt hz))).trans (t.ptLift_fst ..).symm)
        (hz.trans (t.ptLift_snd ..).symm)⟩
  let u := (K.res f).Rpush _ _ (.id _) ((Geom.id_comp _).trans (res_sq K f (a := a) rfl))
  have hu : ((Geom.bcArrow (cart (t.paste_vert s)) _).comp u).Qiso := by
    have h' := (EtProperBaseChange.bc s (K.bd X) (K.tors X)).horiz h
    simp only [Geom.comp_id] at h'
    unfold Geom.bcArrow u
    rw [Arrow.Rpush_comp]
    simpa only [Geom.id_comp] using h'.arrow
      (((map (pullback.fst f.hom j)).pullCxArrow (K.obj Y)).comp (K.res f))
      (by rw [Arrow.comp_base,K.base,Geom.pullCxArrow_base,← EtSite.map_comp,t.w,EtSite.map_comp])
      (((map _).isPull_pullCxArrow _).comp (K.pull _))
  let q : (Sp p.Ω).GeomPt := ⟨p.idx, 𝟙 _⟩
  have hp : map p.hom q = p := congrArg (OverPoint.mk p.idx) (Category.id_comp _)
  rw [← hp]
  exact (EtProperBaseChange.bc (t.paste_vert s) (K.bd Y) (K.tors Y) q).cancel_left (hu q)

public lemma excision (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y)
    [IsProper i.hom] [IsProper f.hom] [IsProper g.hom] [IsProper j.hom]
    (s : g.hom ≫ i.hom = j.hom ≫ f.hom)
    (h : ∀ p, (LiftAt i (𝟙 _) p ∧ LiftAt j f.hom p) ∨
      (LiftAt f (𝟙 _) p ∧ LiftAt g i.hom p)) :
    Cx.IsCart (K.res i).rg (K.res f).rg (K.res g).rg (K.res j).rg := by
  have t : (K.res g).comp (K.res i) = (K.res j).comp (K.res f) := by
    rw [K.comp,K.comp,show g ≫ i = j ≫ f from SFT.Hom.ext s]
  have ht := K.res_sq i (Category.comp_id _)
  have hl := K.res_sq f (Category.comp_id _)
  have hr := K.res_sq g s
  have hb := K.res_sq j (a := f.hom) rfl
  refine Arrow.isCart_rg_of_leray t ht hl hr hb
    (Geom.leray_qiso _ (K.bd _)) (Geom.leray_qiso _ (K.bd _))
    (Geom.leray_qiso _ (K.bd _)) (Geom.leray_qiso _ (K.bd _)) (fun p => ?_)
  have w := fiber.sq_stalk (Arrow.RpushOver_square t ht hl hr hb) p
  rcases h p.center with h|h
  · exact .of_horiz w (K.qiso_res (Category.comp_id _) p h.1) (K.qiso_res rfl p h.2)
  · exact .of_vert w (K.qiso_res (Category.comp_id _) p h.1) (K.qiso_res s p h.2)

omit [EtSetup.{l}] in
public lemma LiftAt.closed {p : T} [IsClosedImmersion f.hom]
    (h : ∀ x, a x = p → x ∈ Set.range f.hom) : LiftAt f a p := by
  intro k _ x hx
  obtain ⟨g,e⟩ := IsClosedImmersion.exists_lift_of_reduced x.hom f.hom
    (by rintro _ ⟨z,rfl⟩; rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]; exact h _ hx)
  have e' : f.hom.pt ⟨g⟩ = x := Scheme.pt.ext e
  exact ⟨_,e',fun _ he => f.hom.pt_injective (he.trans e'.symm)⟩

public lemma excise {M N : X.CModel} (a : M.Ref N) :
    Cx.IsCart (K.res N.b).rg (K.res a.p.ofId).rg (K.res a.d.ofId).rg (K.res M.b).rg := by
  have : IsProper a.p.ofId.hom := a.p.ofId.x_proper_iff.mp (a.p.proper_of_proper)
  have : IsProper a.d.ofId.hom := a.d.ofId.x_proper_iff.mp (a.d.proper_of_proper)
  apply K.excision _ _ _ _ a.boundary.symm
  intro p
  by_cases hp : p ∈ Set.range N.b.hom
  · exact .inl ⟨.closed (by simpa), .closed (fun x h => by subst p; rw [a.range_b]; exact hp)⟩
  refine .inr ⟨?_, fun _ _ _ h => (hp ⟨_,h⟩).elim⟩
  intro k _ x hx
  change x.support = p at hx
  subst p
  obtain ⟨x,rfl⟩ := (x.mem_range_pt_iff N.j.hom).mpr (by rw [N.pair.range]; exact hp)
  have b : IsPullback M.j.hom (𝟙 _) a.p.ofId.hom N.j.hom := a.pb
  refine ⟨M.j.hom.pt x, (b.pt_comm x).trans (by simp), fun y h => ?_⟩
  have e := b.ptLift_snd y x h
  have e : b.ptLift y x h = x := by generalize b.ptLift y x h = z at *; simpa using e
  exact (b.ptLift_fst y x h).symm.trans (congrArg M.j.hom.pt e)

end Excision

@[expose] public section

variable {X X' X'' : SFT S} {Y Y' : SFT T} {Z : SFT V}
  (K : EtCoeff.{l} S)

lemma res_id (X : SFT S) : K.res (𝟙 X) = .id _ :=
  (K.pull (𝟙 X)).cancel (by simp [K.base]; rfl) (by simp [K.comp])

/-- Compact support context with cartesian torsion coefficients. -/
@[implicit_reducible] def cpt [EtSetup.{l}] : CompactSupports S where
  abs X := (K.obj X).Rsections
  res f := (K.res f).rg
  res_id X := by rw [K.res_id,Arrow.rg_id]
  res_comp f g := by rw [← K.comp, Arrow.rg_comp]
  excise a := excise K a
  empty X _ := by
    have h (i) : Subsingleton ((K.obj X).Rsections.E i) := by
      constructor
      intro x y
      exact section_ext fun p => isEmptyElim p.center
    intro i; infer_instance

end
end EtCoeff

/-! ## Finite constant coefficients -/

@[expose] public section
open AlgebraicGeometry.SFT

@[implicit_reducible] def EtCoeff.const (S : Scheme.{0}) (A : Type) [AddCommGroup A] [Finite A] : EtCoeff S where
  obj X := Et.coeff A X.X
  res f := Arrow.const (map f.hom) (.id _)
  base _ := rfl
  comp f g := by
    rw [comp_hom, EtSite.map_comp]; rfl
  pull _ _ _ := Function.bijective_id
  bd _ := (Et.coeff_isGE _ _).boundedBelow
  tors _ := Et.coeff_isTorsion (fun x => isOfFinAddOrder_of_finite x) _

variable [EtSetup.{0}]

/-- Compact supports, étale realization. -/
@[implicit_reducible] def et (S : Scheme.{0}) (A : Type) [AddCommGroup A] [Finite A] : CompactSupports S :=
  { (EtCoeff.const S A).cpt with
    abs X := Et.cochain A X.X
    res f := Et.pull A f.hom }

variable {A B D : Type} [AddCommGroup A] [Finite A]
  [AddCommGroup B] [Finite B] [AddCommGroup D] [Finite D]
  {X : SFT S} {Y : SFT T} {Z : SFT V}
  {u : S ⟶ T} {v : T ⟶ V} {w : S ⟶ V}

attribute [local irreducible] CxSh.Arrow.rg

omit [Finite A] [Finite B] [Finite D] [EtSetup.{0}] in
lemma const_comp (u : S ⟶ T) (v : T ⟶ V) (ρ : B →+ A) (σ : D →+ B) :
    ((Arrow.const (map u) (Cx.single.map 0 ρ)).rg).comp
      ((Arrow.const (map v) (Cx.single.map 0 σ)).rg) =
    (Arrow.const (map (u ≫ v)) (Cx.single.map 0 (ρ.comp σ))).rg := by
  rw [← Arrow.rg_comp, EtSite.map_comp]; rfl

def etTr (u : S ⟶ T) (ρ : B →+ A) : Tr u (et S A) (et T B) where
  res f := (Arrow.const (map f.hom) (Cx.single.map 0 ρ)).rg
  square f g a b h := by
    exact (const_comp a.hom f.hom (.id _) ρ).trans
      ((congrArg (fun k => (Arrow.const (map k) (Cx.single.map 0 ρ)).rg) h).trans
      (const_comp g.hom b.hom ρ (.id _)).symm)

lemma etTr_res (ρ : B →+ A) (f : XHom u X Y) :
    (etTr u ρ).res f = (Et.post X.X ρ).comp (Et.pull B f.hom) :=
  (Et.rg_post_pull ρ f.hom).symm

lemma etTr_seq {ρ : B →+ A} {σ : D →+ B} {τ : D →+ A}
    (e : u ≫ v = w) (h : ρ.comp σ = τ) :
    Tr.Seq (etTr u ρ) (etTr v σ) (etTr w τ) := by
  refine ⟨e, ?_⟩
  intro X Y Z f g k r
  subst τ
  exact (const_comp f.hom g.hom ρ σ).trans
    (congrArg (fun i => (Arrow.const (map i) (Cx.single.map 0 (ρ.comp σ))).rg) r)

abbrev etCoeff (S : Scheme.{0}) (ρ : B →+ A) := etTr (𝟙 S) ρ
abbrev etBC (u : S ⟶ T) (A : Type) [AddCommGroup A] [Finite A] := etTr u (.id A)

lemma etBC_res (f : XHom u X Y) : (etBC u A).res f = Et.pull A f.hom := rfl
lemma etBC_id : etBC (𝟙 S) A = (et S A).id := rfl

lemma etCoeff_resId (S : Scheme.{0}) (ρ : B →+ A) (X : SFT S) :
    (etCoeff S ρ).res (Hom.x (𝟙 X)) = Et.post X.X ρ := by
  rw [etTr_res]
  simp

lemma etBC_seq (e : u ≫ v = w) :
    Tr.Seq (etBC u A) (etBC v A) (etBC w A) :=
  etTr_seq e rfl

lemma bijective_etBC {s : S} {t : T}
    (hs : IsStrictCenter s) (ht : IsStrictCenter t) (e : u s = t)
    (A : Type) [AddCommGroup A] [Finite A]
    [Y.Compactifiable] (c : Cart u X Y) (i : ℤ) :
    Function.Bijective ((etBC u A).pull c.x i) :=
  Tr.bijective_cart (etBC u A) (fun d => by
    rw [etBC_res]
    exact EtProperBaseChange.qiso d.pb ht hs e (fun x => isOfFinAddOrder_of_finite x)) c i

lemma bijective_etBC_algClosed {k l : Type} [Field k] [Field l]
    [IsAlgClosed k] [IsAlgClosed l]
    {u : Sp k ⟶ Sp l} {X : SFT (Sp k)} {Y : SFT (Sp l)}
    (A : Type) [AddCommGroup A] [Finite A]
    [Y.Compactifiable] (c : Cart u X Y) (i : ℤ) :
    Function.Bijective ((etBC u A).pull c.x i) :=
  bijective_etBC (isStrictCenter_field default) (isStrictCenter_field _) rfl A c i
end
end OAI.NumberTheory.Transcendence.PeriodRelations.CompactSupports
