module

public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Acyclic
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushCart
public import OAI.NumberTheory.Transcendence.Deep.PBC.Cech
import OAI.NumberTheory.Transcendence.Geo.Topos.SemiDescent
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore

/-!
# Étale proper base change

This finishes the theorem using line specialization, Chow reduction,
and local computations. It also proves excision and Čech descent.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence
namespace Deep.PBC

open CategoryTheory Limits AlgebraicGeometry
open EtSite (map cart)

universe u
variable {X Y X' Y' X'' Y'' : Scheme.{0}}
  {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}
  {j' : X'' ⟶ X'} {g' : X'' ⟶ Y''} {i' : Y'' ⟶ Y'}
  {A : CxSh.{_,u} (EtSite X)}

section Horizontal

variable (sq : IsPullback j g f i) (sq' : IsPullback j' g' g i')


lemma paste_iff :
    Geom.BaseChange (cart (sq'.paste_horiz sq)) A ↔
      Geom.BaseChange (Geom.BaseChange.paste_horiz (cart sq) (cart sq')) A := by
  simp only [EtSite.map_comp]

end Horizontal

def Works (f : X ⟶ Y) (i : Y' ⟶ Y) (A : CxSh (EtSite X)) : Prop :=
  ∀ ⦃Z : Scheme.{0}⦄ ⦃j : Z ⟶ X⦄ ⦃g : Z ⟶ Y'⦄ (s : IsPullback j g f i),
    Geom.BaseChange (cart s) A

section
variable [EtLocalBC.{u}]

lemma works_of_one (sq : IsPullback j g f i) (h : Geom.BaseChange (cart sq) A) :
    Works f i A := by
  intro Z k g' s
  obtain ⟨l, hl, e⟩ := sq.exists_lift k g' s.w
  subst k
  have sq' : IsPullback l g' g (𝟙 Y') :=
    IsPullback.of_right (by rwa [Category.id_comp]) (by rwa [Category.comp_id]) sq
  simpa only [Category.id_comp] using
    (paste_iff sq sq').mpr (h.horiz (EtLocalBC.bc_etale sq' _))

/-- Reduction to specialization (abstracted for either "line" or "proper").
One only needs some choice of cartesian square. -/
structure Reduction (P : MorphismProperty Scheme.{0}) : Prop where
  proper {X Y : Scheme} {f : X ⟶ Y} : P f → IsProper f
  stable {X Y Y' : Scheme} {f : X ⟶ Y} (hf : P f) (i : Y' ⟶ Y) :
    ∃ (X' : Scheme) (j : X' ⟶ X) (g : X' ⟶ Y'), IsPullback j g f i ∧ P g
  special {X Y : Scheme} {f : X ⟶ Y} (hf : P f) (y : Y.GeomPt)
      (hy : IsStrictCenter y.center) :
    ∃ (X' : Scheme) (j : X' ⟶ X) (g : X' ⟶ Sp y.Ω),
      IsPullback j g f y.hom ∧ Geom.CompareTorsion.{_,_,u} (map j)

namespace Reduction

variable {P : MorphismProperty Scheme.{0}} (r : Reduction.{u} P) (hf : P f)
include r hf


lemma geom (y : Y.GeomPt) (ha : A.BoundedBelow) (ht : A.IsTorsion) :
    Works f y.hom A := by
  have := r.proper hf
  obtain ⟨Z, k, g, sq, hg⟩ := r.stable hf y.locMap
  obtain ⟨_, _, _, s, e⟩ := r.special hg y.locPt y.strict_loc
  have eq : y.locPt.hom ≫ y.locMap = y.hom := by simp
  rw [← eq]
  refine works_of_one (s.paste_horiz sq) ((paste_iff sq s).mpr
    ((EtLocalBC.bc sq ha).horiz (h' := cart s) ?_))
  intro p
  refine (Geom.qiso_bcArrow_app_iff (cart s) (IsStrictCenter.etCenter (isStrictCenter_field _))
    (IsStrictCenter.etCenter ?_)).mpr (e (ha.pullCx _) (fun _ => ht _))
  have hp : (map y.locPt.hom p).center = y.locPt.center :=
    congrArg y.locPt.hom (Subsingleton.elim p.center _)
  rw [hp]
  exact y.strict_loc

lemma bc (sq : IsPullback j g f i) (ha : A.BoundedBelow) (ht : A.IsTorsion) :
    Geom.BaseChange (cart sq) A := by
  obtain ⟨_, _, g', s, hg'⟩ := r.stable hf i
  refine works_of_one s (fun y => ?_) sq
  change Y'.GeomPt at y
  have t := IsPullback.of_hasPullback g' y.hom
  let p : (Sp y.Ω).GeomPt := ⟨y.idx, 𝟙 _⟩
  have hy : map y.hom p = y := congrArg (OverPoint.mk y.idx) (Category.id_comp _)
  rw [← hy]
  exact Geom.BaseChange.at_horiz
    (r.geom hg' y (ha.pullCx _) (fun _ => ht _) t)
    ((paste_iff s t).mp (r.geom hf (y.push i) ha ht (t.paste_horiz s))) p

end Reduction


inductive Line : {X Y : Scheme.{0}} → (X ⟶ Y) → Prop where
  | mk (Y : Scheme) : Line (ProjectiveLine.π Y)

end

lemma line_reduction [LineSpecialization.{u}] : Reduction.{u} (@Line) where
  proper h := by cases h; infer_instance
  stable h i := by cases h; exact ⟨_,_,_, ProjectiveLine.isPullback_map i, .mk _⟩
  special h y hy := by
    cases h
    exact ⟨_,_,_, ProjectiveLine.isPullback_map y.hom, LineSpecialization.compare y hy⟩


lemma edge {Z : Scheme} (f : X ⟶ Y) (g : Z ⟶ X) (i : Y' ⟶ Y) {n : ℕ} (hn : 0 < n)
    (h : ∀ ⦃A : CxSh.{_,u} (EtSite Z)⦄, A.BoundedBelow → A.IsTorsion →
      Works g (pullback.fst f i) A) :
    CompareEdge.{u} n g (map (pullback.fst f i)) (map (pullback.fst (g ≫ f) i)) := by
  have sq := IsPullback.of_hasPullback f i
  have s := IsPullback.of_hasPullback (g ≫ f) i
  obtain ⟨g', hg, hg'⟩ := sq.exists_lift (pullback.fst (g ≫ f) i ≫ g)
    (pullback.snd _ _) (by rw [Category.assoc]; exact s.w)
  rw [← hg'] at s
  have t := s.of_bot hg.symm sq
  exact ⟨_, cart t, fun _ ha ht => h ha (ht.isTorsion hn) t⟩

universe v w in
lemma compact [IsAffine Y'] (f : X ⟶ Y) [IsProper f] (i : Y' ⟶ Y)
    [SiteTower.Continuity.{1,1,v,w,w}] :
    CohCompactSite.{1,v,w} (EtSite (pullback f i)) := by
  have := (quasiCompact_iff_compactSpace (pullback.snd f i)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f i)
  apply EtSite.cohCompactSite


lemma strict_compare (sq : IsPullback j g f i) {x : Y} {x' : Y'}
    (hx : IsStrictCenter x) (hx' : IsStrictCenter x') (e : i x' = x)
    (h : Geom.BaseChange (cart sq) A) :
    (map j).Compare A := by
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x'
  subst x
  exact h.compare hx'.etCenter (IsStrictCenter.etCenter hx)

lemma proper_reduction
    [EtCompareDevissage.{u,1}] [EtCompareChow.{u,1}]
    [EtIntegralBC.{max 1 u}] [LineSpecialization.{max 1 u}]
    [EtLocalBC.{max 1 u}]
    [SiteTower.Continuity.{1,1,0,u,u}]
    [SiteTower.Continuity.{1,1,max 1 u,max 1 u,max 1 u}] :
    Reduction.{u} @IsProper where
  proper := id
  stable {X Y Y'} {f} _ i := ⟨_, _, _, IsPullback.of_hasPullback f i, inferInstance⟩
  special {X Y} {f} _ y hy := by
    have : IsAffine Y := by
      obtain ⟨_,_,_,e,_⟩ := (isStrictCenter_iff _).mp hy
      exact IsAffine.of_isIso e.inv
    have := (quasiCompact_iff_compactSpace f).mp inferInstance
    have := quasiSeparatedSpace_of_quasiSeparated f
    refine ⟨_, _, _, IsPullback.of_hasPullback f y.hom,
      EtCompareDevissage.of_killed _ (compact.{0,u} f y.hom) fun n hn => ?_⟩
    refine EtCompareChow.chow hn (fun k => EtSite (pullback k y.hom))
      (fun k => map (pullback.fst k y.hom))
      (fun k _ => compact.{max 1 u,max 1 u} k y.hom) ?_ ?_ ?_ f
    · intro A ha _
      have s := IsPullback.of_hasPullback (𝟙 Y) y.hom
      exact strict_compare s hy (isStrictCenter_field default) rfl (EtIntegralBC.bc s ha)
    · intro _ _ g _ k _
      exact edge k g y.hom hn (fun _ ha _ _ _ _ s => EtIntegralBC.bc s ha)
    · intro X g _
      exact edge g _ y.hom hn
        (fun _ ha ht _ _ _ s => line_reduction.bc (.mk _) s ha ht)

public theorem assemblyStepPBC
    [EtCompareDevissage.{u,1}] [EtCompareChow.{u,1}]
    [EtIntegralBC.{max 1 u}] [LineSpecialization.{max 1 u}]
    [EtLocalBC.{max 1 u}] [EtLocalBC.{u}]
    [SiteTower.Continuity.{1,1,0,u,u}]
    [SiteTower.Continuity.{1,1,max 1 u,max 1 u,max 1 u}] :
    EtProperBaseChange.{u} where
  bc sq _ ha ht := proper_reduction.bc (by infer_instance) sq ha ht
  compare sq _ _ hy hy' he _ ha ht :=
    strict_compare sq hy hy' he (proper_reduction.bc (by infer_instance) sq ha ht)


end Deep.PBC

/-! ## Functorial direct images of the constant -/

namespace Et

open CategoryTheory AlgebraicGeometry
open EtSite (map cart)
open CxSh

universe u
variable {S T X Y Z X' Y' : Scheme.{0}} (M : Type u) [AddCommGroup M]

attribute [local irreducible] CxSh.Arrow.rg

@[expose] public section

abbrev Direct (f : X ⟶ S) := (map f).Rpush (coeff M X)

namespace Direct

variable {a : X ⟶ S} {b : Y ⟶ S} {c : Z ⟶ S}
variable {a' : X' ⟶ T} {b' : Y' ⟶ T} {i : T ⟶ S}

@[implicit_reducible]
def res (f : Y ⟶ X) (e : f ≫ a = b) : (Direct M a).Hom (Direct M b) :=
  (coeffArrow M f).RpushOver (by rw [← e, EtSite.map_comp]; rfl)


lemma res_congr {f g : Y ⟶ X} (h : f = g) (e : f ≫ a = b) (e' : g ≫ a = b) :
    res M f e = res M g e' := by
  subst g; rfl

lemma res_res (g : Z ⟶ Y) (f : Y ⟶ X) (d : g ≫ b = c) (e : f ≫ a = b) :
    (res M g d).comp (res M f e) =
      res M (g ≫ f) (by rw [Category.assoc, e, d]) := by
  unfold res
  rw [Arrow.RpushOver_comp]
  exact Arrow.RpushOver_congr (coeffArrow_comp M g f).symm _ _

lemma res_id (a : X ⟶ S) : res M (𝟙 X) (Category.id_comp a) = .id _ := by
  have e : coeffArrow M (𝟙 X) = .id _ := by
    unfold coeffArrow
    rw [EtSite.map_id]
    rfl
  apply Hom.arrow_injective
  simp only [res, Arrow.RpushOver_arrow, e]
  rw [Arrow.Rpush_id]
  rfl

lemma res_leray (f : Y ⟶ X) (e : f ≫ a = b) :
    (res M f e).rg.comp ((map a).leray _) = ((map b).leray _).comp (pull M f) :=
  Arrow.RpushOver_leray _ _

abbrev bc (j : X' ⟶ X) (s : IsPullback j a' a i) :
    (Direct M a).Arrow (Direct M a') :=
  (coeffArrow M j).Rpush _ _ _ (cart s)


lemma bc_proper [EtProperBaseChange.{u}] [IsProper a]
    {j : X' ⟶ X} (s : IsPullback j a' a i) (h : IsAddTorsion M) :
    (bc M j s).Qiso :=
  EtProperBaseChange.bc_const s h

lemma bc_etale [EtLocalBC.{u}] [Etale i]
    {j : X' ⟶ X} (s : IsPullback j a' a i) :
    (bc M j s).Qiso :=
  (EtLocalBC.bc_etale s _).arrow _ rfl (coeffArrow_isPull M j)

lemma bc_res {f : Y ⟶ X} {f' : Y' ⟶ X'}
    (e : f ≫ a = b) (e' : f' ≫ a' = b')
    {j : X' ⟶ X} {k : Y' ⟶ Y} (s : IsPullback j a' a i) (t : IsPullback k b' b i)
    (w : k ≫ f = f' ≫ j)
    (p : T.GeomPt) :
    ((bc M k t).app p).comp ((res M f e).app (map i p)) =
      ((res M f' e').app p).comp ((bc M j s).app p) := by
  have sq : (bc M k t).comp (res M f e).arrow = (res M f' e').arrow.comp (bc M j s) := by
    simp only [bc, res, Arrow.RpushOver_arrow, Arrow.Rpush_comp]
    refine Arrow.Rpush_congr ?_ (by rw [Geom.id_comp, Geom.comp_id]) _ _
    rw [← coeffArrow_comp, ← coeffArrow_comp, w]
  exact eq_of_heq (Arrow.app_heq_of_eq sq p)


lemma qiso_res_center {f : Y ⟶ X} (e : f ≫ a = b)
    (p : S.GeomPt) (hp : IsStrictCenter p.center) :
    ((res M f e).app p).Qiso ↔ (pull M f).Qiso := by
  have hc := hp.etCenter
  exact (coeffArrow M f).qiso_Rpush_app_iff
    (show (Geom.id _).comp (map b) = (map a).comp (coeffArrow M f).base by
      rw [Geom.id_comp, ← e, EtSite.map_comp]; rfl)
    hc hc

lemma leray_qiso (a : X ⟶ S) : ((map a).leray (coeff M X)).Qiso :=
  (map a).leray_qiso (coeff_isGE M X).boundedBelow

lemma isGE (a : X ⟶ S) : (Direct M a).IsGE 0 :=
  (coeff_isGE M X).Rpush (map a)

end Direct
end

/-! ## Excision -/

namespace Direct

variable {a : X ⟶ S} {b : Y ⟶ S} {f : Y ⟶ X}

def LiftAt (f : Y ⟶ X) (a : X ⟶ S) (p : S) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] (x : X.pt K), a x.support = p → ∃! y, f.pt y = x


lemma LiftAt.pullback {j : X' ⟶ X} {k : Y' ⟶ Y} {f' : Y' ⟶ X'} {p}
    (h : LiftAt f a p) (sq : IsPullback k f' f j) :
    LiftAt f' (j ≫ a) p := by
  intro K _ x hx
  obtain ⟨y,e,h'⟩ := h (j.pt x) hx
  refine ⟨_, sq.ptLift_snd y x e, fun z hz =>
    sq.pt_ext ?_ (hz.trans (sq.ptLift_snd ..).symm)⟩
  exact (h' _ ((sq.pt_comm z).trans (congrArg j.pt hz))).trans (sq.ptLift_fst ..).symm

lemma closed [IsClosedImmersion f] {p : X} (hp : p ∈ Set.range f) :
    LiftAt f (𝟙 X) p := by
  intro K _ x hx
  change x.support = p at hx
  subst p
  obtain ⟨g,e⟩ := IsClosedImmersion.exists_lift_of_reduced x.hom f
    (by rintro _ ⟨z,rfl⟩; rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]; exact hp)
  have e' : f.pt ⟨g⟩ = x := Scheme.pt.ext e
  exact ⟨_,e',fun _ h => f.pt_injective (h.trans e'.symm)⟩

lemma excises {i : Z ⟶ X} (h : ExcisionOnPoints i f)
    {p : X} (hp : p ∉ Set.range i) :
    LiftAt f (𝟙 X) p := by
  intro K _ x hx
  apply h
  rintro ⟨z,rfl⟩
  exact hp ⟨_,hx⟩


variable [EtIntegralBC.{u}]

lemma qiso_lift [IsProper f]
    (h : ∀ ⦃K : Type⦄ [Field K] (x : X.pt K), ∃! y, f.pt y = x) :
    (pull M f).Qiso := by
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
  exact compare_pull_iff.mp (EtIntegralBC.compare _ (coeff_isGE M X).boundedBelow)


variable [EtProperBaseChange.{u}]

open Limits

lemma qiso_res_lift [IsProper a] [IsProper f] (e : f ≫ a = b)
    (h : IsAddTorsion M) (p : S.GeomPt)
    (he : LiftAt f a p.center) :
    ((res M f e).app p).Qiso := by
  subst b
  have s := IsPullback.of_hasPullback a p.hom
  have t := IsPullback.of_hasPullback f (pullback.fst a p.hom)
  let q : (Sp p.Ω).GeomPt := ⟨p.idx, 𝟙 _⟩
  have hp : map p.hom q = p := congrArg (OverPoint.mk p.idx) (Category.id_comp _)
  rw [← hp]
  apply (Cx.qiso_iff_square (bc_res M rfl rfl s (t.paste_vert s) t.w q).symm
    (bc_proper M s h q) (bc_proper M _ h q)).mpr
  apply (qiso_res_center _ _ q (isStrictCenter_field _)).mpr
  apply qiso_lift
  intro K _ x
  refine he.pullback t x ?_
  rw [s.w, Scheme.Hom.comp_apply]
  exact congrArg p.hom (Subsingleton.elim ..)


omit [EtProperBaseChange.{u}] [EtIntegralBC.{u}] in
lemma lift_pullback {p : X} {j : Z ⟶ X} {g : X' ⟶ Z} {k : X' ⟶ Y}
    (h : LiftAt f (𝟙 X) p) (sq : IsPullback k g f j) :
    LiftAt g j p :=
  Category.comp_id j ▸ h.pullback sq

lemma cart {i : Z ⟶ X} {g : X' ⟶ Z} {j : X' ⟶ Y}
    (sq : IsPullback g j i f) (he : IsProperExcision i f) (h : IsAddTorsion M) :
    Cx.IsCart (pull M i) (pull M f) (pull M g) (pull M j) := by
  have := he.closed
  have := he.proper
  have : IsClosedImmersion j := MorphismProperty.of_isPullback sq he.closed
  have : IsProper g := MorphismProperty.of_isPullback sq.flip he.proper
  have t : (coeffArrow M g).comp (coeffArrow M i) = (coeffArrow M j).comp (coeffArrow M f) := by
    rw [← coeffArrow_comp, ← coeffArrow_comp, sq.w]
  have wt : map i = (map (𝟙 X)).comp (map i) := by rw [← EtSite.map_comp, Category.comp_id]
  have wl : map f = (map (𝟙 X)).comp (map f) := by rw [← EtSite.map_comp, Category.comp_id]
  have wb := EtSite.map_comp j f
  have wr : map (j ≫ f) = (map i).comp (map g) := by rw [← EtSite.map_comp, sq.w]
  refine Arrow.isCart_rg_of_leray t wt wl wr wb (leray_qiso M _) (leray_qiso M _)
    (leray_qiso M _) (leray_qiso M _) (fun p => ?_)
  have w := fiber.sq_stalk (Arrow.RpushOver_square t wt wl wr wb) p
  by_cases hp : p.center ∈ Set.range i
  · have l := closed hp
    exact .of_horiz w (qiso_res_lift M (Category.comp_id i) h p l)
      (qiso_res_lift M rfl h p (lift_pullback l sq))
  · have l := excises he.lifts hp
    exact .of_vert w (qiso_res_lift M (Category.comp_id f) h p l)
      (qiso_res_lift M sq.w h p (lift_pullback l sq.flip))

end Direct

public theorem assemblyStepExcision [EtProperBaseChange.{u}] [EtIntegralBC.{u}] :
    EtExcision.{u} where
  isCart sq he _ _ h := by
    rcases he with he|he
    · exact Direct.cart _ sq he h
    · exact isCart_nis _ sq he

end Et
end OAI.NumberTheory.Transcendence

/-! ## Čech descent -/

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S T : Scheme} {A : SFT S} {B : SFT T} {u : T ⟶ S} {n : ℕ}

namespace Cart

variable (c : Cart u B A)

def power : (n : ℕ) → Cart u (B.power n) (A.power n)
  | 0 => base u
  | n+1 => prod c (power n)

lemma power_comm (i : Fin n) :
    (power c n).Comm c (B.powerProj i) (A.powerProj i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (c.comm_fst _) (fun j => ?_) i
    exact (c.comm_snd _).comp (ih j)

lemma dropPower_comm (i : Fin (n+1)) :
    (power c (n+1)).Comm (power c n) (B.dropPower i) (A.dropPower i) := by
  apply power_hom_ext (by simp)
  intro j
  simp only [Category.assoc, dropPower_hom_proj, ← (c.power_comm _).eq]
  rw [dropPower_hom_proj_assoc]

end Cart

variable (s : base S ⟶ A)

def prepend (n : ℕ) : A.power n ⟶ A.power (n+1) :=
  powerLift (Fin.cases ((A.power n).toBase ≫ s) A.powerProj)

lemma prepend_zero (n : ℕ) : prepend s n ≫ A.dropPower 0 = 𝟙 _ := by
  apply power_ext
  simp [prepend]

lemma prepend_succ (i : Fin (n+1)) :
    prepend s (n+1) ≫ A.dropPower i.succ = A.dropPower i ≫ prepend s n := by
  apply power_ext
  refine Fin.cases ?_ (fun j => ?_)
  · simp only [prepend, Category.assoc, dropPower_proj, Fin.succ_succAbove_zero,
      powerLift_proj, Fin.cases_zero]
    rw [← Category.assoc]
    congr 1
    exact Subsingleton.elim ..
  · simp [prepend]

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Et.Direct

open AlgebraicGeometry SFT
open EtSite (map)
open CxSh
universe u

variable {S T : Scheme.{0}} (M : Type u) [AddCommGroup M] {A B C : SFT S} {n : ℕ}

abbrev F (f : A ⟶ B) := res M f.hom f.over

lemma F_comp (f : A ⟶ B) (g : B ⟶ C) : (F M f).comp (F M g) = F M (f ≫ g) :=
  res_res ..

lemma stalk_comp (f : A ⟶ B) (g : B ⟶ C) (p : S.GeomPt) :
    ((F M f).app p).comp ((F M g).app p) = (F M (f ≫ g)).app p :=
  congrArg (fun a => a.app p) (F_comp M f g)

variable (A)

def semi : CxSh.Semi (fun n => Direct M (A.power (n+1)).π) where
  face i := F M (A.dropPower i)
  face_face h := by rw [F_comp, F_comp, dropPower_dropPower A h]

abbrev aug := F M (A.dropPower (n := 0) 0)

lemma isAug : (semi M A).IsAug (aug M A) := by
  simp only [Semi.IsAug, semi, aug]
  rw [F_comp, F_comp]
  exact congrArg _ (power_ext fun i => i.elim0)

abbrev stalkAug (p : S.GeomPt) :=
  ((semi M A).stalk p).aug _ ((isAug M A).stalk p)

lemma split (p : S.GeomPt) (s : base S ⟶ A) : (stalkAug M A p).Qiso := by
  let g (n) := (F M (prepend s n)).app p
  have hz (n : ℕ) :
      (g n).comp ((F M (A.dropPower 0)).app p) = Cx.Hom.id _ := by
    rw [stalk_comp, prepend_zero]
    exact congrArg (fun a => a.app p) (res_id M _)
  have hs {n} (i : Fin (n+1)) :
      (g (n+1)).comp ((F M (A.dropPower i.succ)).app p) =
        ((F M (A.dropPower i)).app p).comp (g n) := by
    rw [stalk_comp, stalk_comp, prepend_succ]
  exact Cx.Semi.Extra.qiso_aug ⟨g 0, fun n => g _, hz 0, fun _ => hz _, @hs 0 0, hs⟩ _

lemma stalk_base {A' : SFT T} {i : T ⟶ S} (c : Cart i A' A) (q : T.GeomPt)
    (h : ∀ n, (bc M _ (c.power n).pb).Qiso) (s : T ⟶ A.X) (e : s ≫ A.π = i) :
    (stalkAug M A (map i q)).Qiso := by
  let g (n) := (bc M _ (c.power n).pb).app q
  have w {n} (j : Fin (n+1)) :
      ((F M (A'.dropPower j)).app q).comp (g n) =
        (g (n+1)).comp ((F M (A.dropPower j)).app (map i q)) :=
    (bc_res _ _ _ _ _ (c.dropPower_comm j).eq.symm q).symm
  let f : ((semi M A).stalk (map i q)).Hom ((semi M A').stalk q) :=
    ⟨fun n => g (n+1), fun j => w j⟩
  apply (Cx.qiso_iff_square (Cx.Semi.map_aug f _ ((isAug M A').stalk q)
    (g 0) (@w 0 0)) (h 0 q) (f.qiso_tot (fun n => h (n+1) q))).mpr
  apply split
  exact ⟨c.pb.lift s (𝟙 T) (by rwa [Category.id_comp]), c.pb.lift_snd ..⟩

lemma of_stalk (h : ∀ p, (stalkAug M A p).Qiso) :
    (toCech A M).Qiso := by
  let g (n) := (map (A.power n).π).leray (coeff M _)
  let f : (cech A M).Hom (semi M A).rg :=
    ⟨fun n => g (n+1), fun i => res_leray M (A.dropPower i).hom _⟩
  have w : (aug M A).rg.comp (g 0) = (f.app 0).comp (pull M (A.power 1).π) := by
    have e : (A.dropPower (n := 0) 0).hom = (A.power 1).π :=
      congrArg SFT.Hom.hom (hom_base _)
    exact (res_leray ..).trans (congrArg _ (congrArg (pull M) e))
  apply (Cx.qiso_iff_square (Cx.Semi.map_aug f (cech_isAug ..) (isAug M A).rg (g 0) w)
    (leray_qiso M _) (f.qiso_tot (fun n => leray_qiso M (A.power (n+1)).π))).mpr
  exact (semi M A).qiso_rg_aug (isAug M A) (isGE M _).boundedBelow (fun _ => isGE M _) h

lemma lift [Surjective A.π] (p : S.GeomPt) :
    ∃ s, s ≫ A.π = p.hom := by
  obtain ⟨x,e⟩ := A.π.ac_surjective (K := p.Ω) ⟨p.hom⟩
  exact ⟨_, congrArg Scheme.pt.hom e⟩

public theorem assemblyStepCech [EtProperBaseChange.{u}] [EtLocalBC.{u}] :
    EtCechDescent.{u} where
  proper {S} A _ _ {M} _ h := by
    apply of_stalk
    intro p
    obtain ⟨s,e⟩ := lift A p
    let q : (Sp p.Ω).GeomPt := ⟨p.idx, 𝟙 _⟩
    have hp : map p.hom q = p := congrArg (OverPoint.mk p.idx) (Category.id_comp _)
    rw [← hp]
    refine stalk_base M A (A.cart _) q (fun n => ?_) s e
    have : IsProper (A.power n).π := power_property @IsProper (A := A) inferInstance n
    exact bc_proper M _ h
  etale A _ _ M _ := by
    apply of_stalk
    intro p
    obtain ⟨s,e⟩ := lift A p
    let q : A.X.GeomPt := ⟨p.idx,s⟩
    have hp : map A.π q = p := congrArg (OverPoint.mk p.idx) e
    rw [← hp]
    exact stalk_base M A (A.cart _) q (fun _ => bc_etale M _) _ (Category.id_comp _)

end OAI.NumberTheory.Transcendence.Et.Direct
