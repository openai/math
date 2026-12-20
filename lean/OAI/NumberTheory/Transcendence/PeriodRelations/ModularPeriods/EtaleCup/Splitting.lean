module

public import OAI.NumberTheory.Transcendence.Deep.Et.Site
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Splitting a finite étale map

A finite étale map admits enumerations of all sheets, étale-locally.
We use the geometric-points version needed here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.EtaleCup

open CategoryTheory Limits AlgebraicGeometry OverPoint

variable {X Y Z W : Scheme.{0}}

lemma finite_lift (f : X ⟶ Y) [IsFinite f] (y : Y.GeomPt) : Finite (y.Lift f) :=
  IntegralProof.finite_lift y

/-- Finite common refinement of geometric-pointed étale neighborhoods. -/
lemma joint_etale (y : Y.GeomPt) {I : Type*} [Finite I] (X : I → Scheme.{0})
    (f : ∀ i, X i ⟶ Y) [∀ i, Etale (f i)] (x : ∀ i, y.Lift (f i)) :
    ∃ (W : Scheme.{0}) (g : W ⟶ Y) (_ : Etale g) (z : y.Lift g)
      (u : ∀ i, W ⟶ X i) (comm : ∀ i, u i ≫ f i = g),
      ∀ i, z.post (u i) (comm i) = x i := by
  let c (i : I) : ((EtSite Y).fiber y).Elements := ((EtSite Y).fiber y).elementsMk (Scheme.EtChart.of (f i)) (x i)
  let fin := Set.finite_range c
  have inst : IsCofiltered ((EtSite Y).fiber y).Elements :=
    Site.instIsCofilteredElementsObjFiber ..
  obtain ⟨v, h⟩ := IsCofiltered.inf_objs_exists fin.toFinset
  let W : Y.EtChart := v.obj
  let z : y.Lift W.hom := v.val
  let k (i : I) := (h (fin.mem_toFinset.mpr (Set.mem_range_self i))).some
  exact ⟨_,W.hom,inferInstance,z,fun i => (k i).1.left,fun i => (k i).1.w,fun i => (k i).2⟩

/-- Predicate on geometric points represented by a clopen. -/
def ClopenPred (P : X.GeomPt → Prop) : Prop :=
  ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s

namespace ClopenPred

variable {P Q : X.GeomPt → Prop}

lemma congr (h : ClopenPred P) (e : ∀ x, P x ↔ Q x) : ClopenPred Q := by
  rwa [← show P = Q from funext fun x => propext (e x)]

lemma and (hp : ClopenPred P) (hq : ClopenPred Q) :
    ClopenPred (fun x => P x ∧ Q x) := by
  obtain ⟨s,hs,es⟩ := hp
  obtain ⟨t,ht,et⟩ := hq
  exact ⟨s ∩ t,hs.inter ht,fun x => and_congr (es x) (et x)⟩

lemma not (hp : ClopenPred P) : ClopenPred (fun x => ¬ P x) := by
  obtain ⟨s,hs,e⟩ := hp
  exact ⟨sᶜ,hs.compl,fun x => not_congr (e x)⟩

lemma all {I : Sort*} [Finite I] {P : I → X.GeomPt → Prop} (hp : ∀ i, ClopenPred (P i)) :
    ClopenPred (fun x => ∀ i, P i x) := by
  choose s hs es using hp
  exact ⟨⋂ i, s i, isClopen_iInter_of_finite hs,fun x =>
    (forall_congr' (fun i => es i x)).trans Set.mem_iInter.symm⟩

lemma some {I : Sort*} [Finite I] {P : I → X.GeomPt → Prop} (hp : ∀ i, ClopenPred (P i)) :
    ClopenPred (fun x => ∃ i, P i x) :=
  (all (fun i => (hp i).not)).not.congr fun _ => Classical.not_forall_not

lemma push_eq {u v : X ⟶ Y} (f : Y ⟶ Z) [Etale f] [IsFinite f] (e : u ≫ f = v ≫ f) :
    ClopenPred (fun x => x.push u = x.push v) := by
  have op := isOpenImmersion_equalizer f e
  have cl : IsClosedImmersion (equalizer.ι u v) :=
    MorphismProperty.of_isPullback (isPullback_equalizer_diagonal e).flip inferInstance
  exact ⟨Set.range (equalizer.ι u v),
    ⟨(equalizer.ι u v).isClosedMap.isClosed_range,
     (equalizer.ι u v).isOpenMap.isOpen_range⟩,
    fun x => (x.nonempty_lift_equalizer u v).symm.trans (x.nonempty_lift_iff _)⟩

lemma existsLift (hp : ClopenPred P) (f : X ⟶ Y) [Etale f] [IsFinite f] :
    ClopenPred (fun y => ∃ t : y.Lift f, P t.up) := by
  obtain ⟨s,hs,e⟩ := hp
  refine ⟨f '' s,⟨f.isClosedMap s hs.1,f.isOpenMap s hs.2⟩, fun y => ⟨?_,?_⟩⟩
  · rintro ⟨t,h⟩
    exact ⟨_,(e _).mp h,t.apply_center_up⟩
  · rintro ⟨x,h,hx⟩
    obtain ⟨t,rfl⟩ := y.exists_lift_of_center f x hx
    exact ⟨t,(e _).mpr h⟩

lemma allLift (hp : ClopenPred P) (f : X ⟶ Y) [Etale f] [IsFinite f] :
    ClopenPred (fun y => ∀ t : y.Lift f, P t.up) :=
  (hp.not.existsLift f).not.congr fun _ => not_exists.trans (forall_congr' fun _ => not_not)

end ClopenPred

/-- Lift from a commutative triangle. -/
def branch {f : X ⟶ Y} {g : Z ⟶ Y} {s : Z ⟶ X} (e : s ≫ f = g) (z : Z.GeomPt) :
    (z.push g).Lift f :=
  (z.taut g).post s e

lemma up_branch {f : X ⟶ Y} {g : Z ⟶ Y} {s : Z ⟶ X} (e : s ≫ f = g) (z : Z.GeomPt) :
    (branch e z).up = z.push s := rfl

section Branches

variable {I : Type*} [Finite I] (f : X ⟶ Y) [Etale f] [IsFinite f] (g : Z ⟶ Y)
  (s : I → (Z ⟶ X)) (e : ∀ i, s i ≫ f = g)

private lemma inj_pred :
    ClopenPred (fun z => Function.Injective (fun i => branch (e i) z)) := by
  have h (i j) : ClopenPred (fun z => branch (e i) z = branch (e j) z) :=
    (ClopenPred.push_eq f ((e i).trans (e j).symm)).congr fun _ =>
      by rw [← Lift.up_injective.eq_iff, up_branch, up_branch]
  refine (ClopenPred.all fun i => ClopenPred.all fun j =>
    ClopenPred.all fun (_ : i ≠ j) => (h i j).not).congr fun z => ?_
  exact ⟨fun w i j => not_imp_not.mp (w i j),fun w _ _ ne h => ne (w h)⟩

private lemma surj_pred :
    ClopenPred (fun z => Function.Surjective (fun i => branch (e i) z)) := by
  let a := pullback.fst f g
  let b := pullback.snd f g
  have sq : IsPullback a b f g := IsPullback.of_hasPullback f g
  have h : ClopenPred (fun w => ∃ i, w.push (b ≫ s i) = w.push a) := by
    refine ClopenPred.some fun i => ClopenPred.push_eq f ?_
    rw [Category.assoc,e,sq.w]
  refine (h.allLift b).congr fun z => ?_
  unfold Function.Surjective
  rw [(Lift.map_bijective sq).surjective.forall]
  refine forall_congr' fun t => exists_congr fun i => ?_
  rw [← Lift.up_injective.eq_iff,up_branch,Lift.up_map,push_comp,t.push_up]

lemma clopen_frame_pred :
    ClopenPred (fun z => Function.Bijective (fun i => branch (e i) z)) :=
  (inj_pred f g s e).and (surj_pred f g s e)

end Branches

/-- Fiber of pushforward. -/
def liftFiber (f : X ⟶ Y) (y : Y.GeomPt) :
    y.Lift f ≃ {x : X.GeomPt // x.push f = y} :=
  Equiv.ofBijective (fun t => ⟨t.up,t.push_up⟩)
    ⟨fun _ _ h => Lift.up_injective (congrArg Subtype.val h), by
      rintro ⟨x,rfl⟩
      exact ⟨x.taut f,rfl⟩⟩

lemma bijective_branch {I : Type*} {f : X ⟶ Y} {g : Z ⟶ Y} {s : I → (Z ⟶ X)}
    (e : ∀ i, s i ≫ f = g) (z : Z.GeomPt) :
    Function.Bijective (fun i => branch (e i) z) ↔
      Function.Bijective (fun i =>
        (⟨z.push (s i), by rw [← push_comp,e]⟩ : {x : X.GeomPt // x.push f = z.push g})) :=
  ((liftFiber f (z.push g)).bijective.of_comp_iff' (fun i => branch (e i) z)).symm

lemma branch_comp {I : Type*} {f : X ⟶ Y} {g : Z ⟶ Y} {s : I → (Z ⟶ X)}
    (e : ∀ i, s i ≫ f = g) (h : W ⟶ Z) (w : W.GeomPt)
    (bij : Function.Bijective (fun i => branch (e i) (w.push h))) :
    Function.Bijective (fun i =>
      branch (show (h ≫ s i) ≫ f = h ≫ g by rw [Category.assoc,e]) w) := by
  rw [bijective_branch] at *
  simp only [push_comp]
  exact bij

private lemma branch_post {I : Type*} {f : X ⟶ Y} {g : Z ⟶ Y} {s : I → (Z ⟶ X)}
    (e : ∀ i, s i ≫ f = g) (y : Y.GeomPt) (t : y.Lift g)
    (bij : Function.Bijective (fun i => t.post (s i) (e i))) :
    Function.Bijective (fun i => branch (e i) t.up) := by
  induction y, t using Lift.induction
  exact bij

/-- Finite étale maps split after étale localization. -/
lemma etale_split (f : X ⟶ Y) [Etale f] [IsFinite f] (y : Y.GeomPt) :
    ∃ (Z : Scheme.{0}) (_ : IsAffine Z) (g : Z ⟶ Y) (_ : Etale g)
      (z : Z.GeomPt) (_ : z.push g = y)
      (s : y.Lift f → (Z ⟶ X)) (e : ∀ i, s i ≫ f = g),
      ∀ w : Z.GeomPt, Function.Bijective (fun i => branch (e i) w) := by
  have := finite_lift f y
  obtain ⟨Z,g,hg,t,s,e,post⟩ := joint_etale y (fun _ => X) (fun _ => f) (fun i => i)
  obtain ⟨V,hV,mem⟩ := clopen_frame_pred f g s e
  have h : t.up.center ∈ V := (mem _).mp (branch_post e y t (by
    rw [show (fun i => t.post (s i) (e i)) = id from funext post]
    exact Function.bijective_id))
  obtain ⟨R,j,hj,hj₁,hj₂⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := (⟨V,hV.2⟩ : Z.Opens)) h
  obtain ⟨u⟩ := (t.up.nonempty_lift_iff j).mpr hj₁
  refine ⟨_,inferInstance,j ≫ g,inferInstance,u.up,by rw [push_comp,u.push_up,t.push_up],
    fun i => j ≫ s i,fun i => by rw [Category.assoc,e],
    fun w => branch_comp e j w ((mem _).mpr (hj₂ ⟨w.center,rfl⟩))⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.EtaleCup

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.EtaleCup.Window
open AlgebraicGeometry CategoryTheory

section
section Fiber
variable {S : Scheme.{0}} {X Y Z : SFT S}
    {k : Type} [Field k] [IsAlgClosed k] {s : S.pt k}

abbrev geom (x : X.pt s) : X.X.GeomPt := .of x.val.hom

-- As Arch.liftEquiv, relative over a base and for any closed field.
def liftOver (f : X ⟶ Y) (y : Y.pt s) :
    (geom y).Lift f.hom ≃ {x // f.pt x = y} where
  toFun t := ⟨⟨⟨t.hom⟩, Scheme.pt.ext (by
    change t.hom ≫ X.π = _
    rw [← f.over,← Category.assoc,t.fac]
    exact congrArg Scheme.pt.hom y.property)⟩,Subtype.ext (Scheme.pt.ext t.fac)⟩
  invFun x := ⟨x.val.val.hom,congrArg (fun z => z.val.hom) x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Fiber

variable {S : Scheme.{0}} {X Y Z : SFT S}

-- Bundled split chart.
structure Panel (f : X ⟶ Y) where
  U : SFT S
  g : U ⟶ Y
  [et : Etale g.hom]
  I : Type
  [fin : Fintype I]
  u : I → (U ⟶ X)
  w : ∀ i, (u i).hom ≫ f.hom = g.hom
  full : ∀ z, Function.Bijective (fun i => branch (w i) z)

attribute [instance] Panel.et Panel.fin

lemma panels [IsAffine S] (f : X ⟶ Y) [Etale f.hom] [IsFinite f.hom] (y : Y.X.GeomPt) :
    ∃ P : Panel f, Nonempty (y.Lift P.g.hom) := by
  obtain ⟨Z,hZ,g,hg,z,hz,s,e,full⟩ := etale_split f.hom y
  have : IsSFT (g ≫ Y.π) := ⟨⟩
  have := finite_lift f.hom y
  let := Fintype.ofFinite (y.Lift f.hom)
  refine ⟨{ U := ⟨Z,g ≫ Y.π⟩
            g := ⟨g,rfl⟩
            et := hg
            I := y.Lift f.hom
            u := fun i => ⟨s i,by rw [← f.over,← Category.assoc,e]⟩
            w := e
            full := full }, ?_⟩
  exact ⟨(liftFiber g y).symm ⟨z,hz⟩⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] {s : S.pt k} {f : X ⟶ Y}

omit [IsAlgClosed k] in
lemma Panel.comm (P : Panel f) (i : P.I) (z : P.U.pt s) :
    f.pt ((P.u i).pt z) = P.g.pt z := by
  rw [← SFT.pt_comp,show P.u i ≫ f = P.g from SFT.Hom.ext (P.w i)]

lemma Panel.bij (P : Panel f) (z : P.U.pt s) :
    Function.Bijective (fun i =>
      (⟨(P.u i).pt z,P.comm i z⟩ : {x // f.pt x = P.g.pt z})) :=
  (liftOver f (P.g.pt z)).bijective.comp (P.full (geom z))
end
end

/-! ### Testing fibers with one algebraically closed field -/

variable {k K : Type} [Field k] [Field K] [IsAlgClosed K] {X Y Z W : SchFT k}
  (s : (Sp k).pt K)

private lemma clopen_test {P : X.X.GeomPt → Prop} (hp : ClopenPred P)
    (h : ∀ x : X.pt s, P (geom x)) : ∀ x, P x := by
  obtain ⟨T,hT,e⟩ := hp
  intro x
  rw [e]
  refine (X.denseRange_geom s).induction_on (p := fun y => y ∈ T) x.center hT.1 (fun y => ?_)
  rw [show y.val.support = (geom y).center from congrArg y.val.hom (Subsingleton.elim ..)]
  exact (e _).mp (h y)

lemma branch_test {I : Type*} [Finite I] (f : X ⟶ Y) [Etale f.hom] [IsFinite f.hom]
    (g : Z ⟶ Y) (u : I → (Z ⟶ X)) (e : ∀ i, (u i).hom ≫ f.hom = g.hom)
    (ec : ∀ i (z : Z.pt s), f.pt ((u i).pt z) = g.pt z)
    (h : ∀ z : Z.pt s, Function.Bijective (fun i =>
      (⟨(u i).pt z,ec i z⟩ : {x // f.pt x = g.pt z}))) :
    ∀ z : Z.X.GeomPt, Function.Bijective (fun i => branch (e i) z) :=
  clopen_test s (clopen_frame_pred _ _ _ e) fun z =>
    ((liftOver f (g.pt z)).bijective.of_comp_iff' _).mp (h z)

lemma bc_test (f : X ⟶ Y) [Etale f.hom] [IsFinite f.hom]
    (g : Z ⟶ Y) (h : W ⟶ Z) [Etale h.hom] [IsFinite h.hom]
    (j : W ⟶ X) (e : CommSq j.hom h.hom f.hom g.hom)
    (bc : ∀ (x : X.pt s) z, f.pt x = g.pt z → ∃! w, j.pt w = x ∧ h.pt w = z) :
    ∀ z : Z.X.GeomPt, Function.Bijective (fun t : z.Lift h.hom => t.map e) := by
  intro z
  obtain ⟨P,⟨l⟩⟩ := panels h z
  induction z,l using OverPoint.Lift.induction with
  | taut z =>
  let u := fun i => P.u i ≫ j
  have eu : ∀ i, (u i).hom ≫ f.hom = (P.g ≫ g).hom := by
    intro i
    rw [SFT.comp_hom,SFT.comp_hom,Category.assoc,e.w,← Category.assoc,P.w]
  have eu' : ∀ i (x : P.U.pt s), f.pt ((u i).pt x) = (P.g ≫ g).pt x := by
    intro i x
    rw [← SFT.pt_comp,show u i ≫ f = _ from SFT.Hom.ext (eu i)]
  have full : Function.Bijective (fun i => branch (eu i) z) := by
    refine branch_test s f (P.g ≫ g) u eu eu' (fun x => ?_) z
    have eq (i) : (u i).pt x = j.pt ((P.u i).pt x) := SFT.pt_comp ..
    constructor
    · intro i i' h'
      apply (P.bij x).1
      exact Subtype.ext ((bc _ _ ((eu' i' x).trans (SFT.pt_comp ..))).unique
        ⟨(eq i).symm.trans (congrArg Subtype.val h'),P.comm i x⟩
        ⟨(eq i').symm,P.comm i' x⟩)
    · intro v
      obtain ⟨w,⟨hw,hw'⟩,_⟩ := bc _ _ (v.property.trans (SFT.pt_comp ..))
      obtain ⟨i,hi⟩ := (P.bij x).2 ⟨w,hw'⟩
      exact ⟨i,Subtype.ext ((eq i).trans ((congrArg j.pt (congrArg Subtype.val hi)).trans hw))⟩
  apply ((P.full z).of_comp_iff _).mp
  apply ((liftFiber f.hom _).bijective.of_comp_iff' _).mp
  rw [bijective_branch] at full
  simp only [u,SFT.comp_hom,OverPoint.push_comp] at full
  exact full

private lemma section_test (u v : Γ(X.X, ⊤))
    (h : ∀ x : X.pt s, x.val.evalΓ u = x.val.evalΓ v)
    (z : X.X.GeomPt) :
    z.pt.evalΓ u = z.pt.evalΓ v := by
  have hz : z.pt.support ∉ X.X.basicOpen (u - v) := by
    refine (X.denseRange_geom s).induction_on (p := fun a => a ∉ X.X.basicOpen (u - v)) _
      (X.X.basicOpen _).isOpen.isClosed_compl ?_
    intro x
    rw [Scheme.pt.support_basicOpen_iff_evalΓ,map_sub,h,sub_self]
    exact not_isUnit_zero
  rwa [Scheme.pt.support_basicOpen_iff_evalΓ, map_sub, isUnit_iff_ne_zero,
    not_ne_iff, sub_eq_zero] at hz

lemma norm_test (f : X ⟶ Y) [Etale f.hom] [IsFinite f.hom]
    (u : Γ(X.X, ⊤)) (v : Γ(Y.X, ⊤))
    (h : ∀ y : Y.pt s, ∀ [Fintype {x // f.pt x = y}],
      ∏ x : {x // f.pt x = y}, x.val.val.evalΓ u = y.val.evalΓ v) :
    ∀ y : Y.X.GeomPt, ∀ [Fintype (y.Lift f.hom)],
      ∏ t : y.Lift f.hom, (t.up.pt.evalΓ u : y.Ω) = y.pt.evalΓ v := by
  intro y
  obtain ⟨P,⟨t⟩⟩ := panels f y
  induction y,t using OverPoint.Lift.induction with
  | taut z =>
  intro inst
  let a := ∏ i, (P.u i).hom.appTop u
  let b := P.g.hom.appTop v
  have hs : z.pt.evalΓ a = z.pt.evalΓ b := by
    refine section_test s _ _ (fun x => ?_) z
    dsimp only [a,b]
    rw [map_prod,← Scheme.pt.evalΓ_pt]
    have : Fintype {w // f.pt w = P.g.pt x} :=
      Fintype.ofEquiv _ (Equiv.ofBijective _ (P.bij x))
    exact (Fintype.prod_bijective _ (P.bij x) _ _ (fun i => (x.val.evalΓ_pt _ u).symm)).trans
      (h (P.g.pt x))
  dsimp only [a,b] at hs
  rw [map_prod,← Scheme.pt.evalΓ_pt] at hs
  exact (Fintype.prod_bijective _ (P.full z) _ _ (fun i => (z.pt.evalΓ_pt _ u).symm)).symm.trans hs

end OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.EtaleCup.Window
