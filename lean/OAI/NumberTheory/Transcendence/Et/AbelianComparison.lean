module

public import OAI.NumberTheory.Transcendence.Et.CohomologyComparison
public import OAI.NumberTheory.Transcendence.ToposInterop.AbelianCohomology

/-!
# Applying the Mathlib identification on the étale site

First we record a general lemma (for sites presented by charts) on evaluation
of the adjoint comparison. As an application, constant sheaves transport
as expected.

Then we specialize to the equivalence `EtID.equivAb`, which involves also
the (inessential) recharting. We identify constant sheaves, the transport,
and Mathlib sheaf cohomology with Godement cohomology, compatibly with
all maps (coefficients, pullback and connecting maps).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite ToposInterop ToposInterop.Standard

namespace Geom.Models


universe u
variable {S T : Site.{u}} {f : Geom S T} {F : T.Obj ⥤ S.Obj} (m : f.Models F)
variable {J : GrothendieckTopology S.Obj} {K : GrothendieckTopology T.Obj}
variable (h : S.topology = J) (k : T.topology = K)
variable [F.IsContinuous K J]
variable {L : Sheaf K AddCommGrpCat.{u} ⥤ Sheaf J AddCommGrpCat.{u}}
variable (adj : L ⊣ F.sheafPushforwardContinuous _ K J)
variable {A : AbSh.{u,u} T} {B : AbSh.{u,u} S}
variable (a : f.pullAbFunctor.obj A ⟶ B)

def transportAb : L.obj (A.toSheaf k) ⟶ B.toSheaf h :=
  (pullAbIso.{u,u,0} m h k adj).hom.app A ≫ (S.abFunctor h).map a

lemma transportAb_adj :
    adj.homEquiv _ _ (m.transportAb h k adj a) =
      (T.abFunctor k).map (f.transposeAb a) ≫ (pushAbIso.{u,u,0} m h k).hom.app B := by
  refine (leftAdjointMap_adj (abAdjunction.{u,u,0} f) adj (pushAbIso.{u,u,0} m h k) a).trans ?_
  rw [abAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The action at `p` of the adjoint on sections. -/
lemma transportAb_eval (U : T.Objᵒᵖ) (s : A.sheets.Sec U.unop)
    (p : S.pt) (x : S.ptOver (F.obj U.unop) p) :
    let t : B.sheets.Sec (F.obj U.unop) :=
      (adj.homEquiv _ _ (m.transportAb h k adj a)).hom.app U s
    t p x = a.app p (s (f p) (m.sec _ p x)) := by
  rw [m.transportAb_adj h k adj]
  exact f.counit_transposeAb a p _

end Geom.Models

namespace EtID
open AlgebraicGeometry

attribute [local implicit_reducible] Geom.pullAb

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

abbrev E (X : Scheme.{0}) := (equivAb X).functor
abbrev Native (X : Scheme.{0}) := AbSh.{_,1} (EtSite X)

variable {A : Native Y} {B : Native X}

abbrev P := (EtSite.map f).pullAbFunctor
abbrev sendAb (X : Scheme.{0}) := (send X).pullAbFunctor

lemma eq_eval {S : Site} {T : Site} {g g' : Geom S T} (e : g = g') (U : AbSh T)
    (p : S.pt) (h : g p = g' p) (x : U.stalk (g p)) :
    ((eqToHom (congrArg Geom.pullAbFunctor e)).app U).app p x = (h ▸ x : U.stalk (g' p)) := by
  subst g'
  rfl

lemma rechart_eval (p : X.GeomPt) (x) :
    ((rechartAb_pullIso f).hom.app A).app p x = x :=
  eq_eval (send_map f) A p rfl x

/-- Transport a pullback map. -/
def transport (a : (P f).obj A ⟶ B) :
    (pullAb f).obj ((E Y).obj A) ⟶ (E X).obj B :=
  (equivAb_pullIso f).hom.app A ≫ (E X).map a

def rechartMap (a : (P f).obj A ⟶ B) :
    (map f).pullAbFunctor.obj ((sendAb Y).obj A) ⟶ (sendAb X).obj B :=
  (rechartAb_pullIso f).hom.app A ≫ (sendAb X).map a

lemma transport_eq (a : (P f).obj A ⟶ B) :
    transport f a =
      (models f).transportAb (topology_eq X) (topology_eq Y) (adj f) (rechartMap f a) := by
  change _ =
    (pullAbIso f).hom.app _ ≫ (abEquiv X).functor.map ((rechartAb_pullIso f).hom.app A ≫ _)
  unfold transport
  have hc : (equivAb_pullIso f).hom.app A =
      (pullAbIso f).hom.app ((sendAb Y).obj A) ≫
        (abEquiv X).functor.map ((rechartAb_pullIso f).hom.app A) := by
    change 𝟙 _ ≫ (pullAbIso f).hom.app ((sendAb Y).obj A) ≫ 𝟙 _ ≫
      (abEquiv X).functor.map ((rechartAb_pullIso f).hom.app A) ≫ 𝟙 _ = _
    simp
  exact (congrArg (· ≫ (E X).map a) hc).trans
    ((Category.assoc ..).trans
      (congrArg ((pullAbIso f).hom.app ((sendAb Y).obj A) ≫ ·)
        ((abEquiv X).functor.map_comp ((rechartAb_pullIso f).hom.app A) ((sendAb X).map a)).symm))

def germ (A : Native X) (U : X.Etaleᵒᵖ) (s : ((E X).obj A).obj.obj U)
    (p : X.GeomPt) (x : (site X).ptOver U.unop p) : A.stalk p :=
  (s : ((sendAb X).obj A).sheets.Sec U.unop).app p x

lemma germ_ext (A : Native X) (U : X.Etaleᵒᵖ) (s t : ((E X).obj A).obj.obj U)
    (e : ∀ p x, germ A U s p x = germ A U t p x) : s = t :=
  Sheets.Hom.ext (funext fun p => funext (e p))

lemma germ_map {B' : Native X} (g : B ⟶ B') (U : X.Etaleᵒᵖ) (s) (p) (x) :
    germ B' U (((E X).map g).hom.app U s) p x = g.app p (germ B U s p x) :=
  rfl

lemma germ_transport (a : (P f).obj A ⟶ B) (U : Y.Etaleᵒᵖ) (s) (p) (x) :
    germ B ((baseChange f).op.obj U) (((adj f).homEquiv _ _ (transport f a)).hom.app U s) p x =
      a.app p (germ A U s (p.push f) ((models f).sec U.unop p x)) := by
  rw [transport_eq]
  exact ((models f).transportAb_eval (topology_eq X) (topology_eq Y) (adj f)
    (rechartMap f a) U s p x).trans (congrArg (a.app p) (rechart_eval f p _))

/-! ## Constants -/

variable (M : AddCommGrpCat.{1})

abbrev con (X : Scheme.{0}) (M : AddCommGrpCat.{1}) : Native X :=
  AbSh.const (EtSite X) M

def iso (X : Scheme.{0}) (M : AddCommGrpCat.{1}) :
    (const X).obj M ≅ (E X).obj (con X M) :=
  (AbSh.constantIso.{1,0} (topology_eq X)).app M ≪≫
    (abEquiv X).functor.mapIso (pullConstant (send X) M).symm

def value (X : Scheme.{0}) (M : AddCommGrpCat.{1}) (U : X.Etaleᵒᵖ) :
    M ⟶ ((E X).obj (con X M)).obj.obj U :=
  generator X M U ≫ (iso X M).hom.hom.app U

lemma germ_value (U : X.Etaleᵒᵖ) (t) (p) (x) :
    germ (con X M) U (value X M U t) p x = t := by
  let g := (pullConstant (send X) M).inv
  have hu := ConcreteCategory.congr_hom
    (NatTrans.congr_app (AbSh.unit_constantIso.{1,0} (topology_eq X) M) U) t
  exact congrArg (fun s : (AbSh.const (site X) M).sheets.Sec U.unop => g.app p (s p x)) hu

lemma iso_natural (X : Scheme.{0}) {M N : AddCommGrpCat.{1}} (g : M ⟶ N) :
    (const X).map g ≫ (iso X N).hom =
      (iso X M).hom ≫ (E X).map (AbSh.Hom.const _ g.hom) := by
  refine generator_ext M fun U => ?_
  refine (NatTrans.congr_app ((toSheafify_naturality_assoc X.smallEtaleTopology
    ((Functor.const _).map g) (iso X N).hom.hom).symm) U).trans ?_
  refine ConcreteCategory.hom_ext _ _ fun t => ?_
  change value X N U (g t) = ((E X).map (AbSh.Hom.const _ g.hom)).hom.app U (value X M U t)
  refine germ_ext (con X N) U _ _ fun p x => ?_
  rw [germ_value, germ_map, germ_value]
  rfl

abbrev pullCon : (P f).obj (con Y M) ≅ con X M := pullConstant (EtSite.map f) M

def pulledIso : (pullAb f).obj ((const Y).obj M) ≅ (const X).obj M :=
  pullConstantIso _ (equivAb_pullIso f) M (iso Y M) (iso X M)

lemma pulledIso_hom :
    (pulledIso f M).hom ≫ (iso X M).hom =
      (pullAb f).map (iso Y M).hom ≫ transport f (pullCon f M).hom := by
  simp [pulledIso,pullConstantIso,transport,pullCon]

lemma normalized (U : Y.Etaleᵒᵖ) :
    generator Y M U ≫ ((adj f).homEquiv _ _ (pulledIso f M).hom).hom.app U =
      generator X M ((baseChange f).op.obj U) := by
  let V := (baseChange f).op.obj U
  let a := (pullCon f M).hom
  refine (cancel_mono ((iso X M).hom.hom.app V)).mp ?_
  change generator Y M U ≫ (((adj f).homEquiv _ _ (pulledIso f M).hom) ≫
    (pushAb f).map (iso X M).hom).hom.app U = value X M V
  rw [← Adjunction.homEquiv_naturality_right, pulledIso_hom,
    Adjunction.homEquiv_naturality_left]
  refine ConcreteCategory.hom_ext _ _ fun t => ?_
  change ((adj f).homEquiv _ _ (transport f a)).hom.app U (value Y M U t) = _
  refine germ_ext (con X M) V _ _ fun p x => ?_
  rw [germ_transport]
  exact (congrArg (a.app p)
    (germ_value M U t (p.push f) ((models f).sec U.unop p x))).trans
      (germ_value M V t p x).symm

def constants : PullConstant f where
  iso := pulledIso f
  normalized := normalized f

/-! ## Cohomology with arbitrary coefficients -/

local instance sheafify : HasSheafify X.smallEtaleTopology AddCommGrpCat.{1} :=
  ToposInterop.hasSheafifyAb.{1,0} _
def toH (A : Native X) (n : ℕ) : A.H n ≃+ H ((E X).obj A) n :=
  A.compareExt (equivAb X) (iso X (small ℤ)) n

lemma toH_intClass (g : AbSh.intSh (EtSite X) ⟶ B) :
    toH B 0 (B.intClass g) = Abelian.Ext.mk₀ ((iso X (small ℤ)).hom ≫ (E X).map g) :=
  B.compareExt_intClass _ _ g

lemma toH_map {B' : Native X} (a : B.Hom B') (n : ℕ) (x) :
    toH B' n (a.H n x) = Sheaf.H.map ((E X).map a) n (toH B n x) := by
  rw [Sheaf.H.map_apply]
  exact AbSh.compareExt_natural _ _ a _ _

lemma toH_pull (a : (P f).obj A ⟶ B) (n : ℕ) (x) :
    toH B n ((AbSh.Arrow.ofHom (EtSite.map f) a).H n x) =
      pullH (constants f) (transport f a) n (toH A n x) :=
  compare_pull _ (equivAb_pullIso f) (iso Y (small ℤ)) (iso X (small ℤ)) a n x

lemma exact {A B C : Native X} {a : A.Hom B} {b : B.Hom C} (s : AbSh.ShortExact a b) :
    (s.diagram.map (E X)).ShortExact :=
  s.diagram_exact.map_of_exact _

lemma toH_conn {A B C : Native X} {a : A.Hom B} {b : B.Hom C}
    (s : AbSh.ShortExact a b) (n : ℕ) (x) :
    toH A (n+1) (s.conn (Nat.cast_succ n).symm x) =
      (toH C n x).comp (exact s).extClass rfl :=
  AbSh.compareExt_conn (equivAb X) (iso X (small ℤ)) s.diagram_exact n x

/-! ## More on transport -/

lemma transport_nat {A' : Native Y} {B' : Native X}
    (a : (P f).obj A ⟶ B) (a' : (P f).obj A' ⟶ B')
    (u : A ⟶ A') (v : B ⟶ B') (h : a ≫ v = (P f).map u ≫ a') :
    transport f a ≫ (E X).map v = (pullAb f).map ((E Y).map u) ≫ transport f a' := by
  rw [transport,transport,Category.assoc, ← (E X).map_comp,h,(E X).map_comp,
    dsimp% (equivAb_pullIso f).hom.naturality_assoc u]

lemma mate_iso
    {C : Type*} [Category* C] {D : Type*} [Category* D]
    {C' : Type*} [Category* C'] {D' : Type*} [Category* D']
    {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'}
    (s : L ⊣ R) (s' : L' ⊣ R')
    (e : C ≌ C') (g : D ≌ D') (i : e.functor ⋙ L' ≅ L ⋙ g.functor)
    {A : C} {B : D} (a : L.obj A ⟶ B)
    (h : IsIso (s.homEquiv _ _ a)) :
    IsIso (s'.homEquiv _ _ (i.hom.app A ≫ g.functor.map a)) := by
  let t := s'.homEquiv _ _ (i.hom.app A ≫ g.functor.map a)
  have hn (T : C) (b : T ⟶ A) :
      e.functor.map b ≫ t = s'.homEquiv _ _
        (i.hom.app T ≫ g.functor.map ((s.homEquiv T B).symm (b ≫ s.homEquiv _ _ a))) := by
    rw [s.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, g.functor.map_comp,
      ← dsimp% i.hom.naturality_assoc b, s'.homEquiv_naturality_left]
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  let U := e.inverse.obj T
  let j : e.functor.obj U ≅ T := e.counitIso.app T
  rw [← j.homFromEquiv.bijective.of_comp_iff,
    ← e.fullyFaithfulFunctor.homEquiv.bijective.of_comp_iff]
  change Function.Bijective (fun b => (j.inv ≫ e.functor.map b) ≫ t)
  simp only [Category.assoc,hn]
  exact j.homFromEquiv.bijective.comp <|
    (s'.homEquiv _ _).bijective.comp <|
    (i.app U).symm.homFromEquiv.bijective.comp <|
    g.fullyFaithfulFunctor.homEquiv.bijective.comp <|
    (s.homEquiv U B).symm.bijective.comp <|
    (asIso (s.homEquiv _ _ a)).homToEquiv.bijective

lemma transport_mate_iso (a : (P f).obj A ⟶ B)
    (h : IsIso (X := A) (Y := (EtSite.map f).pushAb B) ((EtSite.map f).transposeAb a)) :
    IsIso ((adj f).homEquiv _ _ (transport f a)) := by
  refine mate_iso (Geom.abAdjunction.{1,1,0} (EtSite.map f)) (adj f)
    (equivAb Y) (equivAb X) (equivAb_pullIso f) a ?_
  rw [Geom.abAdjunction,Adjunction.mkOfHomEquiv_homEquiv]
  exact h

end EtID

/-! ## Coefficients presented by a complex concentrated in degree zero -/

namespace CxSh.AsSingle

variable {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S} {W : CxSh T}
variable {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh T}
variable (a : X.AsSingle 0 A) (b : Y.AsSingle 0 B) (c : Z.AsSingle 0 C)
variable (d : W.AsSingle 0 D)

lemma val_lift_apply (p) (x) : a.val.app p (a.lift.app p x) = x :=
  congrArg (fun f => AbSh.Hom.app f p x) a.val_lift

lemma lift_val_apply (p) (x) : a.lift.app p (a.val.app p x) = x :=
  congrArg (fun f => AbSh.Hom.app f p x) a.lift_val

lemma val_bijective (p) : Function.Bijective (a.val.app p) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,a.lift_val_apply p,a.val_lift_apply p⟩

def toSingle : X.Hom (A.single 0) :=
  a.val.liftSingle (by
    rintro p _ ⟨y,rfl⟩
    rw [(a.off p _ (by omega)).allEq y 0,map_zero,map_zero])

lemma toSingle_zero (p) (x) :
    Cx.single.val ((a.toSingle.app p).f 0 x) = a.val.app p x := rfl

lemma toSingle_qiso : a.toSingle.Qiso := by
  refine fun p => Cx.Hom.qiso_of_bijective _ fun i => ?_
  by_cases h : i = 0
  · subst i
    exact (Function.bijective_iff_has_inverse.mpr
      ⟨Cx.single.val,fun _ => rfl,fun _ => rfl⟩ :
        Function.Bijective (Cx.single.mk (A := A.stalk p) 0)).comp (a.val_bijective p)
  · exact ⟨fun _ _ _ => (a.off p i h).allEq ..,
      fun _ => ⟨0, (Cx.single.subsingleton h).allEq ..⟩⟩

attribute [local irreducible] god

def isoH (i : ℤ) : X.Rsections.H i ≃+ A.H i :=
  AddEquiv.ofBijective (a.toSingle.rg.H i) (a.toSingle_qiso.rg i)

def Square (f : X.Hom Y) (g : A.Hom B) : Prop :=
  ∀ p x, b.val.app p ((f.app p).f 0 x) = g.app p (a.val.app p x)

def Compatible (f : X.Arrow W) (g : (f.base.pullAb A).Hom D) : Prop :=
  ∀ p x, d.val.app p ((f.app p).f 0 x) = g.app p (a.val.app (f.base p) x)

lemma toSingle_hom (f : X.Hom Y) (g : A.Hom B) (h : a.Square b f g) :
    b.toSingle.rg.comp f.rg = (g.single 0).rg.comp a.toSingle.rg := by
  rw [← Hom.rg_comp, ← Hom.rg_comp]
  exact congrArg Hom.rg (AbSh.single.lift_ext h)

lemma toSingle_arrow (f : X.Arrow W) (g : (f.base.pullAb A).Hom D) (h : a.Compatible d f g) :
    d.toSingle.rg.comp f.rg =
      ((AbSh.Arrow.ofHom f.base g).single 0).rg.comp a.toSingle.rg := by
  rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp]
  refine congrArg Arrow.rg (Arrow.ext
    ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm) ?_)
  exact fun p => heq_of_eq (Cx.single.lift_ext (h p))

lemma isoH_hom (f : X.Hom Y) (g : A.Hom B) (h : a.Square b f g) (i : ℤ) (x) :
    b.isoH i (f.rg.H i x) = g.H i (a.isoH i x) := by
  have eq := congrArg (fun m => Cx.Hom.H m i x) (a.toSingle_hom b f g h)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at eq
  exact eq

lemma isoH_arrow (f : X.Arrow W) (g : (f.base.pullAb A).Hom D)
    (h : a.Compatible d f g) (i : ℤ) (x) :
    d.isoH i (f.rg.H i x) = (AbSh.Arrow.ofHom f.base g).H i (a.isoH i x) := by
  have eq := congrArg (fun m => Cx.Hom.H m i x) (a.toSingle_arrow d f g h)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at eq
  exact eq

def hom (f : X.Hom Y) : A.Hom B :=
  b.val.comp ((f.term 0).comp a.lift)

lemma square_hom (f : X.Hom Y) : a.Square b f (a.hom b f) := by
  intro p x
  change _ = b.val.app p ((f.app p).f 0 (a.lift.app p (a.val.app p x)))
  rw [lift_val_apply]

def pull (f : X.Arrow W) : (f.base.pullAb A).Hom D :=
  d.val.comp ((f.term 0).hom.comp (f.base.pullAbHom a.lift))

lemma compatible_pull (f : X.Arrow W) : a.Compatible d f (a.pull d f) := by
  intro p x
  change _ = d.val.app p ((f.app p).f 0 (a.lift.app _ (a.val.app _ x)))
  rw [lift_val_apply]

lemma isoH_conn {f : X.Hom Y} {g : Y.Hom Z} {f' : A.Hom B} {g' : B.Hom C}
    (s : ShortExact f g) (t : AbSh.ShortExact f' g')
    (hf : a.Square b f f') (hg : b.Square c g g') {i j : ℤ} (h : i+1=j) (x) :
    a.isoH j (s.rg.δ h x) = t.conn h (c.isoH i x) :=
  (s.rg.naturality (t.single 0).rg a.toSingle.rg b.toSingle.rg c.toSingle.rg
    (a.toSingle_hom b _ _ hf).symm (b.toSingle_hom c _ _ hg).symm h x).symm

lemma exact_ab {f : X.Hom Y} {g : Y.Hom Z} {f' : A.Hom B} {g' : B.Hom C}
    (s : ShortExact f g)
    (hf : a.Square b f f') (hg : b.Square c g g') :
    AbSh.ShortExact f' g' where
  inj p x y h := by
    obtain ⟨x,rfl⟩ := (a.val_bijective p).surjective x
    obtain ⟨y,rfl⟩ := (a.val_bijective p).surjective y
    rw [← hf, ← hf] at h
    exact congrArg _ ((s p).inj _ ((b.val_bijective p).injective h))
  exact p := Function.Exact.of_ladder_addEquiv_of_exact
    (.ofBijective _ (a.val_bijective p)) (.ofBijective _ (b.val_bijective p))
    (.ofBijective _ (c.val_bijective p))
    (AddMonoidHom.ext fun _ => (hf _ _).symm) (AddMonoidHom.ext fun _ => (hg _ _).symm)
    ((s p).exact _)
  surj p x := by
    obtain ⟨x,rfl⟩ := (c.val_bijective p).surjective x
    obtain ⟨x,rfl⟩ := (s p).surj _ x
    exact ⟨_, (hg _ _).symm⟩

lemma push_left_inverse (i : A.Hom B) (j : B.Hom A) (h : j.comp i = .id _)
    (f : Geom S T) (p : T.pt) :
    Function.LeftInverse ((f.pushAbHom j).app p) ((f.pushAbHom i).app p) := by
  have e : (f.pushAbHom j).comp (f.pushAbHom i) = .id _ := by
    refine f.pushAb_ext (fun p x => ?_)
    rw [AbSh.Hom.comp_app, AddMonoidHom.comp_apply, f.counit_pushAbHom, f.counit_pushAbHom]
    exact congrArg (fun m => AbSh.Hom.app m p ((f.counitAb A).app p x)) h
  exact fun x => congrArg (fun m => AbSh.Hom.app m p x) e

lemma transpose_bijective (f : X.Arrow W) (g : (f.base.pullAb A).Hom D)
    (h : a.Compatible d f g)
    (e : ∀ p, Function.Bijective (((f.base.adjoint f rfl).app p).f 0))
    (p : S.pt) : Function.Bijective ((f.base.transposeAb g).app p) := by
  have hc : (f.base.transposeAb g).comp a.val =
      (f.base.pushAbHom d.val).comp ((f.base.adjoint f rfl).term 0) := by
    refine f.base.pushAb_ext (fun q x => ?_)
    simp only [AbSh.Hom.comp_app, AddMonoidHom.comp_apply, f.base.counit_transposeAb,
      f.base.counit_pushAbHom]
    refine (h q x).symm.trans (congrArg (d.val.app q) ?_)
    exact congrArg (fun w => w.f 0 x)
      (eq_of_heq (Arrow.congr_heq_app (f.base.counit_adjoint f rfl).symm q))
  rw [← (a.val_bijective p).of_comp_iff]
  change Function.Bijective (((f.base.transposeAb g).comp a.val).app p)
  rw [hc]
  exact (Function.bijective_iff_has_inverse.mpr ⟨_,
    push_left_inverse _ _ d.lift_val f.base p,
    push_left_inverse _ _ d.val_lift f.base p⟩).comp (e p)

lemma isoH_zero (s : X.globalCx.E 0) (hs : X.Rsections.Cycle (X.intoRsections.f 0 s)) :
    a.isoH 0 (X.Rsections.cl (X.intoRsections.f 0 s)) =
      A.hZero (a.val.onSection _ s) := by
  refine (Cx.Hom.H_cl a.toSingle.rg hs).trans ?_
  change (A.single 0).Rsections.cl ((a.toSingle.rg.comp X.intoRsections).f 0 s) = _
  rw [← a.toSingle.intoRsections]
  exact (A.sectionEquivOn_apply _ 0 (a.val.onSection _ s)).symm

end CxSh.AsSingle

namespace EtID
open AlgebraicGeometry

/-! ## The representatives for the constant sheaf and the absolute identification -/

variable {X Y : Scheme.{0}} {R S : Type} [Ring R] [Ring S]

abbrev C (X : Scheme.{0}) (R : Type) [Ring R] : Native X :=
  con X (small R)

def reps : Representatives where
  c := constants
  C X R _ := (E X).obj (C X R)
  iso X R _ := iso X (small R)

abbrev mapC (X : Scheme.{0}) (u : R →+ S) : (C X R).Hom (C X S) :=
  AbSh.Hom.const _ (smallMap u).hom

abbrev pullC (R : Type) [Ring R] (f : X ⟶ Y) :
    ((P f).obj (C Y R)).Hom (C X R) :=
  (pullCon f (small R)).hom

lemma reps_mapC (X : Scheme.{0}) (u : R →+ S) :
    reps.mapC X u = (E X).map (mapC X u) := by
  change (iso X (small R)).inv ≫ _ ≫ (iso X (small S)).hom = _
  rw [iso_natural,Iso.inv_hom_id_assoc]

lemma reps_pullC (R : Type) [Ring R] (f : X ⟶ Y) :
    reps.pullC R f = transport f (pullC R f) := by
  change (pullAb f).map (iso Y (small R)).inv ≫ (pulledIso f (small R)).hom ≫
    (iso X (small R)).hom = _
  rw [pulledIso_hom, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
    (pullAb f).map_id, Category.id_comp]

attribute [local instance] sheafify

lemma reps_constant (X : Scheme.{0}) (r : R) :
    reps.constantClass X r =
      toH (C X R) 0 ((C X R).intClass (mapC X (zmultiplesHom R r))) := by
  change Abelian.Ext.mk₀ (_ ≫ (iso X (small R)).hom) = _
  rw [iso_natural,toH_intClass]

def model (X : Scheme.{0}) (R : Type) [Ring R] :
    (Et.coeff R X).AsSingle 0 (C X R) :=
  let w := AbSh.constantAsSingle (EtSite X) R 0
  { off := w.off
    val := (AbSh.Hom.const _ AddEquiv.ulift.symm.toAddMonoidHom).comp w.val
    lift := w.lift.comp (AbSh.Hom.const _ AddEquiv.ulift.toAddMonoidHom)
    val_lift := rfl
    lift_val := rfl }

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {K : CxSh (EtSite X)} {L : CxSh (EtSite X)} {N : CxSh (EtSite Y)}
variable {A B : Native X} {D : Native Y}
variable (k : K.AsSingle 0 A) (l : L.AsSingle 0 B) (natl : N.AsSingle 0 D)

def toMath (n : ℕ) : K.Rsections.H n ≃+ H ((E X).obj A) n :=
  (k.isoH n).trans (toH A n)

lemma toMath_map (u : K.Hom L) (g : A.Hom B) (h : k.Square l u g) (n : ℕ) (x) :
    toMath l n (u.rg.H n x) =
      Sheaf.H.map ((E X).map g) n (toMath k n x) := by
  rw [toMath,AddEquiv.trans_apply,k.isoH_hom l u g h,toH_map]; rfl

lemma toMath_pull (f : X ⟶ Y) (u : ((EtSite.map f).pullCx N).Hom K)
    (g : (P f).obj D ⟶ A) (h : natl.Compatible k (.ofHom _ u) g) (n : ℕ) (x) :
    toMath k n ((CxSh.Arrow.ofHom _ u).rg.H n x) =
      pullH (constants f) (transport f g) n (toMath natl n x) := by
  rw [toMath, AddEquiv.trans_apply,
    natl.isoH_arrow k (CxSh.Arrow.ofHom (EtSite.map f) u) g h]
  exact toH_pull f g n (natl.isoH n x)

lemma toMath_conn {Q : CxSh (EtSite X)} {F : Native X} (q : Q.AsSingle 0 F)
    {u : K.Hom L} {v : L.Hom Q} {g : A.Hom B} {w : B.Hom F}
    (s : CxSh.ShortExact u v) (t : AbSh.ShortExact g w)
    (h : k.Square l u g) (h' : l.Square q v w) (n : ℕ) (x) :
    toMath k (n+1) (s.rg.δ (Nat.cast_succ n).symm x) =
      (toMath q n x).comp (exact t).extClass rfl := by
  rw [toMath,AddEquiv.trans_apply,k.isoH_conn l q s t h h', toH_conn]; rfl

lemma model_const (X : Scheme.{0}) (r : R) :
    (model X R).isoH 0 (Et.constClass X r) =
      (C X R).intClass (mapC X (zmultiplesHom R r)) := by
  rw [← Et.cl_aug]
  refine ((model X R).isoH_zero ((Et.coeffConst X R).f 0 (Cx.single.mk 0 r))
    (Et.cycle_aug r)).trans ?_
  refine congrArg (C X R).hZero (Sheets.Hom.ext (funext fun p => funext fun _ => ?_))
  change ULift.up r = ULift.up (zmultiplesHom R r 1)
  simp

lemma model_map (X : Scheme.{0}) (u : R →+ S) :
    (model X R).Square (model X S) (Et.coeffPost X u) (mapC X u) :=
  fun _ _ => rfl

lemma model_pull (f : X ⟶ Y) :
    (model Y R).Compatible (model X R) (.const (EtSite.map f) (.id _)) (pullC R f) :=
  fun _ _ => rfl

def absolute : Absolute reps where
  iso X R _ := toMath (model X R)
  constant X _ _ r := by
    rw [reps_constant]
    exact congrArg (toH (C X _) 0) (model_const X r)
  post X R S _ _ u n x := by
    rw [reps_mapC]
    exact toMath_map (model X R) (model X S) _ _ (model_map X u) n x
  pull {X Y} f R _ n x := by
    rw [reps_pullC]
    let a : (Et.coeff R Y).Arrow (Et.coeff R X) := .const (EtSite.map f) (.id _)
    exact toMath_pull (model X R) (model Y R) f a.hom (pullC R f) (model_pull f) n x

end EtID
end OAI.NumberTheory.Transcendence
