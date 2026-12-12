module

public import OAI.NumberTheory.Transcendence.Geo.Spread.Scope
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base

/-! # Uniform families of SFT schemes

Logical-relation wrappers over a tower S indexed by a directed preorder I with
an extra formal top. Given a cutoff c ∈ I, sequences may only be defined on
Scope c, the indices after c.

* `Unif S X` is a uniform structure on a sequence X of SFT schemes on Scope c:
  coherent cartesian arrows, plus all structural maps finitely presented.
* `UX.Hom UY f` means the sequence of arrows f is uniform (natural).
* If S is good we can spread out objects and maps uniformly using
  `spread_obj` and `UX.spread_hom`. For properties and equalities use
  `hf.spread` and `hf.eq`, which give a conclusion eventually in
  stages (Scope c), or on every later scope using `.from_scope`.
* Restrict to later scopes using `UX.res`, `hf.res`.
* Form products, base object, base changes of a fixed SFT along compatible
  base maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Spread

open Filter CategoryTheory Limits AlgebraicGeometry
universe u
variable {I : Type u} [Preorder I] {c d : I}


instance [IsDirectedOrder I] : Stages (Scope c) := by
  refine .of _ ⟨_, Scope.of_ne_top c le_rfl⟩ ?_
  intro i hi j hj
  obtain ⟨a, ha, rfl⟩ := Scope.exists_of hi
  obtain ⟨b, hb, rfl⟩ := Scope.exists_of hj
  obtain ⟨e, hae, hbe⟩ := exists_ge_ge a b
  exact ⟨_, Scope.of_ne_top e (ha.trans hae), Scope.of_le_of.mpr hae, Scope.of_le_of.mpr hbe⟩

theorem _root_.Filter.Eventually.from_scope [IsDirectedOrder I] {P : Scope c → Prop}
    (h : ∀ᶠ i in stages (Scope c), P i) :
    From c fun d hcd => ∀ i : Scope d, P (i.up hcd) := by
  obtain ⟨j, hj, h⟩ := eventually_stages.mp h
  obtain ⟨a, ha, rfl⟩ := Scope.exists_of hj
  exact From.shift ha (.of_forall fun d had i => h _ ((i.up had).le))

variable (S : Tower (WithTop I))

/-- Restriction to a tail. -/
abbrev Tower.onScope (c : I) : Tower (Scope c) := S.reindex Scope.idx Scope.mono_idx

instance [IsDirectedOrder I] [S.Good] : (S.onScope c).Good := by
  let : Nonempty I := ⟨c⟩
  refine S.good_reindex _ _ rfl (fun _ hi => mt Scope.idx_eq_top.mp hi) ?_
  intro j hj
  obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  obtain ⟨b, hab, hcb⟩ := exists_ge_ge a c
  exact ⟨_, Scope.of_ne_top b hcb, WithTop.coe_le_coe.mpr hab⟩


/-- A compatible uniform structure on a sequence of SFT schemes. -/
structure Unif (X : ∀ i : Scope c, SFT (S.obj i.idx)) where
  fp (i : Scope c) : IsFP (X i).π
  cart : ∀ {i j : Scope c}, (h : i ≤ j) → SFT.Cart (S.map (Scope.mono_idx h)) (X j) (X i)
  cart_refl (i : Scope c) : (cart (le_refl i)).hom = 𝟙 _
  cart_comp {i j k : Scope c} (h : i ≤ j) (g : j ≤ k) :
    (cart g).hom ≫ (cart h).hom = (cart (h.trans g)).hom

namespace Unif

variable {S} {X Y Z : ∀ i : Scope c, SFT (S.obj i.idx)}
variable (UX : Unif S X) (UY : Unif S Y)

include UX in
theorem lfp (i : Scope c) : LocallyOfFinitePresentation (X i).π :=
  (UX.fp i).toLocallyOfFinitePresentation

def tower : Tower (Scope c) where
  obj i := (X i).X
  map h := (UX.cart h).hom
  map_refl := UX.cart_refl
  map_comp := UX.cart_comp

theorem cartesian : UX.tower.Cartesian (S.onScope c) (fun i => (X i).π) :=
  fun _ _ h => (UX.cart h).pb

instance [IsDirectedOrder I] [S.Good] : UX.tower.Good :=
  UX.cartesian.good UX.fp

def res (hcd : c ≤ d) : Unif S (fun i : Scope d => X (i.up hcd)) where
  fp _ := UX.fp _
  cart h := UX.cart (Scope.mono_up hcd h)
  cart_refl _ := UX.cart_refl _
  cart_comp _ _ := UX.cart_comp _ _

attribute [simp] cart_refl
attribute [reassoc (attr := simp)] cart_comp


@[simp] theorem res_cart (hcd : c ≤ d) {i j : Scope d} (h : i ≤ j) :
    (UX.res hcd).cart h = UX.cart (Scope.mono_up hcd h) := rfl

/-- Naturality, or uniformity, of a sequence of SFT arrows. -/
def Hom (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), (UX.cart h).Comm (UY.cart h) (f j) (f i)

theorem hom_id : UX.Hom UX (fun _ => 𝟙 _) :=
  fun _ _ h => (UX.cart h).comm_id

theorem hom_fp (i : Scope c) (f : X i ⟶ Y i) (u : Unif S X) : IsFP f.hom :=
  have : IsFP (f.hom ≫ (Y i).π) := f.over.symm ▸ u.fp i
  IsFP.of_comp _ (Y i).π

namespace Hom

variable {UX UY} {UZ : Unif S Z} {f : ∀ i, X i ⟶ Y i} (hf : UX.Hom UY f)
include hf

theorem comm {i j : Scope c} (h : i ≤ j) : (UX.cart h).Comm (UY.cart h) (f j) (f i) := hf h

theorem cartesian : UX.tower.Cartesian UY.tower (fun i => (f i).hom) :=
  fun _ _ h => (hf h).pb

theorem comp {g : ∀ i, Y i ⟶ Z i} (hg : UY.Hom UZ g) :
    UX.Hom UZ (fun i => f i ≫ g i) :=
  fun _ _ h => (hf h).comp (hg h)

theorem res (hcd : c ≤ d) :
    (UX.res hcd).Hom (UY.res hcd) (fun i => f (i.up hcd)) :=
  fun _ _ h => hf (Scope.mono_up hcd h)


variable [IsDirectedOrder I] [S.Good]

/-- Spreading an equality; combine with Eventually.from_scope for a statement about
all indices on each later tail. -/
theorem eq {g : ∀ i, X i ⟶ Y i} (hg : UX.Hom UY g) (h : f ⊤ = g ⊤) :
    ∀ᶠ i in stages (Scope c), f i = g i :=
  (UY.cartesian.eventually_eq (fun i => (Y i).sft.toLocallyOfFiniteType)
    hf.cartesian.natural hg.cartesian.natural
    (fun i => (f i).over.trans (g i).over.symm)
    (congrArg SFT.Hom.hom h)).mono fun _ => SFT.Hom.ext

/-- Spreading a property of the arrows. -/
theorem spread (P : MorphismProperty Scheme.{u}) [Spreads P] (h : P (f ⊤).hom) :
    ∀ᶠ i in stages (Scope c), P (f i).hom :=
  hf.cartesian.spread P
    (fun i => (hom_fp i (f i) UX).toLocallyOfFinitePresentation) h

theorem isIso [BasicFacts.{u}] (h : IsIso (f ⊤)) :
    ∀ᶠ i in stages (Scope c), IsIso (f i) :=
  (hf.spread (@IsIso Scheme.{u} _) (show IsIso (f ⊤).hom from inferInstance)).mono
    fun i hi => @SFT.isIso_of_hom _ _ _ (f i) hi

end Hom

include UX in
/-- Spreading a property of the schemes. -/
theorem spread [IsDirectedOrder I] [S.Good]
    (P : MorphismProperty Scheme.{u}) [Spreads P] (h : P (X ⊤).π) :
    ∀ᶠ i in stages (Scope c), P (X i).π :=
  UX.cartesian.spread P UX.lfp h


/-- Spreading an arrow at the apex, between uniform families. -/
theorem spread_hom [IsDirectedOrder I] [S.Good] (f : X ⊤ ⟶ Y ⊤) :
    From c fun d hcd =>
      Lifts (fun i : Scope d => X (i.up hcd) ⟶ Y (i.up hcd)) f
        ((UX.res hcd).Hom (UY.res hcd)) := by
  refine (UY.cartesian.descends UY.lfp UX.cartesian.natural f.hom f.over).from_scope.mono ?_
  intro d hcd hd
  obtain ⟨g, hg, o, e⟩ := (UY.res hcd).cartesian.extend_top
    (UX.res hcd).cartesian.natural f.hom f.over (hd ⊥)
  exact .intro (fun i => ⟨g i, o i⟩) (SFT.Hom.ext e) (fun _ _ h => (hg h).symm)

theorem spread_iso [IsDirectedOrder I] [S.Good] [BasicFacts.{u}] (e : X ⊤ ≅ Y ⊤) :
    From c fun d hcd =>
      Lifts (fun i : Scope d => X (i.up hcd) ≅ Y (i.up hcd)) e
        (fun f => (UX.res hcd).Hom (UY.res hcd) (fun i => (f i).hom)) := by
  refine (UX.spread_hom UY e.hom).bind ?_
  rintro b hcb ⟨f, hf⟩
  refine (hf.isIso e.isIso_hom).from_scope.mono ?_
  intro d hbd hd
  refine .intro (fun i => @asIso _ _ _ _ _ (hd i)) (Iso.ext ?_) (hf.res hbd)
  rfl

end Unif


/-- Every finitely presented SFT scheme spreads out uniformly. -/
theorem spread_obj [Nonempty I] [IsDirectedOrder I] [S.Good] [BasicFacts.{u}]
    (X : SFT (S.obj ⊤)) (fp : IsFP X.π) :
    ∀ᶠ c in atTop, Lifts (fun i : Scope c => SFT (S.obj i.idx)) X
      (fun Y => Nonempty (Unif S Y)) := by
  obtain ⟨j, hj, A, p, a, hp, ha⟩ := (Approximation.descends S X.π).exists_stage
  obtain ⟨c, rfl⟩ := WithTop.ne_top_iff_exists.mp hj
  let T := S.onScope c
  let Z (i : Scope c) :
      Σ' B : Scheme.{u}, Σ' f : B ⟶ A, Σ' g : B ⟶ T.obj i, IsPullback f g p (T.map bot_le) :=
    Scope.cases ⟨_, a, X.π, ha⟩ (fun _ _ =>
      ⟨_, pullback.fst .., pullback.snd .., .of_hasPullback ..⟩) i
  let g i := (Z i).2.2.1
  have pconst := Tower.cartesian_const (I := Scope c) p
  let W := Tower.ofPullback pconst.natural T.natural_bot (fun i => (Z i).2.2.2)
  have hg : W.Cartesian T g := pconst.ofPullback _ _
  have hfp (i : Scope c) : IsFP (g i) :=
    MorphismProperty.of_isPullback (P := @IsFP) (Z i).2.2.2 hp
  have : W.Good := hg.good hfp
  have hs : IsSeparated (g ⊤) := X.sft.toIsSeparated
  refine From.start c ((hg.spread (@IsSeparated)
    (fun i => (hfp i).toLocallyOfFinitePresentation) hs).from_scope.mono ?_)

  intro d hcd hd
  have sft (i : Scope d) : IsSFT (g (i.up hcd)) := by
    have := hd i; have := hfp (i.up hcd)
    constructor
  exact .intro (fun i => @SFT.mk _ _ _ (sft i)) rfl ⟨{
    fp := fun i => hfp _
    cart := fun h => ⟨_, hg (Scope.mono_up hcd h)⟩
    cart_refl := fun _ => W.map_refl _
    cart_comp := fun h k => W.map_comp _ _
  }⟩


theorem spread_obj_from [IsDirectedOrder I] [S.Good] [BasicFacts.{u}]
    (X : SFT (S.obj ⊤)) (fp : IsFP X.π) (c : I) :
    From c fun d _ => Lifts (fun i : Scope d => SFT (S.obj i.idx)) X
      (fun Y => Nonempty (Unif S Y)) := by
  let : Nonempty I := ⟨c⟩
  exact (spread_obj S X fp).mono fun _ h _ => h

namespace Unif

def base (c : I) : Unif S (fun i : Scope c => SFT.base (S.obj i.idx)) where
  fp _ := inferInstanceAs (IsFP (𝟙 _))
  cart _ := .base _
  cart_refl _ := S.map_refl _
  cart_comp _ _ := S.map_comp _ _

@[simp] theorem res_base (h : c ≤ d) : (base S c).res h = base S d := rfl

variable {S} {X Y Z W : ∀ i : Scope c, SFT (S.obj i.idx)}
variable (UX : Unif S X) (UY : Unif S Y)

theorem hom_toBase : UX.Hom (base S c) (fun i => (X i).toBase) :=
  fun _ _ _ => SFT.Cart.comm_toBase _

def prod : Unif S (fun i => (X i).prod (Y i)) where
  fp i := by
    have := UX.fp i; have := UY.fp i
    exact inferInstanceAs (IsFP (pullback.fst .. ≫ (X i).π))
  cart h := (UX.cart h).prod (UY.cart h)
  cart_refl i := by
    apply (SFT.prod_pb (X i) (Y i)).hom_ext <;> simp
  cart_comp {i _ _} _ _ := by
    apply (SFT.prod_pb (X i) (Y i)).hom_ext <;> simp


@[simp] theorem res_prod (h : c ≤ d) :
    (UX.prod UY).res h = (UX.res h).prod (UY.res h) := rfl

theorem hom_fst : (UX.prod UY).Hom UX (fun _ => SFT.fst ..) :=
  fun _ _ _ => SFT.Cart.comm_fst ..

theorem hom_snd : (UX.prod UY).Hom UY (fun _ => SFT.snd ..) :=
  fun _ _ _ => SFT.Cart.comm_snd ..

variable {UX UY} {UZ : Unif S Z} {UW : Unif S W}

theorem Hom.pair {f : ∀ i, X i ⟶ Y i} {g : ∀ i, X i ⟶ Z i}
    (hf : UX.Hom UY f) (hg : UX.Hom UZ g) :
    UX.Hom (UY.prod UZ) (fun i => SFT.pair (f i) (g i)) :=
  fun _ _ h => (hf h).pair (hg h)

theorem Hom.prodMap {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ W i}
    (hf : UX.Hom UZ f) (hg : UY.Hom UW g) :
    (UX.prod UY).Hom (UZ.prod UW) (fun i => SFT.prodMap (f i) (g i)) :=
  fun _ _ h => (hf h).prodMap (hg h)

theorem Hom.inv {f : ∀ i, X i ≅ Y i} (hf : UX.Hom UY (fun i => (f i).hom)) :
    UY.Hom UX (fun i => (f i).inv) :=
  fun _ _ h => (hf h).inv

end Unif


/-- A fixed-base structure over a scheme. -/
def FixedBase {B : Scheme.{u}} (b : ∀ i : Scope c, S.obj i.idx ⟶ B) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), S.map (Scope.mono_idx h) ≫ b i = b j

namespace FixedBase

variable {S} {B : Scheme.{u}} {b : ∀ i : Scope c, S.obj i.idx ⟶ B} (hb : FixedBase S b)
include hb

theorem res (h : c ≤ d) : FixedBase S (fun i : Scope d => b (i.up h)) :=
  fun _ _ hij => hb (Scope.mono_up h hij)

theorem natural : (S.onScope c).Natural (Tower.const _ B) b :=
  fun _ _ h => (hb h).trans (Category.comp_id _).symm

variable {A D : SFT B} {X Y : ∀ i : Scope c, SFT (S.obj i.idx)}
variable (x : ∀ i, SFT.Cart (b i) (X i) A)

def unif (fp : IsFP A.π) : Unif S X :=
  let t := Tower.cartesian_const (I := Scope c) A.π
  let T := Tower.ofPullback t.natural hb.natural (fun i => (x i).pb)
  { fp := fun i => MorphismProperty.of_isPullback (P := @IsFP) (x i).pb fp
    cart := fun h => ⟨T.map h, t.ofPullback hb.natural (fun i => (x i).pb) h⟩
    cart_refl := T.map_refl
    cart_comp := T.map_comp }

@[simp] theorem res_unif (fp : IsFP A.π) (h : c ≤ d) :
    (hb.unif x fp).res h = (hb.res h).unif (fun i => x (i.up h)) fp := rfl


@[reassoc] theorem unif_comp (fp : IsFP A.π) {i j : Scope c} (h : i ≤ j) :
    ((hb.unif x fp).cart h).hom ≫ (x i).hom = (x j).hom :=
  (Tower.pbMap_fst (Tower.cartesian_const A.π).natural hb.natural
    (fun i => (x i).pb) h).trans (Category.comp_id _)

theorem hom_unif (y : ∀ i, SFT.Cart (b i) (Y i) D) (fp : IsFP A.π) (fp' : IsFP D.π)
    (f : A ⟶ D) (g : ∀ i, X i ⟶ Y i) (hg : ∀ i, (x i).Comm (y i) (g i) f) :
    (hb.unif x fp).Hom (hb.unif y fp') g := by
  intro i j h
  unfold SFT.Cart.Comm
  apply (y i).pb.hom_ext
  · simp only [Category.assoc, unif_comp, (hg _).eq, unif_comp_assoc]
  · simp

abbrev baseChange (A : SFT B) (fp : IsFP A.π) :
    Unif S (fun i => A.baseChange (b i)) :=
  hb.unif (fun i => A.cart (b i)) fp

theorem hom_baseChange (f : A ⟶ D) (fp : IsFP A.π) (fp' : IsFP D.π) :
    (hb.baseChange A fp).Hom (hb.baseChange D fp') (fun i => f.baseChange (b i)) :=
  hb.hom_unif _ _ _ _ f _ (fun _ => SFT.comm_baseChange ..)

end FixedBase

end OAI.NumberTheory.Transcendence.Spread
