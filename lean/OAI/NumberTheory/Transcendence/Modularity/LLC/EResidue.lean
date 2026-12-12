module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.TGeneric
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDescent
public import OAI.NumberTheory.Transcendence.Deep.Kummer.Purity
public import OAI.NumberTheory.Transcendence.Deep.Et.Tuft
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import Mathlib.Topology.Separation.DisjointCover


noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace IsTuft

variable {X Y : Scheme.{0}}

open TopologicalSpace

variable [IsTuft Y] (f : X ⟶ Y)

lemma section_of_local (h : ∀ y ∈ closedPoints Y,
    ∃ U : Y.Opens, y ∈ U ∧ ∃ s : U.toScheme ⟶ X, s ≫ f = U.ι) :
    ∃ s, s ≫ f = 𝟙 Y := by
  choose U hu s hs using fun i : closedPoints Y => h i i.2
  choose V hv hi hsub using fun i : closedPoints Y =>
    basis i i.2 _ (U i).isOpen (hu i)
  obtain ⟨t, ht⟩ := closedCompact.elim_finite_subcover V (fun i => (hv i).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hi ⟨y, hy⟩⟩)
  -- disjoint clopen refinement as in Mathlib.Topology.Separation.DisjointCover
  obtain ⟨W, hWV, he, hd⟩ := Fintype.exists_disjointed_le
    (fun i : t => (⟨V i, hv i⟩ : Clopens Y))
  simp only [← SetLike.coe_set_eq, Clopens.coe_finset_sup, Finset.mem_univ, Set.iUnion_true] at he
  let Z (i) : Y.Opens := (W i).toOpens
  have cover : iSup Z = ⊤ := top_unique fun x _ => all_of_closedPoints (iSup Z).isOpen (by
    rw [Opens.coe_iSup]
    change _ ⊆ ⋃ i, (W i : Set Y)
    rw [he]
    exact ht.trans (Set.iUnion₂_subset fun i h => fun _ hy => Set.mem_iUnion.mpr ⟨⟨i,h⟩,hy⟩)) x
  let c := Y.openCoverOfIsOpenCover Z cover
  have zu (i) : Z i ≤ U i := fun _ h => hsub i (hWV i h)
  refine ⟨c.glueMorphisms (fun i => Y.homOfLE (zu i) ≫ s (i : t).val) ?_, c.hom_ext _ _ ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      rw [show pullback.fst (c.f i) (c.f i) = _ from (cancel_mono (c.f i)).mp pullback.condition]
    have : IsEmpty ((pullback (c.f i) (c.f j)) : Scheme) := ⟨fun x => by
      have h : (pullback.fst (c.f i) (c.f j) ≫ c.f i) x ∈ W i ⊓ W j := by
        exact ⟨(pullback.fst (c.f i) (c.f j) x).property, by rw [pullback.condition]; exact
          (pullback.snd (c.f i) (c.f j) x).property⟩
      rw [disjoint_iff.mp (hd e)] at h
      exact h⟩
    exact isInitialOfIsEmpty.hom_ext ..
  · intro i
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    let k : t := i
    change (Y.homOfLE (zu k) ≫ s k.val) ≫ f = (Z k).ι ≫ 𝟙 Y
    rw [Category.assoc, hs, Category.comp_id]
    exact Y.homOfLE_ι (zu k)

open IsLocalRing

public lemma smooth_section [Smooth f]
    (h : ∀ y ∈ closedPoints Y, ∃ (Z : Scheme.{0}) (t : Z ⟶ X),
      IsClosedImmersion (t ≫ f) ∧ y ∈ Set.range (t ≫ f)) :
    ∃ s, s ≫ f = 𝟙 Y := by
  refine section_of_local f (fun y hy => ?_)
  have := strict _ hy
  obtain ⟨Z,t,hc,he⟩ := h y hy
  let R := Y.presheaf.stalk y
  let g : Sp R ⟶ Y := Y.fromSpecStalk y
  let r := Sp.map (residue R) ≫ g
  have : Surjective (pullback.snd (t ≫ f) r) := ⟨fun x => by
    change x ∈ Set.range _
    rw [Scheme.Pullback.range_snd]
    change r x ∈ Set.range _
    have : r x = y := (congrArg g (spMap_field_closed _ x)).trans Scheme.fromSpecStalk_closedPoint
    rwa [this]⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd (t ≫ f) r)
  obtain ⟨l,hl,-⟩ := Hensel.exists_lift f g
    (inv (pullback.snd (t ≫ f) r) ≫ pullback.fst _ _ ≫ t)
    (by rw [Category.assoc, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc])
  obtain ⟨U,hy,b,-,hb⟩ := spread_stalk y f (𝟙 Y) l (by rw [Category.comp_id]; exact hl)
  exact ⟨U,hy,b,hb.trans (Category.comp_id _)⟩

end IsTuft

namespace Modularity.LLC.AtTrait

open OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber Arith Arith.Local

variable (q : Nat.Primes) (n : ℕ) {X Y Z : Scheme.{0}}

@[expose] public section

abbrev V (X : Scheme.{0}) : Type 1 := Et.cohom (ZMod n) X 1

def pull (f : X ⟶ Y) : V n Y →ₗ[ZMod n] V n X :=
  Et.pullH _ f _

@[simp] lemma pull_id (a : V n X) : pull n (𝟙 X) a = a := by
  rw [pull, Et.pullH_id]; rfl

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a) :
    pull n (f ≫ g) a = pull n f (pull n g a) := by
  rw [pull, Et.pullH_comp]; rfl

variable {n} {n' : ℕ}

def post (φ : ZMod n →+ ZMod n') : V n X →+ V n' X :=
  (Et.post X φ).H 1

lemma post_pull (φ : ZMod n →+ ZMod n') (f : X ⟶ Y) (a) :
    post φ (pull n f a) = pull n' f (post φ a) :=
  by
    have h := congrArg (fun g => g.H 1) (Et.post_pull φ f)
    simp only [Cx.Hom.comp_H] at h
    exact DFunLike.congr_fun h a

variable (n) (X)

abbrev S := Fiber X (kBar q)
abbrev Whole := Fiber X (UR q)
abbrev Eta := Fiber X (UrFrac q)
abbrev Geo := Fiber X (Qpbar q)

abbrev i : S q X ⟶ Whole q X := base X _ _
abbrev j : Eta q X ⟶ Whole q X := base X _ _
abbrev k : Geo q X ⟶ Eta q X := base X _ _

variable {q n X}

def Inert (x : V n (Geo q X)) : Prop :=
  ∀ g ∈ inertia q, pull n (gal X _ g) x = x

lemma inert_k (a : V n (Eta q X)) : Inert (pull n (k q X) a) := by
  intro g hg
  rw [← pull_comp, k, ← base_gal, gal_inertia_UrFrac _ hg, Category.comp_id]

section

variable (q n X) [IsProper (toZ X)] [NeZero n] [EtProperBaseChange.{0}]

lemma bijective_i : Function.Bijective (pull n (i q X)) :=
  bmap_bijective ..

def spec : V n (S q X) →ₗ[ZMod n] V n (Geo q X) :=
  pull n (k q X) ∘ₗ pull n (j q X) ∘ₗ
  (LinearEquiv.ofBijective _ (bijective_i q n X)).symm.toLinearMap

variable {q n X}

lemma spec_i (x : V n (Whole q X)) :
    spec q n X (pull n (i q X) x) = pull n (k q X) (pull n (j q X) x) := by
  simp [spec]

lemma inert_spec (x) : Inert (spec q n X x) :=
  inert_k _

lemma spec_xmap [IsProper (toZ Y)] (f : X ⟶ Y) (x) :
    spec q n X (pull n (xmap _ f) x) = pull n (xmap _ f) (spec q n Y x) := by
  obtain ⟨y,rfl⟩ := (bijective_i _ _ _).surjective x
  rw [spec_i, ← pull_comp, xmap_base, pull_comp, spec_i]
  simp only [← pull_comp, k, j, xmap_base_assoc, xmap_base]

lemma spec_gal (g : GQp q) (x) :
    spec q n X (pull n (gal _ _ g) x) = pull n (gal _ _ g) (spec q n X x) := by
  obtain ⟨y,rfl⟩ := (bijective_i _ _ _).surjective x
  rw [spec_i, ← pull_comp, ← base_gal, pull_comp, spec_i]
  simp only [← pull_comp, k, j, base_gal, base_gal_assoc]

lemma post_spec [NeZero n'] (φ : ZMod n →+ ZMod n') (x) :
    post φ (spec q n X x) = spec q _ X (post φ x) := by
  obtain ⟨y,rfl⟩ := (bijective_i _ _ _).surjective x
  rw [spec_i, post_pull, post_pull, post_pull, spec_i]

end

/-! ## The section -/

/-- Integral traits with a section of the volume map. -/
structure Split (q : Nat.Primes) (X : Scheme.{0}) where
  D : Scheme.{0}
  v : X ⟶ D
  [finite : IsFinite (toZ D)]
  [connected : GeometricallyConnected v]
  s : Whole q D ⟶ Whole q X
  sv : s ≫ xmap _ v = 𝟙 _

attribute [instance] Split.finite Split.connected

namespace Split
variable (B : Split q X)
variable (R : Type) [CommRing R]

instance vm : GeometricallyConnected (xmap R B.v) :=
  xmap_property @GeometricallyConnected _ _ inferInstance

instance : IsFinite (snd B.D R) :=
  snd_property @IsFinite _ _ inferInstance

lemma tuft [StrictHenselian R] : IsTuft (Fiber B.D R) :=
  IsTuft.of_integral (snd _ _) (isStrictCenter_closedPoint _)

lemma zero [StrictHenselian R] : Subsingleton (V n (Fiber B.D R)) := by
  have := B.tuft R
  exact Et.cohom_tuft _ one_ne_zero

lemma k_v (y : V n (Eta q B.D)) :
    pull n (k q X) (pull n (xmap _ B.v) y) = 0 := by
  rw [← pull_comp, ← xmap_base, pull_comp]
  exact (congrArg _ ((B.zero _).elim _ 0)).trans (map_zero _)

section
variable [Algebra (UR q) R]

def sec : Fiber B.D R ⟶ Fiber X R :=
  (isPullback_both B.v (algebraMap (UR q) R)).lift (𝟙 _) (base B.D (UR q) R ≫ B.s)
    (by rw [Category.id_comp, Category.assoc, B.sv, Category.comp_id])

lemma sec_v : B.sec R ≫ xmap R B.v = 𝟙 _ :=
  (isPullback_both B.v (algebraMap (UR q) R)).lift_fst ..

lemma sec_base : B.sec R ≫ Fiber.base X (UR q) R = Fiber.base B.D (UR q) R ≫ B.s :=
  (isPullback_both B.v (algebraMap (UR q) R)).lift_snd ..

end

variable [IsProper (toZ X)] [NeZero n] [EtProperBaseChange.{0}]

omit [EtProperBaseChange] in
private lemma closure_aux (R S : Type) [Field R] [Field S] [Algebra R S]
    [Algebra.IsAlgebraic R S] [IsAlgClosed S] :
    IsAlgClosure R S := ⟨inferInstance, inferInstance⟩

lemma descent (z : V n (Geo q X)) (hz : Inert z) (y : V n (Eta q B.D)) :
    ∃! a, pull n (k q X) a = z ∧ pull n (B.sec _) a = y := by
  have := closure_aux (UrFrac q) (Qpbar q)
  refine Et.descent_one (isPullback_bmap X (algebraMap (UrFrac q) (Qpbar q)))
    _ _ (B.sec_v _) (b := snd _ _) (by simp [xmap])
    (fun x => isOfFinAddOrder_of_finite x) z ?_ y
  intro σ
  let g : GQp q := σ.restrictScalars ℚ_[q]
  have hg : g ∈ inertia q := inertia_iff_fixes_UrFrac.mpr σ.commutes
  refine ⟨gal X _ g, ?_, ?_, hz g hg⟩
  · change _ ≫ base X (UrFrac q) (Qpbar q) = _
    rw [← base_gal, gal_inertia_UrFrac X hg, Category.comp_id]
  · rw [gal, bmap, map_snd, gMap_Qpbar]; rfl

include B in
lemma lift_k {z : V n (Geo q X)} (hz : Inert z) :
    ∃ a, pull n (k q X) a = z := by
  obtain ⟨a,⟨ha,-⟩,-⟩ := B.descent _ hz 0
  exact ⟨_, ha⟩

/-- Normalize by subtracting the pullback of the section restriction.
Then agreement on geometric generic fiber is exactly agreement. -/
lemma k_eq_j (a : V n (Eta q X)) (x : V n (Whole q X)) :
    pull n (k q X) a = spec q n X (pull n (i q X) x) ↔
      a - pull n (xmap _ B.v ≫ B.sec _) a = pull n (j q X) x := by
  have e : pull n (k q X) a =
      pull n (k q X) (a - pull n (xmap _ B.v ≫ B.sec _) a) := by
    rw [map_sub, pull_comp, k_v, sub_zero]
  rw [spec_i, e]
  refine ⟨fun h => ?_, congrArg _⟩
  refine (B.descent _ (inert_k _) 0).unique ⟨h,?_⟩ ⟨rfl,?_⟩
  · rw [map_sub, ← pull_comp, ← Category.assoc, sec_v, Category.id_comp, sub_self]
  · rw [← pull_comp, sec_base, pull_comp, (B.zero _).elim (pull n B.s x) 0, map_zero]

end Split

instance : QuasiCompact (j q X) :=
  bmap_property @QuasiCompact _ _ inferInstance

instance [IsProper (toZ X)] [Flat (toZ X)] : IsDominant (j q X) := by
  have : IsDominant (Sp.map (algebraMap (UR q) (UrFrac q))) :=
    Et.sp_dominant (IsFractionRing.injective _ _)
  constructor
  change Dense (Set.range _)
  rw [j, base, range_bmap]
  exact Dense.preimage (Sp.map _).denseRange (snd _ _).isOpenMap

lemma Split.injective_spec (B : Split q X) [IsProper (toZ X)] [Flat (toZ X)]
    (hr : ∀ x, IsRegularLocalRing ((Whole q X).Os x))
    [NeZero n] [EtProperBaseChange.{0}] [EtLocalBC.{0}] :
    Function.Injective (spec q n X) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := (bijective_i _ _ _).surjective x
  have w := (B.k_eq_j (n := n) 0 y).mp (by rw [hx, map_zero])
  rw [map_zero, sub_self, ← map_zero (pull n (j q X))] at w
  rw [← (Et.connectedTubes_of_regular _ hr).injective w, map_zero]

abbrev Root (q : Nat.Primes) (n : ℕ) := KummerRoot.On n (Sp (UR q))

lemma root_exists (h : ¬ q.val ∣ n) : Nonempty (Root q n) := by
  have hn : IsUnit (n : UR q) :=
    (isUnit_map_iff (algebraMap (UR q) (kBar q)) _).mp
      (by rw [map_natCast, isUnit_iff_ne_zero]; exact mt (CharP.cast_eq_zero_iff _ _ _).mp h)
  obtain ⟨z⟩ := KummerRoot.nonempty_of_strict hn
  exact ⟨z.map (Scheme.ΓSpecIso (.of (UR q))).inv.hom⟩

structure ChartBase (i : Y ⟶ X) (j : Z ⟶ X) where
  regular : ∀ x, IsRegularLocalRing (X.Os x)
  t : Γ(X, ⊤)
  basic : (X.basicOpen t : Set _) = Set.range j
  O : Set Y
  dense : Dense O
  prime : ∀ x ∈ O, Prime ((X.ptOs (i x)).evalΓ t)

/-- Setting for residues on the ordinary locus of the special fiber. -/
abbrev Chart (q : Nat.Primes) (X : Scheme.{0}) := ChartBase (i q X) (j q X)

namespace Chart
variable (A : Chart q X) (z : Root q n)

lemma unit : IsUnit ((j q X).appTop A.t) := by
  apply (Eta q X).toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  rw [← Scheme.mem_basicOpen]
  erw [← (j q X).preimage_basicOpen A.t]
  exact (A.basic.symm ▸ Set.mem_range_self x :
    j q X x ∈ ((Whole q X).basicOpen A.t : Set _))

def ku : V n (Eta q X) :=
  ((z.pull (snd _ _)).pull (j q X)).kummer A.unit.unit

variable [IsProper (toZ X)] [Flat (toZ X)] [EtLocalBC.{0}]

lemma residue (a : V n (Eta q X)) (x : A.O) :
    ∃! r : ZMod n, Et.ExtAt (j q X) (a - r • A.ku z) (i q X x) :=
  Et.residue _ A.regular _ a _ A.basic.subset _ rfl
    (A.prime x x.2)

def val (a) (x) := (A.residue z a x).exists.choose

lemma iff (a) (x : A.O) (r) :
    A.val z a x = r ↔ Et.ExtAt (j q X) (a - r • A.ku z) (i q X x) :=
  have h := (A.residue z a x).exists.choose_spec
  ⟨fun e => e ▸ h, fun h' => (A.residue z a x).unique h h'⟩

lemma extAt (a) (x : A.O) :
    Et.ExtAt (j q X) (a - A.val z a x • A.ku z) (i q X x) :=
  (A.iff z a x _).mp rfl

lemma val_lc (a) : IsLocallyConstant (A.val z a) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr (fun r => by
    have e : A.val z a ⁻¹' {r} = (i q X ∘ Subtype.val) ⁻¹'
        {x | Et.ExtAt (j q X) (a - r • A.ku z) x} :=
      Set.ext fun x => A.iff z a x r
    rw [e]
    exact (Et.isOpen_extAt _ _).preimage ((i q X).continuous.comp continuous_subtype_val))

/-- Function on the ordinary locus. -/
def res : V n (Eta q X) →ₗ[ZMod n] (A.O → ZMod n) where
  toFun := A.val z
  map_add' a b := funext fun x => (A.iff z _ _ (A.val z a x + A.val z b x)).mpr (by
    rw [add_smul, add_sub_add_comm]
    exact (A.extAt z a x).add (A.extAt z b x))
  map_smul' c a := funext fun x => (A.iff z _ _ (c • A.val z a x)).mpr (by
    rw [smul_assoc, ← smul_sub]
    exact (A.extAt z a x).smul c)

variable [IsProper (toZ Y)] [Flat (toZ Y)]

lemma res_pull (B : Chart q Y)
    (f : Whole q X ⟶ Whole q Y) (g : Eta q X ⟶ Eta q Y)
    (hs : f ≫ snd _ _ = snd _ _) (w : g ≫ j q Y = j q X ≫ f)
    (ht : Associated (f.appTop B.t) A.t)
    (x : A.O) (y : B.O) (h : f (i q X x) = i q Y y)
    (a) : A.res z (pull n g a) x = B.res z a y := by
  have e : Et.ExtAt (j q X) (pull n g (B.ku z) - A.ku z) (i q X x) := by
    change Et.ExtAt _ ((Et.pull _ g).H 1 _ - _) _
    unfold ku
    rw [KummerRoot.pull_kummer, ← KummerRoot.pull_comp, w, KummerRoot.pull_comp,
      ← KummerRoot.pull_comp z, hs]
    refine Et.extAt_kummer_sub _ A.regular _ _ _ _ _ ?_ rfl _ (ht.map _)
    have hw := congrArg Scheme.Hom.appTop w.symm
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hw
    exact ConcreteCategory.congr_hom hw B.t
  let r := B.res z a y
  have d : Et.ExtAt (j q X) (pull n g (a - r • B.ku z)) (i q X x) :=
    Et.ExtAt.pull (by rw [h]; exact B.extAt z a y) w
  rw [map_sub, map_smul] at d
  refine (A.iff z _ _ r).mpr ?_
  simpa only [smul_sub, sub_add_sub_cancel] using d.add (e.smul r)

lemma res_xmap (B : Chart q Y) (f : X ⟶ Y)
    (ht : Associated ((xmap (UR q) f).appTop B.t) A.t)
    (x : A.O) (hx : xmap (kBar q) f x ∈ B.O) (a) :
    A.res z (pull n (xmap _ f) a) x = B.res z a ⟨_,hx⟩ :=
  A.res_pull z B _ _ (by simp [xmap]) (xmap_base ..) ht x _
    (by rw [← Scheme.Hom.comp_apply, ← xmap_base]; rfl) a

lemma res_zero (a) :
    A.res z a = 0 ↔ ∃ x, pull n (j q X) x = a := by
  have iff (x : A.O) : A.res z a x = 0 ↔ Et.ExtAt (j q X) a (i q X x) := by
    change A.val z a x = _ ↔ _
    simpa only [zero_smul, sub_zero] using A.iff z a x 0
  constructor
  · intro ha
    have : AlgebraicGeometry.IsNoetherian (Whole q X) := {}
    refine Et.extend_of_dense _ A.regular (z.pull (snd _ _)) a ?_
    rw [← compl_range_base_UR, compl_compl]
    rintro _ ⟨x,rfl⟩
    refine closure_mono ?_ (mem_closure_image (i q X).continuous.continuousAt (A.dense x))
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨⟨_,rfl⟩, (iff ⟨y,hy⟩).mp (by rw [ha]; rfl)⟩
  · rintro ⟨x,rfl⟩
    exact funext fun y => (iff y).mpr (Et.extAt_pull _ x _)

variable (B : Split q X)

structure Fits : Prop where
  parameter : (xmap (UR q) B.v ≫ B.s).appTop A.t = A.t
  ord (y : S q B.D) : B.sec (kBar q) y ∈ A.O

lemma normalized (h : A.Fits B) (a) (x : A.O) :
    A.res z (pull n (xmap _ B.v ≫ B.sec _) a) x =
      A.res z a ⟨_, h.ord (xmap _ B.v x)⟩ := by
  refine A.res_pull z A (xmap _ B.v ≫ B.s) _ ?_ ?_ (by rw [h.parameter]) x _ ?_ a
  · have e : xmap (UR q) B.v ≫ snd _ _ = snd _ _ := by simp [xmap]
    rw [← e, Category.assoc, ← Category.assoc B.s, B.sv, Category.id_comp]
  · rw [Category.assoc, Split.sec_base, xmap_base_assoc]
  · rw [← Scheme.Hom.comp_apply, ← xmap_base_assoc, ← Split.sec_base]; rfl

variable [NeZero n] [EtProperBaseChange.{0}]

/-- Test for specializing, using any inertia descent. -/
theorem mem_spec (h : A.Fits B) (a) :
    pull n (k q X) a ∈ Set.range (spec q n X) ↔
      ∀ x y : A.O, xmap (kBar q) B.v x = xmap _ B.v y → A.res z a x = A.res z a y := by
  have iff :
      pull n (k q X) a ∈ Set.range (spec q n X) ↔
      A.res z (a - pull n (xmap _ B.v ≫ B.sec _) a) = 0 := by
    rw [res_zero, Set.mem_range, (bijective_i _ _ _).surjective.exists]
    exact exists_congr fun x => eq_comm.trans ((B.k_eq_j a x).trans eq_comm)
  rw [iff, map_sub, sub_eq_zero, funext_iff]
  simp only [A.normalized z B h]
  constructor
  · intro e x y hxy
    exact (e x).trans (by rw [hxy]; exact (e y).symm)
  · intro e x
    refine e x _ ?_
    change _ = xmap _ B.v (B.sec _ _)
    rw [← Scheme.Hom.comp_apply, Split.sec_v]
    rfl

end Chart
end
end Modularity.LLC.AtTrait
end OAI.NumberTheory.Transcendence
