module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValCoherence
public import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
public import Mathlib.AlgebraicGeometry.PointsPi
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultraproducts of valuation pairs

The goal (`ValCompactness`) amounts to:

* Finite subcovers exist for a qcqs pair, for covers in the
  valuation-site topology.
* Coverage in this topology descends through limits with affine
  transitions (on qcqs pairs).

Both are proved by ultraproducts (see `PairTower.compact`). The idea is:

* The test objects, i.e. pairs of comparable valuation rings with
  algebraically closed field of fractions, are closed under small
  ultraproducts.
* Spectra of products behave as disjoint unions with respect to qcqs
  targets by `pointsPi`. We organize the products over large sets in
  an inverse system whose limit is given by the ultraproduct.
* Thus a family of points of qcqs pairs, each at its own stage in
  a tower, assembles into a point at the limit (provided the stages
  tend to infinity along the ultrafilter).
* A lift of this point (or its projection) through a locally finitely
  presented morphism then spreads to lifts of the given points for
  indices in some large set (`Patch.limit`).

For covers indexed by large families we reduce to small ones by an
essential smallness argument for affine charts.

Consequence: coherence for towers of valuation sites (with the help
of general scheme approximation), see `PairTower.coherent`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Function

namespace OAI.NumberTheory.Transcendence.Deep.UltraPair

open Spread

variable {I : Type} (F : Ultrafilter I)

/-! ## Field -/

section Field

variable (K : I → Type) [∀ i, Field (K i)]

private def ideal : Ideal (∀ i, K i) where
  carrier := {x | ∀ᶠ i in F, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    exact (Eventually.and hx hy).mono fun i h => show x i + y i = 0 by rw [h.1, h.2, add_zero]
  smul_mem' := by
    intro x y hy
    exact Eventually.mono hy fun i h => show x i * y i = 0 by rw [h, mul_zero]

private lemma maximal : (ideal F K).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (show ∀ᶠ i in F, (1 : K i) = 0 from h).exists
    exact one_ne_zero hi
  · intro J x h hx hx'
    have hx : ∀ᶠ i in F, x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    apply (J.sub_mem_iff_left (J.mul_mem_left x⁻¹ hx')).mp
    apply h
    exact hx.mono fun i e => show 1 - (x i)⁻¹ * x i = 0 from sub_eq_zero.mpr (inv_mul_cancel₀ e).symm

/-- Field ultraproduct. -/
structure FieldProduct where
  L : Type
  [field : Field L]
  map : (∀ i, K i) →+* L
  surj : Surjective map
  eq (x y) : map x = map y ↔ ∀ᶠ i in F, x i = y i

attribute [instance] FieldProduct.field

instance : Nonempty (FieldProduct F K) := by
  have := maximal F K
  let := Ideal.Quotient.field (ideal F K)
  refine ⟨⟨_, Ideal.Quotient.mk (ideal F K), Ideal.Quotient.mk_surjective, fun x y => ?_⟩⟩
  exact Ideal.Quotient.eq.trans (show (∀ᶠ i in F, x i - y i = 0) ↔ _ by simp only [sub_eq_zero])

namespace FieldProduct

variable {F K} (E : FieldProduct F K)

instance [∀ i, IsAlgClosed (K i)] : IsAlgClosed E.L := by
  apply IsAlgClosed.of_exists_root
  intro p hp h
  have hl : p ∈ Polynomial.lifts E.map :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr fun _ => E.surj _
  obtain ⟨q, rfl, _, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  choose x hx using fun i => IsAlgClosed.exists_root (q.map (Pi.evalRingHom K i))
    (by rw [hq.degree_map, ← hq.degree_map E.map]; exact h.degree_pos.ne')
  have h0 : q.eval x = 0 := by
    funext i
    exact (Polynomial.eval_map_apply (Pi.evalRingHom K i) x).symm.trans (hx i)
  exact ⟨E.map x, by rw [Polynomial.eval_map_apply, h0, map_zero]⟩

variable (V : ∀ i, ValuationSubring (K i))

def ofVal : (∀ i, V i) →+* E.L :=
  E.map.comp (RingHom.pi fun i => (V i).subtype.comp (Pi.evalRingHom _ i))

lemma mem_range (x : ∀ i, K i) :
    E.map x ∈ (E.ofVal V).range ↔ ∀ᶠ i in F, x i ∈ V i := by
  classical
  constructor
  · rintro ⟨y, h⟩
    filter_upwards [(E.eq (fun i => y i) x).mp h] with i hi
    exact hi ▸ (y i).property
  · intro h
    refine ⟨fun i => if h : x i ∈ V i then ⟨x i, h⟩ else 0, (E.eq _ x).mpr ?_⟩
    filter_upwards [h] with i hi
    simp [hi]

/-- Valuation ultraproduct. -/
def valuation : ValuationSubring E.L := by
  refine ⟨(E.ofVal V).range, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := E.surj x
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hh := Ultrafilter.eventually_not.mpr (mt (E.mem_range V x).mpr h)
  have e : E.map x * E.map x⁻¹ = 1 := by
    rw [← map_mul, ← map_one E.map, E.eq]
    exact hh.mono fun i hi =>
      mul_inv_cancel₀ (show x i ≠ 0 from fun e => hi (e.symm ▸ (V i).zero_mem))
  rw [inv_eq_of_mul_eq_one_right e]
  exact (E.mem_range V _).mpr <| hh.mono fun i hi =>
    ((V i).mem_or_inv_mem _).resolve_left hi

lemma valuation_mono : Monotone E.valuation := by
  intro V W h x hx
  obtain ⟨x, rfl⟩ := E.surj x
  exact (E.mem_range W x).mpr (((E.mem_range V x).mp hx).mono fun i hi => h i hi)

/-- Ring quotient onto valuation ultraproduct. -/
def valMap : (∀ i, V i) →+* E.valuation V := (E.ofVal V).rangeRestrict

lemma surj_valMap : Surjective (E.valMap V) := RingHom.rangeRestrict_surjective _

lemma eq_valMap (x y : ∀ i, V i) :
    E.valMap V x = E.valMap V y ↔ ∀ᶠ i in F, x i = y i := by
  rw [Subtype.ext_iff]
  exact (E.eq (fun i => x i) (fun i => y i)).trans (by simp only [Subtype.coe_inj])

end FieldProduct

end Field

/-! ## Product towers -/

/-- Index type for products. -/
structure Large where
  set : Set I
  mem : set ∈ (F : Filter I)

variable {F}

namespace Large

instance : Preorder (Large F) :=
  .lift (fun s => OrderDual.toDual s.set)

lemma le_iff (s t : Large F) : s ≤ t ↔ t.set ⊆ s.set := Iff.rfl

instance : Nonempty (Large F) := ⟨⟨_, univ_mem⟩⟩

instance : IsDirectedOrder (Large F) :=
  ⟨fun s t => ⟨⟨_, inter_mem s.mem t.mem⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩

end Large

section Rings

variable (R : I → CommRingCat.{0})

abbrev prodTower (F : Ultrafilter I) : RingTower (Large F) where
  obj s := CommRingCat.of (∀ i : s.set, R i)
  map h := CommRingCat.ofHom {
    toFun x i := x ⟨i, h i.2⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  map_refl _ := rfl
  map_comp _ _ := rfl

def res (s : Large F) : (∀ i, R i) →+* (prodTower R F).obj s where
  toFun x i := x i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma res_surj (s : Large F) : Surjective (res R s) := by
  classical
  intro x
  exact ⟨fun i => if hi : i ∈ s.set then x ⟨i, hi⟩ else 0, funext fun i => dite_eq_left i.2⟩

/-- Abstract ring ultraproduct. -/
structure Apex (F : Ultrafilter I) where
  ring : CommRingCat.{0}
  hom : (∀ i, R i) →+* ring
  surj : Surjective hom
  eq (x y) : hom x = hom y ↔ ∀ᶠ i in F, x i = y i

namespace Apex
variable {R} (A : Apex R F)

def proj (s : Large F) : (prodTower R F).obj s ⟶ A.ring :=
  CommRingCat.ofHom <| RingHom.liftOfSurjective _ (res_surj R s)
    ⟨A.hom, fun x h => show A.hom x = 0 by
      rw [← map_zero A.hom, A.eq]
      filter_upwards [s.mem] with i hi
      exact congrFun (show res R s x = 0 from h) ⟨i, hi⟩⟩

lemma proj_res (s : Large F) (x) : A.proj s (res R s x) = A.hom x :=
  RingHom.liftOfSurjective_comp_apply ..

lemma cocone (s t : Large F) (h : s ≤ t) :
    (prodTower R F).map h ≫ A.proj t = A.proj s := by
  ext x
  obtain ⟨x, rfl⟩ := res_surj R s x
  exact (A.proj_res t x).trans (A.proj_res s x).symm

abbrev tower : RingTower (WithTop (Large F)) :=
  (prodTower R F).withTop A.proj A.cocone

instance : A.tower.Good := by
  apply RingTower.good_withTop
  · intro x
    obtain ⟨x, rfl⟩ := A.surj x
    obtain ⟨s⟩ := show Nonempty (Large F) from inferInstance
    exact ⟨s, _, A.proj_res s x⟩
  · intro s x y h
    obtain ⟨x, rfl⟩ := res_surj R s x
    obtain ⟨y, rfl⟩ := res_surj R s y
    rw [proj_res, proj_res, A.eq] at h
    exact ⟨⟨_, inter_mem s.mem h⟩, Set.inter_subset_left, funext fun i => i.2.2⟩

variable {R' : I → CommRingCat.{0}} (B : Apex R' F)
    (f : ∀ i, R i ⟶ R' i) (g : A.ring ⟶ B.ring)

def mapProd (s : Large F) : (prodTower R F).obj s ⟶ (prodTower R' F).obj s :=
  CommRingCat.ofHom <| RingHom.pi fun i => (f i).hom.comp (Pi.evalRingHom _ i)

@[implicit_reducible]
def map : ∀ i, A.tower.obj i ⟶ B.tower.obj i :=
  WithTop.recTopCoe g (mapProd f)

variable (h : ∀ x, g (A.hom x) = B.hom (fun i => f i (x i)))

include h in
lemma natural {s t} (e : s ≤ t) :
    A.tower.map e ≫ A.map B f g t = A.map B f g s ≫ B.tower.map e := by
  cases s using WithTop.recTopCoe with
  | top =>
    cases t using WithTop.recTopCoe
    · exact (Category.id_comp g).trans (Category.comp_id g).symm
    · exact (WithTop.not_top_le_coe _ e).elim
  | coe s =>
    cases t using WithTop.recTopCoe
    · change A.proj s ≫ g = mapProd f s ≫ B.proj s
      ext x
      obtain ⟨x, rfl⟩ := res_surj R s x
      rw [ConcreteCategory.comp_apply, proj_res, h]
      exact (B.proj_res s _).symm
    · rfl

@[implicit_reducible]
def inc (s : Large F) (i : I) (hi : i ∈ s.set) :
    Spec (R i) ⟶ A.tower.spec.obj (s : WithTop (Large F)) :=
  Spec.map <| CommRingCat.ofHom <| Pi.evalRingHom (fun j : s.set => R j) ⟨i, hi⟩

lemma inc_map (s t : Large F) (e : s ≤ t) (i : I) (hi : i ∈ t.set) :
    A.inc t i hi ≫ A.tower.spec.map (WithTop.coe_le_coe.mpr e) = A.inc s i (e hi) :=
  (Spec.map_comp ..).symm

lemma inc_injective (s : Large F) (X : Scheme.{0}) [QuasiSeparatedSpace X] :
    Injective fun a : _ ⟶ X => fun i hi => A.inc s i hi ≫ a :=
  fun _ _ e => pointsPi_injective (fun j : s.set => R j) X
    (funext fun i => congrFun (congrFun e i) i.2)

lemma inc_surjective [∀ i, IsLocalRing (R i)] (s : Large F) (X : Scheme.{0}) [CompactSpace X] :
    Function.Surjective fun a : _ ⟶ X => fun i hi => A.inc s i hi ≫ a := by
  intro f
  obtain ⟨a, ha⟩ := pointsPi_surjective (fun j : s.set => R j) X (fun j => f j j.2)
  exact ⟨a, funext fun i => funext fun hi => congrFun ha ⟨i, hi⟩⟩

include h in
lemma natural_spec :
    B.tower.spec.Natural A.tower.spec (fun s => Spec.map (A.map B f g s)) := by
  intro s t e
  rw [RingTower.spec_map, RingTower.spec_map, ← Spec.map_comp, ← Spec.map_comp, natural A B f g h]

abbrev pairTower : PairTower (WithTop (Large F)) :=
  PairTower.ofNatural _ _ (A.natural_spec B f g h)

def incPair (s : Large F) (i : I) (hi : i ∈ s.set) :
    Arrow.mk (Spec.map (f i)) ⟶ (A.pairTower B f g h).obj s :=
  Arrow.homMk (B.inc s i hi) (A.inc s i hi) <|
    (Spec.map_comp ..).symm.trans (Spec.map_comp
      (CommRingCat.ofHom (Pi.evalRingHom (fun j : s.set => R j) ⟨i, hi⟩)) (f i))

lemma incPair_map (s t : Large F) (e : s ≤ t) (i : I) (hi : i ∈ t.set) :
    A.incPair B f g h t i hi ≫ (A.pairTower B f g h).map (WithTop.coe_le_coe.mpr e) =
      A.incPair B f g h s i (e hi) :=
  Arrow.hom_ext _ _ (B.inc_map s t e i hi) (A.inc_map s t e i hi)

lemma incPair_bijective [∀ i, IsLocalRing (R i)] [∀ i, IsLocalRing (R' i)] (s : Large F)
    {X : PairScheme} (hX : PairQCQS X) :
    Bijective fun a : _ ⟶ X => fun i hi => A.incPair B f g h s i hi ≫ a := by
  obtain ⟨_, _, _, _⟩ := hX
  constructor
  · intro a b e
    exact Arrow.hom_ext _ _
      (B.inc_injective s _ (congrArg (fun f i hi => Arrow.Hom.left (f i hi)) e))
      (A.inc_injective s _ (congrArg (fun f i hi => Arrow.Hom.right (f i hi)) e))
  · intro a
    obtain ⟨l, el⟩ := B.inc_surjective s _ (fun i hi => (a i hi).left)
    obtain ⟨r, er⟩ := A.inc_surjective s _ (fun i hi => (a i hi).right)
    have el' i hi : (A.incPair B f g h s i hi).left ≫ l = (a i hi).left :=
      congrFun (congrFun el i) hi
    have er' i hi : (A.incPair B f g h s i hi).right ≫ r = (a i hi).right :=
      congrFun (congrFun er i) hi
    refine ⟨Arrow.homMk l r (B.inc_injective s _ (funext fun i => funext fun hi => ?_)),
      funext fun i => funext fun hi => Arrow.hom_ext _ _ (el' i hi) (er' i hi)⟩
    change (A.incPair B f g h s i hi).left ≫ l ≫ _ =
      (A.incPair B f g h s i hi).left ≫ _ ≫ r
    erw [← Category.assoc, el', Arrow.w_assoc, er', Arrow.w]

end Apex

end Rings

/-- An ultraproduct pair together with a tower presentation by products.
This abstracts away all ultraproduct and ring constructions when proving
compactness. -/
structure Patch (F : Ultrafilter I) (v : I → ValPair) where
  tower : PairTower (WithTop (Large F))
  good : tower.Good
  realized : ∃ w : ValPair, tower.obj ⊤ = w.arrow
  inc (s : Large F) (i : I) (hi : i ∈ s.set) : (v i).arrow ⟶ tower.obj s
  natural {s t : Large F} (h : s ≤ t) (i : I) (hi : i ∈ t.set) :
    inc t i hi ≫ tower.map (WithTop.coe_le_coe.mpr h) = inc s i (h hi)
  splice (s : Large F) {X : PairScheme} (h : PairQCQS X) :
    Bijective fun a : _ ⟶ X => fun i hi => inc s i hi ≫ a

attribute [instance] Patch.good

namespace FieldProduct

abbrev apex {K : I → Type} [∀ i, Field (K i)] (E : FieldProduct F K)
    (V : ∀ i, ValuationSubring (K i)) :
    Apex (fun i => CommRingCat.of (V i)) F where
  ring := CommRingCat.of (E.valuation V)
  hom := E.valMap V
  surj := E.surj_valMap V
  eq := E.eq_valMap V

def incl (v : ValPair) :
    CommRingCat.of v.small ⟶ CommRingCat.of v.large :=
  CommRingCat.ofHom <| @Subring.inclusion _ _ v.small.toSubring v.large.toSubring v.le

instance patch_nonempty (F : Ultrafilter I) (v : I → ValPair) :
    Nonempty (Patch F v) := by
  obtain ⟨E⟩ := show Nonempty (FieldProduct F (fun i => (v i).K)) from inferInstance
  let w : ValPair :=
    { K := E.L
      small := E.valuation (fun i => (v i).small)
      large := E.valuation (fun i => (v i).large)
      le := E.valuation_mono (fun i => (v i).le) }
  let A := E.apex (fun i => (v i).small)
  let B := E.apex (fun i => (v i).large)
  let f := fun i => incl (v i)
  let g : A.ring ⟶ B.ring := incl w
  have h : ∀ x, g (A.hom x) = B.hom (fun i => f i (x i)) := fun x => Subtype.ext rfl
  exact ⟨⟨A.pairTower B f g h, inferInstance, ⟨w, rfl⟩, A.incPair B f g h,
    A.incPair_map B f g h _ _, A.incPair_bijective B f g h⟩⟩

end FieldProduct

end OAI.NumberTheory.Transcendence.Deep.UltraPair

namespace OAI.NumberTheory.Transcendence.Deep

/-! ## Compactness argument -/

open Spread UltraPair

variable {X Y Z : PairScheme} {J : Type} [Preorder J] [OrderTop J]

namespace PairTower
variable (T : PairTower J) [T.Good]

lemma exists_lift (a : ∀ i : Stage J, X ⟶ T.obj i)
    (ha : ∀ i j : Stage J, ∀ h : i.val ≤ j.val, a j ≫ T.map h = a i) :
    ∃ f : X ⟶ T.obj ⊤, ∀ i, f ≫ T.map le_top = a i := by
  obtain ⟨l, hl⟩ := T.left.limiting.exists_lift (fun i => (a i).left)
    (fun i j h => congrArg Arrow.Hom.left (ha i j h))
  obtain ⟨r, hr⟩ := T.right.limiting.exists_lift (fun i => (a i).right)
    (fun i j h => congrArg Arrow.Hom.right (ha i j h))
  refine ⟨Arrow.homMk l r (T.right.limiting.hom_ext ?_), fun i =>
    Arrow.hom_ext _ _ (hl i) (hr i)⟩
  intro i
  erw [Category.assoc, Category.assoc, hr i, ← T.natural.w, ← Category.assoc, hl i, Arrow.w]

variable [Stages J]

/-- Spreading out a morphism of pairs. -/
lemma descends_map {i : J} (hi : i ≠ ⊤)
    (f : Y ⟶ Z) (hf : pairLFP f)
    (a : T.obj i ⟶ Z) (b : T.obj ⊤ ⟶ Y)
    (h : b ≫ f = T.map le_top ≫ a) :
    ∀ᶠ j in stages J, ∃ hij : i ≤ j, ∃ g : T.obj j ⟶ Y,
      T.map le_top ≫ g = b ∧ g ≫ f = T.map hij ≫ a := by
  obtain ⟨_, _⟩ := (pairLFP_iff f).mp hf
  obtain ⟨j, hj, ⟨hij, l, hl, hl'⟩, _, r, hr, hr'⟩ :=
    ((T.left.descends_map hi f.left a.left b.left (congrArg Arrow.Hom.left h)).and
     (T.right.descends_map hi f.right a.right b.right (congrArg Arrow.Hom.right h))).exists_stage
  have e : (l ≫ Y.hom) ≫ f.right = ((T.obj j).hom ≫ r) ≫ f.right := by
    erw [Category.assoc, Category.assoc, ← Arrow.w f, ← Category.assoc, hl', hr',
      Category.assoc, Arrow.w a, T.natural.w_assoc]
  have e' : T.left.map le_top ≫ l ≫ Y.hom = T.left.map le_top ≫ (T.obj j).hom ≫ r := by
    erw [← Category.assoc, hl, Arrow.w, T.natural.w_assoc, hr]
  filter_upwards [T.left.eventually_map_eq hj f.right e e'] with k hk
  obtain ⟨hjk, hk⟩ := hk
  refine ⟨hij.trans hjk, Arrow.homMk (T.left.map hjk ≫ l) (T.right.map hjk ≫ r)
    (by erw [Category.assoc, hk, T.natural.w_assoc]), ?_, ?_⟩
  · exact Arrow.hom_ext _ _
      ((T.left.map_comp_assoc hjk le_top l).trans hl)
      ((T.right.map_comp_assoc hjk le_top r).trans hr)
  · apply Arrow.hom_ext
    · change (_ ≫ l) ≫ f.left = _
      erw [Category.assoc, hl', T.left.map_comp_assoc]
      rfl
    · change (_ ≫ r) ≫ f.right = _
      erw [Category.assoc, hr', T.right.map_comp_assoc]
      rfl

end PairTower

namespace UltraPair.Patch

variable {I : Type} {F : Ultrafilter I} {v : I → ValPair}
    (P : Patch F v)

/-- A map from the ultraproduct pair can be represented on a product if it
is the ultraproduct of component maps; liftability through a locally finitely
presented target then transfers. -/
lemma transfer
    (s : Large F) (a : P.tower.obj s ⟶ Z)
    (f : Y ⟶ Z) (hf : pairLFP f)
    (b : P.tower.obj ⊤ ⟶ Y) (h : b ≫ f = P.tower.map le_top ≫ a) :
    ∀ᶠ i in F, ∃ hi, ∃ c, c ≫ f = P.inc s i hi ≫ a := by
  obtain ⟨t, ht, e, g, _, hg⟩ :=
    (P.tower.descends_map WithTop.coe_ne_top f hf a b h).exists_stage
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp ht
  have e' := WithTop.coe_le_coe.mp e
  filter_upwards [t.mem] with i hi
  exact ⟨e' hi, P.inc t i hi ≫ g, by rw [Category.assoc, hg, ← Category.assoc, P.natural e']⟩

lemma equality
    (hx : PairQCQS X)
    {s t : Large F} (a : P.tower.obj s ⟶ X) (b : P.tower.obj t ⟶ X)
    (h : ∀ i hs ht, P.inc s i hs ≫ a = P.inc t i ht ≫ b) :
    P.tower.map le_top ≫ a = P.tower.map le_top ≫ b := by
  obtain ⟨u, hs, ht⟩ := exists_ge_ge s t
  rw [← P.tower.map_comp_assoc (WithTop.coe_le_coe.mpr hs) le_top a,
      ← P.tower.map_comp_assoc (WithTop.coe_le_coe.mpr ht) le_top b]
  refine congrArg (_ ≫ ·) <| (P.splice u hx).injective <| funext fun i => funext fun hi => ?_
  rw [← Category.assoc, P.natural hs, ← Category.assoc _ _ b, P.natural ht]
  exact h ..

/-- A family of points at cofinally late stages assembles to a point at the tip,
which reflects liftability of its projections. -/
lemma limit
    (T : PairTower J) [T.Good] (j : I → J)
    (p : ∀ i, (v i).arrow ⟶ T.obj (j i))
    (hj : ∀ k, k ≠ ⊤ → ∀ᶠ i in F, k ≤ j i) :
    ∃ q : P.tower.obj ⊤ ⟶ T.obj ⊤,
    ∀ (k) (_ : k ≠ ⊤) {Y Z : PairScheme} (g : T.obj k ⟶ Z)
      (f : Y ⟶ Z) (_ : pairLFP f)
      (b : P.tower.obj ⊤ ⟶ Y) (_ : b ≫ f = q ≫ T.map le_top ≫ g),
      ∀ᶠ i in F, ∃ h : k ≤ j i, ∃ c, c ≫ f = p i ≫ T.map h ≫ g := by
  let s (k : Stage J) : Large F := ⟨_, hj k k.2⟩
  choose a ha using fun k => (P.splice (s k) (T.qcqs k)).surjective
    (fun i hi => p i ≫ T.map hi)
  simp only [funext_iff] at ha
  obtain ⟨q, hq⟩ := T.exists_lift (fun k => P.tower.map le_top ≫ a k) <| by
    intro k l h
    rw [Category.assoc]
    apply P.equality (T.qcqs _)
    intros
    rw [← Category.assoc, ha, ha, Category.assoc, T.map_comp]
  refine ⟨q, fun k hk Y Z g f hf b hb => ?_⟩
  filter_upwards [P.transfer _ (a ⟨k, hk⟩ ≫ g) f hf b
    (by rw [hb, ← Category.assoc, hq ⟨k, hk⟩, Category.assoc])] with i hi
  obtain ⟨h, c, e⟩ := hi
  exact ⟨h, c, by rw [e, ← Category.assoc, ha, Category.assoc]⟩

end UltraPair.Patch

namespace PairTower

variable [Stages J]

/-- Compactness and descent for valuation covers in any good tower. -/
lemma compact (T : PairTower J) [T.Good]
    (a : ∀ i, T.obj i ⟶ Z)
    (ha : ∀ ⦃i j⦄ (h : i ≤ j), T.map h ≫ a i = a j)
    {ι : Type} {Y : ι → PairScheme} (f : ∀ t, Y t ⟶ Z)
    (hf : ∀ t, pairLFP (f t))
    (h : ∀ p : ValPoint (T.obj ⊤), ∃ t, Nonempty ((p.push (a ⊤)).Lift (f t))) :
    ∃ i ≠ ⊤, ∃ s : Finset ι, ∀ p : ValPoint (T.obj i), ∃ t ∈ s, Nonempty ((p.push (a i)).Lift (f t)) := by
  classical
  by_contra! hn
  let I := Stage J × Finset ι
  choose p hp using fun i : I => hn _ i.1.2 i.2
  have : IsDirectedOrder I := by
    constructor
    intro i j
    obtain ⟨k, h, h'⟩ := exists_ge_ge i.1 j.1
    exact ⟨(k, i.2 ∪ j.2), ⟨h, Finset.subset_union_left⟩, ⟨h', Finset.subset_union_right⟩⟩
  let F := Ultrafilter.of (atTop : Filter I)
  have exists_large (i : I) : ∀ᶠ k in F, i ≤ k :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  let P : Patch F (fun i => (p i).idx) := Classical.ofNonempty
  obtain ⟨q, hq⟩ := P.limit T _ (fun i => (p i).hom)
    (fun k hk => (exists_large (⟨k, hk⟩, ∅)).mono fun _ h => h.1)
  have lifts : ∀ (U : PairScheme), (∃ w : ValPair, U = w.arrow) →
      ∀ q : U ⟶ T.obj ⊤, ∃ t b, b ≫ f t = q ≫ a ⊤ := by
    rintro _ ⟨w, rfl⟩ q
    obtain ⟨t, ⟨b⟩⟩ := h ⟨w, q⟩
    exact ⟨t, _, b.fac⟩
  obtain ⟨t, b, e⟩ := lifts _ P.realized q
  obtain ⟨k, hk⟩ := exists_stage J
  obtain ⟨i, hi, h', c, hc⟩ := ((exists_large (⟨k, hk⟩, {t})).and
    (hq k hk (a k) (f t) (hf t) b (by rw [ha, e]))).exists
  rw [ha] at hc
  exact (hp i t (hi.2 (Finset.mem_singleton_self t))).false ⟨c, hc⟩

end PairTower

/-! ## Small-family reduction and conclusions -/

private lemma small_affines (X : Scheme.{0}) :
    ∃ (ι : Type) (Y : ι → Scheme.{0}), ∀ (U : Scheme.{0}) (_ : IsAffine U)
      (f : U ⟶ X), LocallyOfFinitePresentation f → ∃ i, Nonempty (U ≅ Y i) := by
  let P : MorphismProperty Scheme.{0} := @LocallyOfFiniteType
  let C := P.CostructuredArrow ⊤ Scheme.Spec X
  have : EssentiallySmall.{0} C := essentiallySmall_costructuredArrow_Spec _ le_rfl
  let e := equivSmallModel.{0} C
  let G : C ⥤ Scheme.{0} := MorphismProperty.CostructuredArrow.forget .. ⋙
    CostructuredArrow.proj _ _ ⋙ Scheme.Spec
  refine ⟨_, fun i => G.obj (e.inverse.obj i), fun U _ f _ => ?_⟩
  let D : C := MorphismProperty.CostructuredArrow.mk ⊤ (A := .op (Γ(U, ⊤)))
    (U.isoSpec.inv ≫ f) (show LocallyOfFiniteType _ from inferInstance)
  exact ⟨_, ⟨U.isoSpec ≪≫ G.mapIso (e.unitIso.app D)⟩⟩

lemma small_pair_affines (X : PairScheme) :
    ∃ (ι : Type) (Y : ι → PairScheme), ∀ (U : PairScheme) (_ : PairAffine U)
      (f : U ⟶ X), pairLFP f → ∃ i, Nonempty (U ≅ Y i) := by
  obtain ⟨α, L, hl⟩ := small_affines X.left
  obtain ⟨β, R, hr⟩ := small_affines X.right
  refine ⟨Σ i j, L i ⟶ R j, fun i => Arrow.mk i.2.2, fun U hu f hf => ?_⟩
  obtain ⟨i, ⟨l⟩⟩ := hl U.left hu.left f.left hf.1
  obtain ⟨j, ⟨r⟩⟩ := hr U.right hu.right f.right hf.2
  exact ⟨⟨i, j, l.inv ≫ U.hom ≫ r.hom⟩, ⟨Arrow.isoMk l r (l.hom_inv_id_assoc _)⟩⟩

lemma small_subfamily {ι : Type*} {U : ι → PairScheme}
    (f : ∀ i, U i ⟶ X) (hf : ∀ i, pairLFP (f i)) :
    ∃ (α : Type) (g : α → ι),
      ∀ (p : ValPoint X), (∃ i, Nonempty (p.Lift (f i))) →
        ∃ a, Nonempty (p.Lift (f (g a))) := by
  obtain ⟨β, Y, h⟩ := small_pair_affines X
  let α := Σ j : β, {v : Y j ⟶ X // ∃ i w, w ≫ f i = v}
  choose g l hl using fun a : α => a.2.property
  refine ⟨α, g, ?_⟩
  rintro p ⟨i, ⟨t⟩⟩
  obtain ⟨W, b, q, hw, hb, hb', hq⟩ := p.idx.affine_neighborhood t.hom
  have pb : pairLFP b := (pairLFP_iff b).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨j, ⟨e⟩⟩ := h W hw (b ≫ f i) (pairLFP.comp_mem _ _ pb (hf i))
  let a : α := ⟨j, e.inv ≫ b ≫ f i, i, e.inv ≫ b, Category.assoc ..⟩
  refine ⟨a, ⟨q ≫ e.hom ≫ l a, ?_⟩⟩
  rw [Category.assoc, Category.assoc, hl]
  change q ≫ e.hom ≫ e.inv ≫ b ≫ f i = _
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, hq, t.fac]

namespace PairTower

abbrev const (J : Type) [Preorder J] (X : PairScheme) : PairTower J where
  obj _ := X
  map _ := 𝟙 _
  map_refl _ := rfl
  map_comp _ _ := Category.id_comp _

lemma good_const [Stages J] (hx : PairQCQS X) : (const J X).Good := by
  obtain ⟨_, _, _, _⟩ := hx
  exact ⟨(inferInstance : (Tower.const J X.left).Good),
    (inferInstance : (Tower.const J X.right).Good)⟩

end PairTower

/-- Finite subcover for any valuation cover of a qcqs pair. -/
lemma PairQCQS.finite_val_subcover (hx : PairQCQS X)
    {ι : Type*} {U : ι → PairScheme} (f : ∀ i, U i ⟶ X) (hf : ∀ i, pairLFP (f i))
    (h : ∀ p : ValPoint X, ∃ i, Nonempty (p.Lift (f i))) :
    ∃ (n : ℕ) (g : Fin n → ι), ∀ p : ValPoint X, ∃ j, Nonempty (p.Lift (f (g j))) := by
  obtain ⟨α, k, hk⟩ := small_subfamily f hf
  let T := PairTower.const (WithTop Unit) X
  have : T.Good := PairTower.good_const hx
  obtain ⟨_, _, s, hs⟩ := T.compact (fun _ => 𝟙 X) (fun _ _ _ => Category.id_comp _)
    (fun a => f (k a)) (fun _ => hf _) (fun _ => hk _ (h _))
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun j => k (e j), fun p => ?_⟩
  obtain ⟨a, ha, hx⟩ := hs p
  rw [OverPoint.push_id] at hx
  exact ⟨e.symm ⟨a, ha⟩, by dsimp only; rwa [e.apply_symm_apply]⟩

lemma PairQCQS.compact_val (hx : PairQCQS X) :
    OverSite.CompactCharts pairLFP ValPair.arrow pairFP X := by
  intro U hu
  rw [Site.compact_yon_iff]
  intro ι V f h
  obtain ⟨n, g, hg⟩ := (hx.of_fp hu).finite_val_subcover
    (fun i => (f i).left) (fun _ => (f _).prop) ((OverChart.covers_all_iff f).mp h)
  exact ⟨n, g, (OverChart.covers_all_iff _).mpr hg⟩

open CategoryTheory.Limits

lemma PairTower.descend_val [Stages J] (T : PairTower J) [T.Good] :
    T.over.Descend pairFP := by
  intro i U hu n V _ f h
  let S := T.after i.2
  let a : ∀ j, S.obj j ⟶ T.obj i := fun j => T.map j.le
  have ha : ∀ ⦃j k⦄ (e : j ≤ k), S.map e ≫ a j = a k := fun _ _ _ => T.map_comp ..
  let R := S.pb U.hom ha
  have : R.Good := S.good_pb U.hom ha ((T.qcqs i).of_fp hu) (T.qcqs i)
  have cov j := OverChart.covers_image_iff (Z := ValPair.arrow) f
    (IsPullback.of_hasPullback U.hom (a j))
  obtain ⟨j, hj, s, hj'⟩ := R.compact (fun _ => pullback.fst ..)
    (fun _ _ _ => S.pbMap_fst U.hom ha _)
    (fun l => (f l).left) (fun _ => (f _).prop) ((cov ⊤).mp h)
  exact ⟨⟨j.val, Tower.After.ne hj⟩, j.le, (cov j).mpr fun p =>
    let ⟨l, _, h⟩ := hj' p; ⟨l, h⟩⟩

theorem ValCompactness.assemblyStep : ValCompactness where
  compact := PairQCQS.compact_val
  descend := PairTower.descend_val

end OAI.NumberTheory.Transcendence.Deep
