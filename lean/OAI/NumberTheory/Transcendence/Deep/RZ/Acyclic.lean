module

public import OAI.NumberTheory.Transcendence.Geo.Spectral.Fiber
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
public import OAI.NumberTheory.Transcendence.Deep.RZ.Continuity
public import OAI.NumberTheory.Transcendence.Deep.RZ.Cut
public import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.TopSite.LocalSlice
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
public import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape

/-!
# Acyclicity by cuts & fiberwise acyclicity

Suppose a field `K` has good cuts over a subset `A`. Then `O` on
`over A` is acyclic. In particular, over a valuation ring of
an algebraically closed field, we obtain rigidity on the line, in
characteristic zero.

The proof only uses normality over sets of cuts and continuity.

Suppose inductively that `H^(i-1)` vanishes, or that `i=1`.
Then for each cut `x`, every `H^(i-1)` class on the overlap
of the `x`-chart with the `x⁻¹`-chart is the difference of
classes from each piece (normality gives this when `i=1`).
Thus `H^i` injects into the pair. If some class is nonzero,
choose a maximal set of cuts on which the class still survives.
Then we cannot cut further and the limiting space is local, a contradiction.

Also we apply spectral-space base change to identify stalks of higher
direct images with RZ cohomology over valuations. In particular, rigidity
for all valuations implies invariance over all subsets.

We use two external assembly inputs: continuity for site towers,
and a local slice lemma for Godement cochains.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

open Set Topology

variable {K : Type} [Field K] {A S : Set K}

namespace OverMap

variable {B C : Set K}

theorem res_refl (A : Set K) : res (subset_refl A) = id A := ext rfl

theorem res_comp_res (h : A ⊆ B) (k : B ⊆ C) :
    (res k).comp (res h) = res (h.trans k) :=
  ext (Place.id_comp _)

theorem pull_res_res (h : A ⊆ B) (k : B ⊆ C) (i : ℤ) (α : (O A).H i) :
    (res k).pull i ((res h).pull i α) = (res (h.trans k)).pull i α := by
  rw [pull_pull, res_comp_res]

theorem isPull_restriction (h : over B ⊆ over A) :
    ((restriction h).arrow.single 0).IsPull := by
  intro p i
  change Function.Bijective ((Cx.single.map 0 (.id (O B |>.stalk p))).f i)
  rw [Cx.single.map_id]
  exact Function.bijective_id

theorem isPull_restriction_mod (h : over B ⊆ over A) (n : ℕ) :
    (((restriction h).arrowMod n).single 0).IsPull := by
  intro p i
  rw [AbSh.Arrow.single_app, restriction_arrowMod_app, Cx.single.map_id]
  exact Function.bijective_id

theorem pull_res_regular (h : A ⊆ B) (x : regular (over A)) :
    (res h).pull 0 (regularEquiv A x) =
      regularEquiv B ⟨x,regular_anti (over_anti h) x.2⟩ :=
  (res h).pull_regularEquiv _ _ rfl

end OverMap
open OverMap

namespace Cut

abbrev top (x : K) (A : Set K) : OverMap A (insert x A) :=
  res (subset_insert x A)

abbrev overlap (x : K) (A : Set K) : Set K :=
  insert x⁻¹ (insert x A)

abbrev bottom (x : K) (A : Set K) : OverMap (insert x⁻¹ A) (overlap x A) :=
  res (insert_subset_insert (subset_insert _ _))

private lemma excises_sets {X : Type} {a b c d : Set X}
    (t : b ⊆ a) (l : c ⊆ a) (r : d ⊆ b) (s : d ⊆ c)
    (hu : a ⊆ b ∪ c) (hi : b ∩ c ⊆ d) :
    Excises (inclusion r) (inclusion s) (inclusion t) (inclusion l) where
  comm _ := rfl
  mono := inclusion_injective _
  mono' := inclusion_injective _
  pull := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    obtain rfl : x = y := congrArg Subtype.val h
    exact ⟨⟨x,hi ⟨hx,hy⟩⟩,rfl,rfl⟩
  lifts x hx := by
    rcases hu x.2 with h|h
    · exact (hx ⟨⟨x,h⟩,rfl⟩).elim
    exact ⟨⟨x,h⟩,rfl,fun _ h => inclusion_injective l h⟩

theorem isOpenEmbedding_top (x : K) (A : Set K) : IsOpenEmbedding (top x A).map := by
  change IsOpenEmbedding (inclusion (over_anti (subset_insert x A)))
  refine ⟨.inclusion _, ?_⟩
  rw [range_inclusion]
  simp only [over_insert,mem_inter_iff,Subtype.coe_prop,and_true]
  exact (isOpen_basic x).preimage continuous_subtype_val

theorem isOpenEmbedding_insert {B : Set K} (x : K) (h : A ⊆ B) (e : B = insert x A) :
    IsOpenEmbedding (res h).map := by
  subst B
  exact isOpenEmbedding_top x A

theorem isOpenEmbedding_bottom (x : K) (A : Set K) :
    IsOpenEmbedding (bottom x A).map :=
  isOpenEmbedding_insert x _ (insert_comm ..)

theorem cart [TopSite.LocalSlice.{0,0}] (x : K) (A : Set K) :
    Cx.IsCart ((top x A).arrow.single 0).rg
      ((top x⁻¹ A).arrow.single 0).rg
      ((top x⁻¹ (insert x A)).arrow.single 0).rg
      ((bottom x A).arrow.single 0).rg := by
  apply Cx.IsCart.of_shortExact
  apply CxSh.Arrow.shortExact_rg
  · rw [← AbSh.Arrow.single_comp, ← AbSh.Arrow.single_comp, ← comp_arrow, ← comp_arrow]
    unfold top bottom
    rw [res_comp_res, res_comp_res]
  · apply excises_sets
    · exact over_anti (subset_insert ..)
    · exact over_anti (subset_insert ..)
    · exact over_anti (subset_insert ..)
    · exact over_anti (insert_subset_insert (subset_insert ..))
    · rw [over_insert, over_insert, ← union_inter_distrib_right, basic_union_inv, univ_inter]
    · rw [over_insert x⁻¹, over_insert x⁻¹]
      exact fun _ h => ⟨h.2.1,h.1⟩
  · exact TopSite.LocalSlice.dataMap _ (isOpenEmbedding_top x A).isLocalHomeomorph
      (isPull_restriction _)
  · intro y _
    exact TopSite.LocalSlice.dataMap _ (isOpenEmbedding_top x⁻¹ A).isLocalHomeomorph
      (isPull_restriction _) y
  · exact TopSite.LocalSlice.dataMap _ (isOpenEmbedding_bottom x A).isLocalHomeomorph
      (isPull_restriction _)

variable {x : K} {i j : ℤ}

theorem split_zero (h : GoodCuts A S) (hx : x ∈ S) (z : (O (overlap x A)).H 0) :
    ∃ a b, (top x⁻¹ (insert x A)).pull 0 a - (bottom x A).pull 0 b = z := by
  obtain ⟨y,rfl⟩ := (regularEquiv _).surjective z
  obtain ⟨a,ha,b,hb,e⟩ := h.split hx y.2
  refine ⟨regularEquiv _ ⟨a,ha⟩,-regularEquiv _ ⟨b,hb⟩,?_⟩
  unfold top bottom
  rw [map_neg,sub_neg_eq_add,pull_res_regular,pull_res_regular,← map_add]
  exact congrArg _ (Subtype.ext e)

theorem survives [TopSite.LocalSlice.{0,0}] (h : GoodCuts A S) (hx : x ∈ S) (e : i+1=j)
    (lo : i ≠ 0 → Subsingleton ((O (overlap x A)).H i))
    {α : (O A).H j} (ha : α ≠ 0) :
    (top x A).pull j α ≠ 0 ∨ (top x⁻¹ A).pull j α ≠ 0 := by
  by_contra! hc
  obtain ⟨z,rfl⟩ := ((cart x A).left_exact e α).mp hc
  apply ha
  apply ((cart x A).right_exact e z).mpr
  obtain rfl|hi := eq_or_ne i 0
  · exact split_zero h hx z
  · exact ⟨0,0,(lo hi).elim ..⟩

end Cut

theorem acyclic_center {X : Site} {p : X.pt} (h : X.IsCenter p) (F : AbSh X) :
    F.Acyclic := by
  intro i hi
  have : Subsingleton (((F.single 0).stalk p).E i) := Cx.single.subsingleton hi.ne'
  have := ((F.single 0).augment_qiso (AbSh.single.boundedBelow F 0) p i).2.subsingleton
  exact ((F.single 0).god.globalEval_qiso h i).1.subsingleton

theorem space_specializes_iff {v w : space A} : v ⤳ w ↔ w.1.1 ≤ v.1.1 :=
  IsInducing.subtypeVal.specializes_iff.symm.trans specializes_iff

namespace GoodCuts

theorem exists_center (h : GoodCuts A S) (hA : ∀ x ∈ S, x ∈ A ∨ x⁻¹ ∈ A) :
    ∃ v, (site A).IsCenter v := by
  let V : ValuationSubring K :=
    ⟨regular (over A),
      h.detect _ (subset_regular_over A) fun x hx =>
        (hA x hx).imp (subset_regular_over A ·) (subset_regular_over A ·)⟩
  let v : space A := ⟨⟨V⟩, subset_regular_over A⟩
  refine ⟨v,(TopSite.isCenter_iff v).mpr fun U hv y => ?_⟩
  have : y ⤳ v := space_specializes_iff.mpr fun _ hz => hz y.1 y.2
  exact this.mem_open U.isOpen hv

lemma enlarge (h : GoodCuts A S) {B} (lo : A ⊆ B) (hi : B ⊆ A ∪ S) :
    GoodCuts B S := by
  have : B = A ∪ (B ∩ S) := by grind
  rw [this]
  exact h.add inter_subset_right

variable [SiteTower.Continuity.{0,0,0,0,0}]

private lemma maximal_persistent (T : Set K) (h : A ⊆ T) {j : ℤ} {α : (O A).H j} (ha : α ≠ 0) :
    ∃ B, Maximal (fun B => ∃ lo : A ⊆ B, B ⊆ T ∧ (res lo).pull j α ≠ 0) B := by
  let P := {B | ∃ lo : A ⊆ B, B ⊆ T ∧ (res lo).pull j α ≠ 0}
  have start : A ∈ P := ⟨subset_rfl, h, by rw [res_refl,id_pull]; exact ha⟩
  refine (zorn_subset_nonempty P ?_ A start).imp (fun _ hm => hm.2)
  intro c hc chain ne
  have : Nonempty c := ne.coe_sort
  have : IsDirectedOrder c := DirectedOn.isDirectedOrder chain.directedOn
  obtain ⟨i⟩ := ‹Nonempty c›
  obtain ⟨lo,-⟩ := hc i.2
  refine ⟨⋃ i : c, i.val,
    ⟨lo.trans (subset_iUnion _ i), iUnion_subset fun k => ?_, fun e => ?_⟩,
    fun D hD => subset_iUnion Subtype.val (⟨D,hD⟩ : c)⟩
  · obtain ⟨-,hi,-⟩ := hc k.2
    exact hi
  obtain ⟨k,_,z⟩ := (continuous_subset (fun i : c => i.val) (fun _ _ h => h) _ rfl j).eq
    (i := i) (x := (res lo).pull j α) (y := 0) (by rw [pull_res_res,map_zero]; exact e)
  obtain ⟨_,_,nz⟩ := hc k.2
  rw [pull_res_res,map_zero] at z
  exact nz z

variable [TopSite.LocalSlice.{0,0}]

private lemma vanish (h : GoodCuts A S) (j : ℤ) (hj : 0 < j) :
    Subsingleton ((O A).H j) := by
  induction d : j.toNat using Nat.strong_induction_on generalizing j A with
  | h d' ih =>
    apply _root_.subsingleton_of_forall_eq 0
    intro α
    by_contra ha
    obtain ⟨B,⟨bl,bh,nz⟩,max⟩ := maximal_persistent (A ∪ S) subset_union_left ha
    have g := h.enlarge bl bh
    have test {x} (hx : x ∈ S)
        (pos : (Cut.top x B).pull j ((res bl).pull j α) ≠ 0) : x ∈ B := by
      unfold Cut.top at pos
      rw [pull_res_res] at pos
      exact (show insert x B ⊆ B from max
        ⟨bl.trans (subset_insert x B), insert_subset (Or.inr hx) bh, pos⟩
        (subset_insert x B)) (mem_insert x B)
    have signs (x : K) (hx : x ∈ S) : x ∈ B ∨ x⁻¹ ∈ B := by
      refine (Cut.survives g hx (sub_add_cancel j 1) ?_ nz).imp (test hx) (test (h.inv hx))
      intro hj'
      exact ih _ (by omega) ((g.cut hx).cut (h.inv hx)) (j-1) (by omega) rfl
    obtain ⟨p,hp⟩ := g.exists_center signs
    exact nz ((acyclic_center hp (O B) j hj).elim ..)

theorem acyclic (h : GoodCuts A S) : (O A).Acyclic := vanish h

end GoodCuts

/-! ## Mod reduction -/

theorem shortExact_Omod (A : Set K) (n : ℕ) (hn : (n : K) ≠ 0) :
    AbSh.ShortExact (n • AbSh.Hom.id (O A)) ((structureRing A).mkMod n).toAbSh where
  inj p a b e := by
    change n • a = n • b at e
    rw [nsmul_eq_mul,nsmul_eq_mul] at e
    exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val e))
  exact p a := by
    change (structureRing A).mkMod n p a = 0 ↔ ∃ b, n • b = a
    rw [RingSh.mkMod_eq_zero]
    exact exists_congr fun b => by rw [nsmul_eq_mul]; exact eq_comm
  surj := (structureRing A).mkMod_surjective n

theorem acyclic_Omod (ha : (O A).Acyclic) (n : ℕ) (hn : (n : K) ≠ 0) :
    (Omod A n).Acyclic :=
  (shortExact_Omod A n hn).acyclic_right ha ha

def regularMod (A : Set K) (n : ℕ) :
    regular (over A) →+* ((structureRing A).mod n).Sections :=
  ((structureRing A).mkMod n).sections.comp (sectionsOn _)

theorem regularMod_surjective (ha : (O A).Acyclic) (n : ℕ) (hn : (n : K) ≠ 0) :
    Function.Surjective (regularMod A n) :=
  ((shortExact_Omod A n hn).surjective_onSection_of_acyclicOn ha).comp
    (sectionsOn_bijective (over A)).2

def regularClass (A : Set K) (n : ℕ) :
    regular (over A) →+ (Omod A n).H 0 :=
  (Omod A n).hZero.toAddMonoidHom.comp (regularMod A n).toAddMonoidHom

theorem regularClass_surjective (ha : (O A).Acyclic) (n : ℕ) (hn : (n : K) ≠ 0) :
    Function.Surjective (regularClass A n) :=
  (Omod A n).hZero.surjective.comp (regularMod_surjective ha n hn)

theorem OverMap.pull_regularClass {L : Type} [Field L] {B : Set L}
    (u : OverMap A B) (n : ℕ)
    (a : regular (over A)) (b : regular (over B)) (h : u.place.Maps a b) :
    u.pullMod n 0 (regularClass A n a) = regularClass B n b := by
  refine (u.pullMod_hZero n (regularMod A n a)).trans (congrArg (Omod B n).hZero ?_)
  refine Sheets.Hom.ext (funext₂ fun x _ => ?_)
  exact congrArg ((structureRing B).mkMod n x) (Subtype.ext ((u.maps x _).unique h))

variable {k : Type} [Field k]

theorem baseMod_regular (f : k →+* K) (V : ValuationSubring k) (n : ℕ) (a : V) :
    baseMod f V n (Ideal.Quotient.mk _ a) =
      regularMod (transported f V) n ⟨f a,subset_regular_over _ ⟨a,a.2,rfl⟩⟩ :=
  rfl

theorem baseMap_regularClass (f : k →+* K) (V : ValuationSubring k) (n : ℕ) (a : V) :
    (baseMap f V n).H 0 ((Cx.single.HEquiv 0 _).symm (Ideal.Quotient.mk _ a)) =
      regularClass (transported f V) n ⟨f a,subset_regular_over _ ⟨a,a.2,rfl⟩⟩ := by
  rw [baseMap,AbSh.fromSections_H]
  rfl

theorem cast_ne_of_hom (f : k →+* K) {n : ℕ} (hn : (n : k) ≠ 0) :
    (n : K) ≠ 0 := by simpa using (map_ne_zero f).mpr hn

theorem rigid_of_acyclic [IsAlgClosed k] (f : k →+* K) (V : ValuationSubring k)
    (ha : (O (transported f V)).Acyclic)
    (n : ℕ) (hn : (n : k) ≠ 0) :
    Rigid f V n := by
  have h := cast_ne_of_hom f hn
  refine (rigid_iff f V n).mpr
    ⟨acyclic_Omod ha n h, baseMod_injective f V n hn, fun s => ?_⟩
  obtain ⟨⟨x,hx⟩,rfl⟩ := regularMod_surjective ha n h s
  obtain ⟨a,ha,rfl⟩ := (mem_regular_base_iff _ _).mp hx
  exact ⟨_, baseMod_regular f V n ⟨a,ha⟩⟩

variable [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}]

open IntermediateField

theorem acyclic_algebraic [Algebra k K] [Algebra.IsAlgebraic k K]
    (V : ValuationSubring k) :
    (O (transported (algebraMap k K) V)).Acyclic := by
  have h := (GoodCuts.algebraic (K := K) V).acyclic
  unfold O structureRing site space at h
  rw [over_regular_over] at h
  exact h

variable [IsAlgClosed k]

theorem rigid_line [Algebra k K] {t : K}
    (ht : t ∉ range (algebraMap k K)) (hgen : k⟮t⟯ = ⊤) (V : ValuationSubring k)
    (n : ℕ) (hn : (n : k) ≠ 0) :
    Rigid (algebraMap k K) V n :=
  rigid_of_acyclic _ _ (Line.goodCuts ht hgen V).acyclic n hn

theorem rigid_surjective (f : k →+* K) (hf : Function.Surjective f)
    (V : ValuationSubring k) (n : ℕ) (hn : (n : k) ≠ 0) :
    Rigid f V n := by
  let := f.toAlgebra
  have : Algebra.IsAlgebraic k K :=
    ⟨by intro x; obtain ⟨a,rfl⟩ := hf x; exact isAlgebraic_algebraMap (A := K) a⟩
  exact rigid_of_acyclic (algebraMap k K) V (acyclic_algebraic V) n hn

end OAI.NumberTheory.Transcendence.RZ

/-! ## Higher direct image -/

namespace OAI.NumberTheory.Transcendence.RZ

open OverMap Set Topology

variable {K L M : Type} [Field K] [Field L] [Field M]
  {A : Set K} {B : Set L} {C : Set M}

abbrev coeff (A : Set K) (n : ℕ) := (Omod A n).single 0

abbrev OverMap.coeffArrow (u : OverMap A B) (n : ℕ) :
    (coeff A n).Arrow (coeff B n) := (u.arrowMod n).single 0

theorem OverMap.comp_coeffArrow (u : OverMap A B) (v : OverMap B C) (n : ℕ) :
    (v.comp u).coeffArrow n = (v.coeffArrow n).comp (u.coeffArrow n) := by
  rw [coeffArrow,comp_arrowMod,AbSh.Arrow.single_comp]

abbrev coeffMk (A : Set K) (n : ℕ) : (O A).Hom ((coeff A n).term 0) :=
  (AbSh.single.mk _ _).comp ((structureRing A).mkMod n).toAbSh

theorem act_val {x y : space A} (g : (site A).Gen x y) (a : x.1.1) :
    (g.act (O A).sheets a : K) = a := by
  have h : (O A).sheets.Map (Sheets.const _ K) (fun _ => Subtype.val) :=
    Sheets.map_iff_regAt.mpr fun _ _ hx => Sheets.regAt_const_iff.mpr
      ((regAt_iff _).mp hx)
  exact (g.act_map h a).symm.trans (g.act_const _)

theorem act_coeffMk {x y : space A} (g : (site A).Gen x y) (n : ℕ) (a : x.1.1) :
    (g.actCx (coeff A n)).f 0 ((coeffMk A n).app x a) =
      (coeffMk A n).app y (g.act (O A).sheets a) :=
  g.act_map (coeffMk A n).map a

@[simp] theorem OverMap.coeffArrow_mk (u : OverMap A B) (n : ℕ)
    (x : space B) (a : (u.map x).1.1) :
    ((u.coeffArrow n).app x).f 0 ((coeffMk A n).app (u.map x) a) =
      (coeffMk B n).app x (u.lift x a) := rfl

/-- Extension of fields carrying `A` onto `B`. -/
structure Extension (A : Set K) (B : Set L) where
  hom : K →+* L
  image : transport hom A = B

namespace Extension

variable (e : Extension A B)

abbrev arrow : OverMap A B := ofHom e.hom (mapsTo_iff_image_subset.mpr e.image.subset)

abbrev fiber (p : space A) := transported e.hom p.1.1

theorem subset_fiber (p : space A) : B ⊆ e.fiber p :=
  e.image.symm.subset.trans (image_mono p.2)

abbrev inclFiber (p : space A) : OverMap B (e.fiber p) :=
  res (e.subset_fiber p)

theorem fiber_iff (p : space A) (x : space B) :
    x.1 ∈ over (e.fiber p) ↔ e.arrow.map x ⤳ p :=
  image_subset_iff.trans (space_specializes_iff (v := e.arrow.map x) (w := p)).symm

theorem inclFiber_spec (p : space A) (x : space (e.fiber p)) :
    e.arrow.map ((e.inclFiber p).map x) ⤳ p :=
  (e.fiber_iff ..).mp x.2

def fiberTrans (p : space A) :
    (Geom.constPt _ p).Trans (e.arrow.geom.comp (e.inclFiber p).geom) :=
  .ofSpecializes (e.inclFiber_spec p)

variable (n : ℕ)

abbrev direct := e.arrow.geom.Rpush (coeff B n)

def unit : (coeff A n).Hom (e.direct n) :=
  e.arrow.geom.Radjoint (e.arrow.coeffArrow n) rfl

def fiberMap (p : space A) :
    (e.direct n).stalk p ⟶ₖ (coeff (e.fiber p) n).Rsections :=
  ((e.inclFiber p).coeffArrow n).RpushFiber e.arrow.geom p (e.fiberTrans p)

attribute [local implicit_reducible] Geom.comp Sh.const

theorem fiberMap_unit (p : space A) :
    (e.fiberMap n p).comp ((e.unit n).app p) = baseMap e.hom p.1.1 n := by
  refine (CxSh.Arrow.RpushFiber_Radjoint ((e.inclFiber p).coeffArrow n) e.arrow.geom
    p (e.fiberTrans p) (e.arrow.coeffArrow n) rfl (e.fiberTrans p) rfl).trans ?_
  symm
  refine baseMap_eq _ _ _ _ (fun x a => ?_)
  let y := (e.inclFiber p).map x
  let g : (site A).Gen p (e.arrow.map y) := (e.fiberTrans p).app x
  change (((e.inclFiber p).coeffArrow n).app x).f 0
    (((e.arrow.coeffArrow n).app y).f 0
      ((g.actCx (coeff A n)).f 0 ((coeffMk A n).app p a))) =
        (coeffMk (e.fiber p) n).app x (base e.hom p.1.1 a x ())
  rw [act_coeffMk,e.arrow.coeffArrow_mk,(e.inclFiber p).coeffArrow_mk]
  exact congrArg _ (Subtype.ext (congrArg e.hom (act_val g a)))

theorem fiberMap_unit_H (p : space A) (i : ℤ) (x) :
    (e.fiberMap n p).H i (((e.unit n).app p).H i x) = (baseMap e.hom p.1.1 n).H i x := by
  rw [← fiberMap_unit,Cx.Hom.comp_H,AddMonoidHom.comp_apply]

def leray (i : ℤ) : (Omod B n).H i ≃+ (e.direct n).Rsections.H i :=
  (e.arrow.geom.leray_qiso (AbSh.single.boundedBelow (Omod B n) 0)).equiv i

theorem leray_pullMod (i : ℤ) (x) :
    e.leray n i (e.arrow.pullMod n i x) = (e.unit n).rg.H i x :=
  e.arrow.geom.leray_Radjoint_H (AbSh.single.boundedBelow _ _) (e.arrow.coeffArrow n) rfl i x

variable [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}]

theorem qiso_fiberMap (p : space A) : (e.fiberMap n p).Qiso :=
  ((e.inclFiber p).coeffArrow n).qiso_RpushFiber_spectral
    e.arrow.geom e.arrow.spectral p (e.fiberTrans p)
    (IsEmbedding.inclusion (over_anti (e.subset_fiber p)))
    (fun x hx => ⟨⟨x.1,(e.fiber_iff _ x).mpr hx⟩,rfl⟩)
    (AbSh.single.boundedBelow _ _) (AbSh.single.boundedBelow _ _)
    (fun x => Cx.Hom.qiso_of_bijective _
      (isPull_restriction_mod (over_anti (e.subset_fiber p)) n x))

theorem qiso_unit (h : ∀ p : space A, Rigid e.hom p.1.1 n) : (e.unit n).Qiso :=
  fun p => (e.qiso_fiberMap n p).cancel_left (by rw [fiberMap_unit]; exact h p)

theorem bijective (h : ∀ p : space A, Rigid e.hom p.1.1 n) (i : ℤ) :
    Function.Bijective (e.arrow.pullMod n i) := by
  apply ((e.leray n i).bijective.of_comp_iff' _).mp
  rw [show ⇑(e.leray n i) ∘ ⇑(e.arrow.pullMod n i) = (e.unit n).rg.H i from
    funext (e.leray_pullMod n i)]
  exact (e.qiso_unit n h).rg i

end Extension

variable {k : Type} [Field k] {f : k →+* K} {g : k →+* L}

abbrev Extension.over (S : Set k) (j : K →+* L) (hj : j.comp f = g) :
    Extension (transport f S) (transport g S) :=
  ⟨j,by subst g; exact image_image ..⟩

variable [TopSite.LocalSlice.{0,0}] [SiteTower.Continuity.{0,0,0,0,0}]

theorem bijective_overHom (S : Set k) (j : K →+* L) (hj : j.comp f = g) (n : ℕ)
    (h : ∀ W, Rigid j W n) (i : ℤ) :
    Function.Bijective ((overHom S j hj).pullMod n i) :=
  (Extension.over S j hj).bijective n (fun _ => h _) i

theorem rigid_trans (j : K →+* L) (hj : j.comp f = g)
    {V : ValuationSubring k} {n : ℕ} (hn : (n : k) ≠ 0)
    (hf : Rigid f V n) (h : ∀ W, Rigid j W n) :
    Rigid g V n :=
  (overHom (V : Set k) j hj).rigid_of_surjective (DFunLike.congr_fun hj) hn hf
    (fun i => (bijective_overHom _ j hj n h i).2)

end OAI.NumberTheory.Transcendence.RZ
