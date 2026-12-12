module

public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Center maps

An abstract center map from a locally ringed site into a scheme X is a
family of points of X valued in local rings of the site, varying regularly.
Each gives a geometric morphism and a structure sheaf map.

For absolute comparison we need the center maps provided by properness.
Example: Y a proper model of a variety X. On a valuation-pair site consider
the two structure rings V ≤ W. A W-valued point of X induces a V-valued
point of Y by properness. The specialization identity (after mapping to W)
already gives all the regularity needed; this gives a genuine center map.

Here we prove an abstract transfer theorem providing this regularity.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Transcendence

/-! ## Neighborhoods on sites -/

variable {S : Site}

def Site.ball (S : Site) (p : S.pt) : Filter S.pt where
  sets := {T | ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → q ∈ T}
  univ_sets := by
    obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
    exact ⟨U, x, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨U, x, h⟩ h'
    exact ⟨U, x, fun q y => h' (h q y)⟩
  inter_sets := by
    rintro _ _ ⟨U, x, h⟩ ⟨V, y, k⟩
    obtain ⟨W, z, i, j, -⟩ := S.refine_pair x y
    exact ⟨W, z, fun q w => ⟨h q (S.map i q w), k q (S.map j q w)⟩⟩

theorem Site.eventually_ball {p : S.pt} {P : S.pt → Prop} :
    (∀ᶠ q in S.ball p, P q) ↔
      ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → P q := Iff.rfl

theorem Site.of_eventually_ball {p : S.pt} {P : S.pt → Prop} (h : ∀ᶠ q in S.ball p, P q) :
    P p := by obtain ⟨_, x, h⟩ := eventually_ball.mp h; exact h p x

abbrev Geom.ofTendsto {X : Type} [TopologicalSpace X] {f : S.pt → X}
    (hf : ∀ p, Tendsto f (S.ball p) (𝓝 (f p))) : Geom S (TopSite X) where
  pt := f
  over U :=
    { Good := fun _ => True
      res := fun _ _ _ => trivial
      locality := fun _ => trivial
      exists_good := by
        intro p h
        obtain ⟨V, x, hV⟩ := hf p (U.isOpen.mem_nhds h.down)
        exact ⟨V, x, fun q y => ⟨hV q y⟩, trivial, rfl⟩
      local_eq := fun _ _ _ h _ => ⟨_, h, 𝟙 _, S.map_id _ _, fun _ _ => Subsingleton.elim _ _⟩ }
  map _ _ _ _ := trivial

variable {A : S.pt → Type*} {B : S.pt → Type*}

/-- A tuple of stalk elements is good on a neighborhood. -/
def Sheets.WholeAt (a : Sheets A) (s : ∀ p, A p) (p : S.pt) : Prop :=
  ∃ (U : S.Obj) (_ : S.ptOver U p), a.Good (U := U) (fun q _ => s q)

namespace Sheets

variable {a : Sheets A} {b : Sheets B} {s t : ∀ p, A p} {u : ∀ p, B p}
  {p : S.pt} {f : ∀ p, A p → B p}

lemma WholeAt.congr (hs : a.WholeAt s p) (hst : ∀ᶠ q in S.ball p, s q = t q) :
    a.WholeAt t p := by
  obtain ⟨U, x, h⟩ := hs
  obtain ⟨V, y, k⟩ := Site.eventually_ball.mp hst
  obtain ⟨W, z, i, j, -⟩ := S.refine_pair x y
  exact ⟨W, z, (h.res i).congr (fun q w => k q (S.map j q w))⟩

lemma Map.range_wholeAt (hf : a.Map b f)
    (hu : b.WholeAt u p) (hp : u p ∈ Set.range (f p)) :
    ∀ᶠ q in S.ball p, u q ∈ Set.range (f q) := by
  obtain ⟨v, hv⟩ := hp
  obtain ⟨U, x, h⟩ := hu
  obtain ⟨V, y, i, -, s, hs, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, -, k⟩ := b.local_eq (hf hs) (h.res i) y hv
  exact ⟨W, z, fun q w => ⟨_, k q w⟩⟩

lemma Map.reflect_wholeAt (hf : a.Map b f) (hinj : ∀ q, Function.Injective (f q))
    (hs : b.WholeAt (fun q => f q (s q)) p) : a.WholeAt s p := by
  obtain ⟨U, x, h⟩ := hs
  exact ⟨U, x, hf.reflect hinj h⟩

lemma Map.wholeAt (hf : a.Map b f) (hs : a.WholeAt s p) :
    b.WholeAt (fun q => f q (s q)) p := by
  obtain ⟨U, x, h⟩ := hs
  exact ⟨U, x, hf h⟩

lemma Global.wholeAt (hs : a.Global s) (p : S.pt) : a.WholeAt s p := by
  obtain ⟨U, ⟨x⟩⟩ := S.inhabited p
  exact ⟨U, x, hs _⟩

lemma good_of_wholeAt {U : S.Obj}
    (h : ∀ p, S.ptOver U p → a.WholeAt s p) :
    a.Good (U := U) (fun p _ => s p) := by
  apply a.locality
  intro p x
  obtain ⟨V, y, k⟩ := h p x
  obtain ⟨W, z, i, j, hi, -⟩ := S.refine_pair x y
  exact ⟨W, z, i, hi, k.res j⟩

lemma global_of_wholeAt (h : ∀ p, a.WholeAt s p) : a.Global s :=
  fun _ => good_of_wholeAt fun p _ => h p

end Sheets

/-! ## Center maps -/

variable {X Y : Scheme.{0}}

/-- A center map to a scheme, varying regularly over the points of a site. -/
structure RegularCenter (R : RingSh S) [∀ p, IsLocalRing (R p)]
    (c : ∀ p, X.pt (R p)) : Prop where
  tendsto (p : S.pt) : Tendsto (fun q => (c q).support) (S.ball p) (𝓝 (c p).support)
  wholeAt (p : S.pt) (s : X.Raw) : X.RegAt (c p).support s →
    R.sheets.WholeAt (fun q => (c q).eval s) p

namespace RegularCenter

variable {R T : RingSh S} [∀ p, IsLocalRing (R p)] [∀ p, IsLocalRing (T p)]
  {c : ∀ p, X.pt (R p)}

abbrev geom (h : RegularCenter R c) : Geom S (TopSite X) :=
  Geom.ofTendsto h.tendsto

abbrev ringMap (h : RegularCenter R c) : RingSh.Map h.geom X.𝒪 R where
  stalk p := (c p).evalOs
  good := h.geom.from_pull (by
    intro U s V φ _
    have hh : R.sheets.Good (U := V) (fun q _ => (c q).eval s.extend) :=
      Sheets.good_of_wholeAt fun q x => h.wholeAt q _ <|
        X.regAt_𝒪.mp (s.regOn_extend (φ q x).down)
    refine hh.congr fun q x => ?_
    exact congrArg (c q).evalOs (s.extend_of_mem (φ q x).down))

lemma post (h : RegularCenter R c) (f : X ⟶ Y) :
    RegularCenter R (fun p => f.pt (c p)) where
  tendsto p := (f.continuous.tendsto _).comp (h.tendsto p)
  wholeAt p s hs := by
    simp_rw [Scheme.pt.eval_pt]
    exact h.wholeAt p _ (hs.map f _)

lemma reflect_of_tendsto (i : ∀ p, R p →+* T p)
    (hi : R.sheets.Map T.sheets (fun p => i p))
    (hinj : ∀ p, Function.Injective (i p))
    (h : RegularCenter T (fun p => (c p).map (i p)))
    (ht : ∀ p, Tendsto (fun q => (c q).support) (S.ball p) (𝓝 (c p).support)) :
    RegularCenter R c where
  tendsto := ht
  wholeAt p s hs := hi.reflect_wholeAt hinj
    ((h.wholeAt p s (hs.eventually.filter_mono ((c p).specializes_support_map (i p))).self_of_nhds).congr <|
      ((ht p).eventually hs.eventually).mono fun q hq => (c q).eval_map_of_reg (i q) s hq)

/-! ## Separated lifting calculations -/

variable {A₀ A₁ : Type} [CommRing A₀] [CommRing A₁]
open CategoryTheory.Limits

lemma eq_pt_of_separated (f : X ⟶ Y) [IsSeparated f]
    (i : A₀ →+* A₁) (hi : Function.Injective i) (x y : X.pt A₀)
    (he : f.pt x = f.pt y) (hxy : x.map i = y.map i) :
    x = y := by
  let d := pullback.diagonal f
  let g := pullback.lift x.hom y.hom (congrArg Scheme.pt.hom he : x.hom ≫ f = y.hom ≫ f)
  have hg₁ : g ≫ pullback.fst f f = x.hom := pullback.lift_fst ..
  have hg₂ : g ≫ pullback.snd f f = y.hom := pullback.lift_snd ..
  have he' : Sp.map i ≫ g = (Sp.map i ≫ x.hom) ≫ d := by
    refine pullback.hom_ext ?_ ?_
    · simp [d, hg₁]
    · rw [Category.assoc, hg₂, Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact congrArg Scheme.pt.hom hxy.symm
  let j := pullback.fst g d
  have : IsIso j := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    intro a b h
    have he'' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom i)
    have hl : pullback.lift _ _ he' ≫ j = Spec.map (CommRingCat.ofHom i) :=
      pullback.lift_fst _ _ _
    rw [← hl, Scheme.Hom.comp_appTop] at he''
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
    apply hi
    change (_ ≫ CommRingCat.ofHom i) a = (_ ≫ CommRingCat.ofHom i) b
    rw [← he'']
    simp only [ConcreteCategory.comp_apply, h]
  have hw : j ≫ g = pullback.snd g d ≫ d := pullback.condition
  have hw₁ := congrArg (· ≫ pullback.fst f f) hw
  have hw₂ := congrArg (· ≫ pullback.snd f f) hw
  rw [Category.assoc, hg₁, Category.assoc, pullback.diagonal_fst, Category.comp_id] at hw₁
  rw [Category.assoc, hg₂, Category.assoc, pullback.diagonal_snd, Category.comp_id] at hw₂
  exact Scheme.pt.ext ((cancel_epi j).mp (hw₁.trans hw₂.symm))

lemma map_injective [X.IsSeparated]
    (i : A₀ →+* A₁) (hi : Function.Injective i) :
    Function.Injective (fun x : X.pt A₀ => x.map i) :=
  fun x y => eq_pt_of_separated (terminal.from X) i hi x y (Scheme.pt.ext (terminal.hom_ext ..))

variable {U : X.Opens}

lemma fromSpec_raw (hU : IsAffineOpen U) (s : Γ(X, U)) :
    hU.fromSpec.rawMap (X.rawOf U s) = Sp.raw s := by
  funext x
  have hx : hU.fromSpec x ∈ U := (Set.ext_iff.mp hU.range_fromSpec _).mp ⟨x, rfl⟩
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply s hx, Scheme.Hom.mapOs_germOs,
    hU.fromSpec_app_self, ConcreteCategory.comp_apply]
  exact (Scheme.germOs_res _ _ x hx _).trans (Sp.raw_eq_germ s x).symm

lemma eval_fromSpec [IsLocalRing A₀] (hU : IsAffineOpen U) (x : (Sp Γ(X, U)).pt A₀)
    (s : Γ(X, U)) :
    (hU.fromSpec.pt x).eval (X.rawOf U s) = x.toRingHom s := by
  rw [Scheme.pt.eval_pt, fromSpec_raw, Sp.eval_raw]

lemma support_of_mem [X.IsSeparated] [IsLocalRing A₀] [IsLocalRing A₁]
    (i : A₀ →+* A₁) (hi : Function.Injective i) (x : X.pt A₀) (hU : IsAffineOpen U)
    (x' : (Sp Γ(X, U)).pt A₁) (hx : hU.fromSpec.pt x' = x.map i)
    (h : ∀ s, x'.toRingHom s ∈ i.range) :
    x.support ∈ U := by
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ hc => hi (congrArg Subtype.val hc),
    i.rangeRestrict_surjective⟩
  let y := Sp.pt (e.symm.toRingHom.comp (x'.toRingHom.codRestrict i.range h))
  have hy : y.map i = x' := by
    apply Sp.ptEquiv.injective
    change (y.map i).toRingHom = x'.toRingHom
    rw [Sp.toRingHom_map, Sp.toRingHom_pt]
    exact RingHom.ext fun s => congrArg Subtype.val (e.apply_symm_apply ⟨_, h s⟩)
  have he : hU.fromSpec.pt y = x := map_injective i hi <| by
    simpa [← Scheme.pt.pt_map, hy] using hx
  exact (Set.ext_iff.mp hU.range_fromSpec _).mp ⟨y.support, congrArg Scheme.pt.support he⟩

variable {C : Type} [CommRing C]

/-- On an affine chart, the compactified center is detected by the large
center and boundedness of finitely many coordinates. -/
lemma support_detector [X.IsSeparated] (f : X ⟶ Sp C) [LocallyOfFiniteType f]
    (hU : IsAffineOpen U) :
    ∃ s : Finset Γ(X, U),
      ∀ {D E : Type} [CommRing D] [CommRing E] [IsLocalRing D] [IsLocalRing E]
        (i : D →+* E) (_ : Function.Injective i) (x : X.pt D),
        (x.map i).support ∈ U →
        (∀ t ∈ s, (x.map i).eval (X.rawOf U t) ∈ Set.range i) → x.support ∈ U := by
  let g := Sp.pre (hU.fromSpec ≫ f)
  let := g.toAlgebra
  have h : Algebra.FiniteType C Γ(X, U) := by
    have hh : LocallyOfFiniteType (Sp.map g) := by rw [Sp.map_pre]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hh
  obtain ⟨s, hs⟩ := h.out
  refine ⟨s, ?_⟩
  intro D E _ _ _ _ i hi x hx ht
  rw [← SetLike.mem_coe, ← hU.range_fromSpec, ← Scheme.pt.mem_range_pt_iff] at hx
  obtain ⟨x', hx'⟩ := hx
  refine support_of_mem i hi x hU x' hx' fun t => ?_
  have hm : t ∈ Algebra.adjoin C (s : Set Γ(X, U)) := hs.symm ▸ trivial
  induction hm using Algebra.adjoin_induction with
  | mem t hm =>
    apply show x'.toRingHom t ∈ Set.range i from ?_
    rw [← eval_fromSpec hU, hx']
    exact ht t hm
  | algebraMap r =>
    have he : (Sp.map g).pt x' = (f.pt x).map i := by
      rw [Sp.map_pre, Scheme.pt.pt_comp, hx', Scheme.pt.pt_map]
    have he' := congrArg Scheme.pt.toRingHom he
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_map] at he'
    exact ⟨_, DFunLike.congr_fun he'.symm r⟩
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- Regularity after embedding detects regularity. -/
theorem reflect [X.IsSeparated] (f : X ⟶ Sp C) [LocallyOfFiniteType f]
    (i : ∀ p, R p →+* T p)
    (hi : R.sheets.Map T.sheets (fun p => i p))
    (hinj : ∀ p, Function.Injective (i p))
    (h : RegularCenter T (fun p => (c p).map (i p))) :
    RegularCenter R c := by
  apply reflect_of_tendsto i hi hinj h
  intro p v hv
  obtain ⟨_, ⟨U, hU, rfl⟩, hp, hsub⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp hv
  obtain ⟨s, hs⟩ := support_detector f hU
  have hp' : ((c p).map (i p)).support ∈ U :=
    ((c p).specializes_support_map (i p)).mem_open U.2 hp
  have hk : ∀ᶠ q in S.ball p, ∀ t ∈ s, ((c q).map (i q)).eval (X.rawOf U t) ∈ Set.range (i q) := by
    refine (eventually_all_finset s).mpr fun t _ =>
      hi.range_wholeAt (h.wholeAt p _ (X.regOn_rawOf U t _ hp')) ?_
    exact ⟨_, ((c p).eval_map_of_reg _ _ (X.regOn_rawOf U t _ hp)).symm⟩
  change ∀ᶠ q in S.ball p, (c q).support ∈ v
  filter_upwards [h.tendsto p (U.2.mem_nhds hp'), hk] with q hq hq'
  exact hsub (hs _ (hinj q) _ hq hq')

lemma lift_pt_of_proper (f : X ⟶ Y) [hf : IsProper f]
    [IsDomain A₀] [ValuationRing A₀] {K : Type} [Field K] [Algebra A₀ K] [IsFractionRing A₀ K]
    (y : Y.pt A₀) (x : X.pt K) (h : f.pt x = y.map (algebraMap A₀ K)) :
    ∃ z : X.pt A₀, z.map (algebraMap A₀ K) = x ∧ f.pt z = y := by
  let sq : ValuativeCommSq f := {
    R := A₀
    K := K
    i₁ := x.hom
    i₂ := y.hom
    commSq := ⟨congrArg Scheme.pt.hom h⟩
  }
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨l, hl, hl'⟩ := (ValuativeCriterion.existence hf.1.1.1 sq).exists_lift
  exact ⟨⟨l⟩, Scheme.pt.ext hl, Scheme.pt.ext hl'⟩

lemma lift_pt_of_proper' (f : X ⟶ Y) [IsProper f]
    [IsDomain A₀] [ValuationRing A₀] {K : Type} [Field K] [Algebra A₀ K] [IsFractionRing A₀ K]
    (i : A₀ →+* A₁) (j : A₁ →+* K) (hj : Function.Injective j)
    (hij : j.comp i = algebraMap A₀ K)
    (y : Y.pt A₀) (x : X.pt A₁) (h : f.pt x = y.map i) :
    ∃ z : X.pt A₀, z.map i = x ∧ f.pt z = y := by
  obtain ⟨z, hz, hz'⟩ := lift_pt_of_proper f y (x.map j)
    (by rw [Scheme.pt.pt_map, h, Scheme.pt.map_map, hij])
  exact ⟨z, eq_pt_of_separated f j hj _ _
    (by rw [Scheme.pt.pt_map, hz', h]) (by rw [Scheme.pt.map_map, hij, hz]), hz'⟩

end RegularCenter
end OAI.NumberTheory.Transcendence
