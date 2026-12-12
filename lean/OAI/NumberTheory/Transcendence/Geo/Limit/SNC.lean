module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Transcendence.Geo.Limit.SnPairSpec

/-! # Spreading out ideal sheaves and SNC

* Boolean logic of compatible constructible predicates on schemes
  in a tower; validity at the apex implies eventual validity.
* Approximation of finite type ideal sheaves, via approximation of
  finitely presented schemes.
* `Cartesian.spread_snc`: spread the relative strict normal crossings
  property by looking at closed strata.
* `SnPairSpread`.
-/

@[expose] public section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry Topology

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I : Type u} [Preorder I] {X Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i}

/-! ## Constructible logic -/

/-- Compatible constructible family. -/
structure Logic (X : Tower I) (P : ∀ i, X.obj i → Prop) : Prop where
  constructible (i : I) : IsConstructible {x | P i x}
  cart ⦃i j : I⦄ (h : i ≤ j) (x) : P i (X.map h x) ↔ P j x

namespace Logic
variable {P Q : ∀ i, X.obj i → Prop}

lemma eventually [OrderTop I] [Stages I] [X.Good] (h : X.Logic P) (ht : ∀ x, P ⊤ x) :
    ∀ᶠ i in stages I, ∀ x, P i x :=
  X.eventually_forall_cart _ (fun i => patchClosed (h.constructible i).compl) h.cart ht

lemma trivial (X : Tower I) : X.Logic (fun _ _ => True) :=
  ⟨fun _ => IsConstructible.univ, fun _ _ _ _ => Iff.rfl⟩

lemma congr (h : X.Logic P) (e : ∀ i x, P i x ↔ Q i x) : X.Logic Q :=
  (funext fun i => funext fun x => propext (e i x)) ▸ h

lemma not (h : X.Logic P) : X.Logic (fun i x => ¬ P i x) :=
  ⟨fun i => (h.constructible i).compl, fun _ _ g x => not_congr (h.cart g x)⟩

lemma and (h : X.Logic P) (k : X.Logic Q) : X.Logic (fun i x => P i x ∧ Q i x) :=
  ⟨fun i => (h.constructible i).inter (k.constructible i),
    fun _ _ g x => and_congr (h.cart g x) (k.cart g x)⟩

lemma or (h : X.Logic P) (k : X.Logic Q) : X.Logic (fun i x => P i x ∨ Q i x) :=
  ⟨fun i => (h.constructible i).union (k.constructible i),
    fun _ _ g x => or_congr (h.cart g x) (k.cart g x)⟩

lemma imp (h : X.Logic P) (k : X.Logic Q) : X.Logic (fun i x => P i x → Q i x) :=
  (h.not.or k).congr fun _ _ => imp_iff_not_or.symm

lemma iff (h : X.Logic P) (k : X.Logic Q) : X.Logic (fun i x => P i x ↔ Q i x) :=
  ((h.imp k).and (k.imp h)).congr fun _ _ => iff_iff_implies_and_implies.symm

lemma all {J : Type*} [Finite J] {R : J → ∀ i, X.obj i → Prop} (h : ∀ j, X.Logic (R j)) :
    X.Logic (fun i x => ∀ j, R j i x) where
  constructible i := by
    rw [Set.ofPred_forall]
    exact .iInter (fun j => (h j).constructible i)
  cart _ _ g x := forall_congr' (fun j => (h j).cart g x)

lemma some {J : Type*} [Finite J] {R : J → ∀ i, X.obj i → Prop} (h : ∀ j, X.Logic (R j)) :
    X.Logic (fun i x => ∃ j, R j i x) :=
  (all (fun j => (h j).not)).not.congr (by simp)

lemma preimage {R : ∀ i, Y.obj i → Prop} (h : Y.Logic R) (hf : X.Natural Y f) :
    X.Logic (fun i x => R i (f i x)) where
  constructible i := (f i).isConstructible_preimage (h.constructible i)
  cart _ _ g x := by rw [← Scheme.Hom.comp_apply, hf.w, Scheme.Hom.comp_apply, h.cart]

lemma image [OrderTop I] [X.Good] [Y.Good] (h : X.Logic P) (hf : X.Cartesian Y f)
    (hl : ∀ i, LocallyOfFinitePresentation (f i)) :
    Y.Logic (fun i y => y ∈ f i '' {x | P i x}) where
  constructible i := (f i).isConstructible_image (h.constructible i)
  cart i j g y := by
    have e : X.map g ⁻¹' {x | P i x} = {x | P j x} := Set.ext (h.cart g)
    rw [← e, Scheme.image_preimage_eq_of_isPullback (hf g)]; rfl

end Logic

lemma Cartesian.logic_range [OrderTop I] [X.Good] [Y.Good]
    (hf : X.Cartesian Y f) (hl : ∀ i, LocallyOfFinitePresentation (f i)) :
    Y.Logic (fun i y => y ∈ Set.range (f i)) :=
  ((Logic.trivial X).image hf hl).congr (by simp)

/-! ## Ideals -/
open Scheme.IdealSheafData

/-- Compatible family of fg ideal sheaves. -/
structure IdealSeq (X : Tower I) (D : ∀ i, (X.obj i).IdealSheafData) : Prop where
  fg (i : I) : (D i).FG
  cart ⦃i j : I⦄ (h : i ≤ j) : (D i).comap (X.map h) = D j

namespace IdealSeq
variable {D E : ∀ i, (X.obj i).IdealSheafData}

lemma of_abs {B : Scheme.{u}} (g : ∀ i, X.obj i ⟶ B)
    (hg : ∀ ⦃i j⦄ (e : i ≤ j), X.map e ≫ g i = g j)
    {D : B.IdealSheafData} (hd : D.FG) :
    X.IdealSeq (fun i => D.comap (g i)) :=
  ⟨fun _ => hd.comap _, fun _ _ e => by rw [← comap_comp, hg e]⟩

lemma of_bot [OrderBot I] (X : Tower I)
    {D : (X.obj ⊥).IdealSheafData} (hd : D.FG) :
    X.IdealSeq (fun _ => D.comap (X.map bot_le)) :=
  of_abs _ (fun _ _ _ => map_comp ..) hd

lemma comap {D : ∀ i, (Y.obj i).IdealSheafData} (hd : Y.IdealSeq D)
    (hf : X.Natural Y f) : X.IdealSeq (fun i => (D i).comap (f i)) :=
  ⟨fun i => (hd.fg i).comap _, fun _ _ e => by rw [← comap_comp, hf e, comap_comp, hd.cart]⟩

lemma reindex (hd : X.IdealSeq D) {J : Type u} [Preorder J] (r : J → I) (hr : Monotone r) :
    (X.reindex r hr).IdealSeq (fun i => D (r i)) :=
  ⟨fun _ => hd.fg _, fun _ _ e => hd.cart (hr e)⟩

lemma after (hd : X.IdealSeq D) [OrderTop I] {i : I} (hi : i ≠ ⊤) :
    (X.after hi).IdealSeq (fun j => D j.val) :=
  hd.reindex ..

lemma bot (X : Tower I) : X.IdealSeq (fun _ => ⊥) :=
  ⟨fun _ => fg_bot, fun _ _ _ => comap_bot ..⟩

lemma top (X : Tower I) : X.IdealSeq (fun _ => ⊤) :=
  ⟨fun _ => fg_top, fun _ _ _ => comap_top ..⟩

lemma sup (hd : X.IdealSeq D) (he : X.IdealSeq E) :
    X.IdealSeq (fun i => D i ⊔ E i) :=
  ⟨fun i => (hd.fg i).sup (he.fg i), fun _ _ _ => by rw [Scheme.IdealSheafData.comap_sup, hd.cart, he.cart]⟩

lemma mul (hd : X.IdealSeq D) (he : X.IdealSeq E) :
    X.IdealSeq (fun i => D i * E i) :=
  ⟨fun i => (hd.fg i).mul (he.fg i), fun _ _ _ => by rw [comap_mul, hd.cart, he.cart]⟩

lemma pow (hd : X.IdealSeq D) (n : ℕ) : X.IdealSeq (fun i => D i ^ n) :=
  ⟨fun i => (hd.fg i).pow _, fun _ _ _ => by rw [comap_pow, hd.cart]⟩

lemma iSup {J : Type*} [Finite J] {D : J → ∀ i, (X.obj i).IdealSheafData}
    (h : ∀ j, X.IdealSeq (D j)) : X.IdealSeq (fun i => ⨆ j, D j i) := by
  classical
  have (s : Finset J) : X.IdealSeq (fun i => s.sup (fun j => D j i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact bot X
    | insert j _ _ ih => simp only [Finset.sup_insert]; exact (h j).sup ih
  cases nonempty_fintype J
  simpa [Finset.sup_eq_iSup] using this Finset.univ

lemma prod {J : Type*} {D : J → ∀ i, (X.obj i).IdealSheafData}
    (s : Finset J) (h : ∀ j, X.IdealSeq (D j)) : X.IdealSeq (fun i => ∏ j ∈ s, D j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact top X
  | insert j _ hj ih => simp only [Finset.prod_insert hj]; exact (h j).mul ih

variable (hd : X.IdealSeq D)
include hd

@[implicit_reducible] def tower : Tower I where
  obj i := (D i).subscheme
  map h := subschemeMap _ _ (X.map h) (le_map_iff_comap_le.mpr (hd.cart h).le)
  map_refl i := by
    rw [← cancel_mono (D i).subschemeι, subschemeMap_subschemeι,
      map_refl, Category.id_comp, Category.comp_id]
  map_comp {i _ _} _ _ := by
    rw [← cancel_mono (D i).subschemeι, Category.assoc, subschemeMap_subschemeι,
      ← Category.assoc, subschemeMap_subschemeι, subschemeMap_subschemeι,
      Category.assoc, map_comp]

lemma cartesian : hd.tower.Cartesian X (fun i => (D i).subschemeι) :=
  fun _ _ h => (isPullback_of_isClosedImmersion _ _ _ _
    (subschemeMap_subschemeι _ _ _ (le_map_iff_comap_le.mpr (hd.cart h).le)).symm (by rw [ker_subschemeι, ker_subschemeι, hd.cart])).flip

lemma lfp (i : I) : LocallyOfFinitePresentation (D i).subschemeι :=
  (fg_iff_fp _).mp (hd.fg i)

lemma fp (i : I) : IsFP (D i).subschemeι := by
  have := hd.lfp i
  exact .mk

variable [OrderTop I] [Stages I] [X.Good]

instance : hd.tower.Good := hd.cartesian.good hd.fp

lemma logic_support : X.Logic (fun i x => x ∈ (D i).support) :=
  (hd.cartesian.logic_range hd.lfp).congr (fun _ _ => by rw [range_subschemeι];rfl)

lemma eventually_le (he : X.IdealSeq E) (h : D ⊤ ≤ E ⊤) :
    ∀ᶠ i in stages I, D i ≤ E i := by
  filter_upwards [hd.cartesian.descends hd.lfp he.cartesian.natural
    (inclusion h) (inclusion_subschemeι _)]
  rintro i ⟨g, e, -⟩
  simpa only [e, ker_subschemeι] using Scheme.Hom.le_ker_comp g (D i).subschemeι

lemma eventually_eq (he : X.IdealSeq E) (h : D ⊤ = E ⊤) :
    ∀ᶠ i in stages I, D i = E i :=
  ((hd.eventually_le he h.le).and (he.eventually_le hd h.ge)).mono fun _ hi =>
    le_antisymm hi.1 hi.2

end IdealSeq

lemma ker_comap {A B A' B' : Scheme.{u}}
    {v : A ⟶ B} [IsClosedImmersion v] {v' : A' ⟶ B'} {x : A' ⟶ A} {y : B' ⟶ B}
    (sq : IsPullback x v' v y) :
    v.ker.comap y = v'.ker := by
  rw [← ker_fst_of_isClosedImmersion, ← Scheme.Hom.ker_comp_of_isIso sq.flip.isoPullback.hom,
    sq.flip.isoPullback_hom_fst]

lemma Cartesian.idealSeq_ker (hf : X.Cartesian Y f)
    (hc : ∀ i, IsClosedImmersion (f i)) (hl : ∀ i, LocallyOfFinitePresentation (f i)) :
    Y.IdealSeq (fun i => (f i).ker) :=
  ⟨fun i => Scheme.Hom.fp_iff_fg_ker.mp (hl i),
    fun _ _ g => ker_comap (hf g)⟩

variable [OrderTop I] [Stages I]

lemma descendsWith_of_spreads [X.Good] (P : MorphismProperty Scheme.{u}) [Spreads P]
    {A : Scheme.{u}} {f : A ⟶ X.obj ⊤} [IsFP f] (hp : P f) :
    X.DescendsWith P f := by
  obtain ⟨i, hi, hi'⟩ := (descendsWith_fp f).family.exists_stage
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    ((hg.spread P (fun _ => inferInstance) hp).mono
      fun _ h => ⟨_, _, _, hl _, hg le_top, h⟩)

/-- Descent of a finite type ideal. -/
lemma descends_ideal [X.Good] {D : (X.obj ⊤).IdealSheafData} (hd : D.FG) :
    ∀ᶠ i in stages I, ∃ E : (X.obj i).IdealSheafData, E.FG ∧ E.comap (X.map le_top) = D := by
  have := D.fg_iff_fp.mp hd
  have : IsFP D.subschemeι := .mk
  refine (descendsWith_of_spreads @IsClosedImmersion (f := D.subschemeι) inferInstance).mono ?_
  rintro i ⟨_, v, _, _, sq, _⟩
  exact ⟨v.ker, Scheme.Hom.fp_iff_fg_ker.mp inferInstance,
    (ker_comap sq).trans D.ker_subschemeι⟩

/-! ## SNC -/

/-- Eventual version of the pointwise eventual criterion. -/
lemma eventually_forall_open_cart [X.Good]
    (P : ∀ i, X.obj i → Prop)
    (he : ∀ᶠ i in stages I, IsOpen {x | P i x} ∧
      ∀ ⦃j⦄ (g : i ≤ j) x, P i (X.map g x) ↔ P j x)
    (ht : ∀ x, P ⊤ x) :
    ∀ᶠ i in stages I, ∀ x, P i x := by
  obtain ⟨i, hi, h⟩ := eventually_stages.mp he
  exact (eventually_after hi).mpr
    ((X.after hi).eventually_forall_cart (fun j => P j.val)
      (fun j => Spectral.isPatchClosed_of_isClosed (h _ j.le).1.isClosed_compl)
      (fun j _ g x => (h _ j.le).2 (After.mono g) x) ht)

variable [X.Good] [Y.Good]

lemma Cartesian.spread_rdim (hf : X.Cartesian Y f) (hl : ∀ i, LocallyOfFinitePresentation (f i))
    (P : ℕ → Prop) (hs : Smooth (f ⊤)) (hp : ∀ x, P ((f ⊤).rdim x)) :
    ∀ᶠ i in stages I, ∀ x, P ((f i).rdim x) := by
  refine eventually_forall_open_cart _ ?_ hp
  filter_upwards [hf.spread @Smooth hl hs] with i hi
  exact ⟨(f i).isLocallyConstant_rdim {n | P n},
    fun _ g x => by rw [Scheme.Hom.rdim_baseChange (hf g)]⟩

lemma Cartesian.spread_rdim_stratum (hf : X.Cartesian Y f)
    (hl : ∀ i, LocallyOfFinitePresentation (f i))
    {W : Tower I} [W.Good] {c : ∀ i, W.obj i ⟶ X.obj i}
    (hc : W.Cartesian X c) (hcl : ∀ i, LocallyOfFinitePresentation (c i))
    (m : ℕ) (hs : Smooth (f ⊤)) (ht : Smooth (c ⊤ ≫ f ⊤))
    (hp : ∀ z, (f ⊤).rdim (c ⊤ z) = (c ⊤ ≫ f ⊤).rdim z + m) :
    ∀ᶠ i in stages I, Smooth (c i ≫ f i) ∧
      ∀ z, (f i).rdim (c i z) = (c i ≫ f i).rdim z + m := by
  have h := (hc.comp hf).spread @Smooth (fun _ => inferInstance) ht
  refine h.and (eventually_forall_open_cart _ ?_ hp)
  filter_upwards [hf.spread @Smooth hl hs, h] with i hi hi'
  constructor
  · have lc : IsLocallyConstant (fun z => (f i).rdim (c i z)) :=
      fun s => ((f i).isLocallyConstant_rdim s).preimage (c i).continuous
    exact lc.prodMk (c i ≫ f i).isLocallyConstant_rdim {p | p.1 = p.2 + m}
  · intro j g z
    rw [← Scheme.Hom.comp_apply, hc.w, Scheme.Hom.comp_apply,
      Scheme.Hom.rdim_baseChange (hf g), Scheme.Hom.rdim_baseChange (hc.comp hf g)]

/-- Relative strict normal crossings spreads. -/
lemma Cartesian.spread_snc {ι : Type*}
    (hf : X.Cartesian Y f) (hl : ∀ i, LocallyOfFinitePresentation (f i))
    {D : ∀ i, ι → (X.obj i).IdealSheafData}
    (hd : ∀ j, X.IdealSeq (fun i => D i j))
    (h : (f ⊤).SNC (D ⊤)) :
    ∀ᶠ i in stages I, (f i).SNC (D i) := by
  have := h.finite
  obtain ⟨hs, hc⟩ := Scheme.Hom.snc_iff_strata.mp h
  simp only [Scheme.Hom.snc_iff_strata]
  refine (hf.spread @Smooth hl hs).and (eventually_all.mpr fun s => ?_)
  have hs' := IdealSeq.iSup (fun j : s => hd j)
  exact hf.spread_rdim_stratum hl hs'.cartesian hs'.lfp _ hs (hc s).1 (hc s).2

omit [Stages I] in
lemma Logic.compact {P : ∀ i, X.obj i → Prop} (h : X.Logic P) (i) : IsCompact {x | P i x} :=
  have : SpectralSpace (X.obj i) := .mk
  (patchClosed (h.constructible i)).isCompact

lemma Cartesian.spread_smoothOn
    (hf : X.Cartesian Y f) (hl : ∀ i, LocallyOfFinitePresentation (f i))
    {P : ∀ i, X.obj i → Prop}
    (hc : X.Logic P) (ho : ∀ i, IsOpen {x | P i x})
    (h : ∀ x, P ⊤ x → (f ⊤).SmoothAt x) :
    ∀ᶠ i in stages I, ∀ x, P i x → (f i).SmoothAt x := by
  let U (i) : (X.obj i).Opens := ⟨_, ho i⟩
  have hu : X.OpenFamily U := fun _ _ e => SetLike.ext (hc.cart e)
  have := hu.good hc.compact
  refine ((hu.cartesian.comp hf).spread @Smooth (fun _ => inferInstance) ?_).mono
    (fun i _ x hx => (((U i).ι ≫ f i).smoothAt ⟨x, hx⟩).of_open)
  exact Scheme.Hom.smooth_iff_forall_smoothAt.mpr fun x =>
    ((U ⊤).ι.smoothAt x).comp (h _ x.2)

end OAI.NumberTheory.Transcendence.Spread.Tower

/-! ## Use on scopes -/

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I : Type u} [Preorder I] {c d : I}

namespace Scope

lemma up_not_top (h : c ≤ d) (i : Scope d) (hne : i ≠ ⊤) : i.up h ≠ ⊤ :=
  fun e => hne (idx_eq_top.mp (congrArg idx e))

variable [IsDirectedOrder I]

lemma up_cofinal (h : c ≤ d) (i : Scope c) (hi : i ≠ ⊤) :
    ∃ j : Scope d, j ≠ ⊤ ∧ i ≤ j.up h := by
  obtain ⟨a, ha, rfl⟩ := exists_of hi
  obtain ⟨b, hab, hdb⟩ := exists_ge_ge a d
  exact ⟨of b hdb, of_ne_top _ _, WithTop.coe_le_coe.mpr hab⟩

lemma eventually_iff_up (h : c ≤ d) {p : Scope c → Prop} :
    (∀ᶠ i in stages (Scope c), p i) ↔ ∀ᶠ j in stages (Scope d), p (j.up h) := by
  rw [eventually_stages, eventually_stages]
  constructor
  · rintro ⟨i, hi, hi'⟩
    obtain ⟨j, hj, e⟩ := up_cofinal h i hi
    exact ⟨j, hj, fun _ g => hi' _ (e.trans (mono_up h g))⟩
  · rintro ⟨j, hj, hj'⟩
    exact ⟨j.up h, up_not_top h j hj, fun i e => hj' ⟨i.idx, j.le.trans e⟩ e⟩

end Scope

namespace Tower
variable {X Y : Tower (Scope c)}

@[implicit_reducible] def resScope (X : Tower (Scope c)) (h : c ≤ d) : Tower (Scope d) :=
  X.reindex _ (Scope.mono_up h)

instance [IsDirectedOrder I] [X.Good] (h : c ≤ d) : (X.resScope h).Good :=
  X.good_reindex _ _ rfl (Scope.up_not_top h) (Scope.up_cofinal h)

lemma Natural.resScope {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Natural Y f) (h : c ≤ d) :
    (X.resScope h).Natural (Y.resScope h) (fun i => f (i.up h)) :=
  hf.reindex ..

lemma Cartesian.resScope {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f) (h : c ≤ d) :
    (X.resScope h).Cartesian (Y.resScope h) (fun i => f (i.up h)) :=
  hf.reindex ..

lemma IdealSeq.resScope {D : ∀ i, (X.obj i).IdealSheafData}
    (hd : X.IdealSeq D) (h : c ≤ d) :
    (X.resScope h).IdealSeq (fun i => D (i.up h)) :=
  hd.reindex ..

variable [IsDirectedOrder I]

lemma lift_ideal [X.Good] {D : (X.obj ⊤).IdealSheafData} (hd : D.FG) :
    From c fun d h => Lifts (fun i : Scope d => (X.obj (i.up h)).IdealSheafData)
      D (X.resScope h).IdealSeq := by
  refine (descends_ideal hd).from_scope.mono fun d h ht => ?_
  obtain ⟨E, he, e⟩ := ht ⊥
  exact .intro _ e (IdealSeq.of_bot _ he)

/-- Extend a scoped tower to all indices by clamping. -/
lemma exists_extension (X : Tower (Scope c)) [X.Good] :
    ∃ S : Tower (WithTop I), S.Good ∧ X = S.onScope c := by
  classical
  have : Nonempty I := ⟨c⟩
  let r (i : WithTop I) : Scope c := if h : (c : WithTop I) ≤ i then ⟨i, h⟩ else ⊥
  have hr : Monotone r := by
    intro i j e
    by_cases h : (c : WithTop I) ≤ i
    · simpa only [r, dite_eq_left h, dite_eq_left (h.trans e), Scope.le_iff] using e
    · simp [r, h]
  have hid (i : Scope c) : r i.idx = i := dite_eq_left i.le
  have hne (i : WithTop I) (hi : i ≠ ⊤) : r i ≠ ⊤ := by
    unfold r
    split
    · exact fun e => hi (congrArg Scope.idx e)
    · exact Scope.of_ne_top _ _
  refine ⟨_, X.good_reindex r hr (hid ⊤) hne (fun i hi =>
    ⟨i.idx, mt Scope.idx_eq_top.mp hi, (hid i).ge⟩), ?_⟩
  have he : r ∘ Scope.idx = @id (Scope c) := funext hid
  change X = X.reindex (r ∘ Scope.idx) (hr.comp Scope.mono_idx)
  have H (g) (hg : Monotone g) (e : g = id) : X = X.reindex g hg := by cases e; rfl
  exact H _ _ he

end Tower

/-! ## Spreading good pairs -/

section
variable {K : Type} [Preorder K] [IsDirectedOrder K] {p : K}
    {S : Tower (WithTop K)} [S.Good]
    {B U : ∀ i : Scope p, SFT (S.obj i.idx)}
    {u : Unif S U} {b : Unif S B} {α : Type} [LinearOrder α] [Finite α]
    {j : ∀ i, U i ⟶ B i}

open Tower

private lemma sn_of_lift (hj : u.Hom b j)
    {D : ∀ i, α → (B i).X.IdealSheafData}
    (hd : ∀ l, b.tower.IdealSeq (fun i => D i l))
    (hs : (B ⊤).π.SNC (D ⊤)) (hp : IsProjective (B ⊤).π)
    (ho : IsOpenImmersion (j ⊤).hom)
    (hr : ∀ x, x ∈ Set.range (j ⊤).hom ↔ ∀ l, x ∉ (D ⊤ l).support) :
    ∀ᶠ i in stages (Scope p), ∃ P : SnPair (S.obj i.idx), P.U = U i := by
  have lr := hj.cartesian.logic_range (fun i =>
    (Unif.hom_fp i (j i) u).toLocallyOfFinitePresentation)
  filter_upwards [
    (lr.iff (Logic.all (fun l => (hd l).logic_support.not))).eventually hr,
    b.spread @IsProjective hp, hj.spread @IsOpenImmersion ho,
    b.cartesian.spread_snc b.lfp (D := D) hd hs] with i hri hpi hoi hsi
  exact ⟨{ bar := B i, Label := α, D := D i, snc := hsi, U := U i, j := j i, range := hri }, rfl⟩

private lemma sn_spread (u : Unif S U) (b : Unif S B)
    {D : α → (B ⊤).X.IdealSheafData} {j : U ⊤ ⟶ B ⊤}
    (hs : (B ⊤).π.SNC D) (hp : IsProjective (B ⊤).π)
    (ho : IsOpenImmersion j.hom)
    (hr : ∀ x, x ∈ Set.range j.hom ↔ ∀ l, x ∉ (D l).support) :
    ∀ᶠ i in stages (Scope p), ∃ P : SnPair (S.obj i.idx), P.U = U i := by
  obtain ⟨q, h, ⟨j', hj⟩, hh⟩ := ((u.spread_hom b j).and
    (From.all (fun l => lift_ideal (X := b.tower) (hs.fg l)))).exists
  unfold Lifts at hh
  choose E he using hh
  exact (Scope.eventually_iff_up h).mpr (sn_of_lift hj
    (D := fun i l => (E l).val i) he hs hp ho hr)

end

@[instance] theorem SnPairSpread.assemblyStep : SnPairSpread where
  eventual := by
    intro K _ _ S _ p U u h
    obtain ⟨@⟨B, α, inst, D, hs, hp, A, j, ho, hr⟩, e⟩ := h
    change A = U ⊤ at e; subst A
    have := hs.finite
    have := hs.smooth
    obtain ⟨q, h, B', ⟨b⟩⟩ := (spread_obj_from S B (.mk) p).exists
    exact (Scope.eventually_iff_up h).mpr
      (sn_spread (u.res h) b (D := D) (j := j) hs hp ho hr)

end OAI.NumberTheory.Transcendence.Spread
