module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

@[expose] public section
noncomputable section

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    {f : R →+* A} {g : A →+* B} {ι κ : Type*} {z : ι → A} {t : κ → A}

section Coord

variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom g]

/-- Coordinate systems lift along local maps. -/
lemma FormalCoord.of_postcomp
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) :
    f.FormalCoord z := by
  refine (formalCoord_iff_surjective_evalPi hf ft g).mpr fun v => ?_
  obtain ⟨w, hw⟩ := h.surjective_evalPi (RingHom.id B) v
  exact ⟨Tangent.push (RingHom.id R) g rfl rfl w, hw⟩

open IsLocalRing

lemma UnramCoord.of_surjective (h : (g.comp f).UnramCoord (g ∘ z))
    (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) :
    f.UnramCoord (Sum.elim z t) := by
  let r := residue B
  rw [unramCoord_iff_injective_evalPi ft (r.comp g), injective_iff_map_eq_zero]
  intro v hv
  have ker_le : ker g ≤ ker v.dualHom := by
    rw [hk, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have ht : t i ∈ ker g := hk.symm ▸ Ideal.subset_span ⟨i, rfl⟩
    exact mem_ker.mpr (TrivSqZeroExt.ext (by simp [mem_ker.mp ht]) (congrFun hv (.inr i)))
  let d := g.liftOfSurjective hg ⟨v.dualHom, ker_le⟩
  have e : d.comp g = v.dualHom := g.liftOfSurjective_comp ..
  obtain ⟨w, hw⟩ := Tangent.exists_dualHom (f := g.comp f) (x := r) d
    ((RingHom.cancel_right hg).mp (by rw [RingHom.comp_assoc, e, Tangent.red_comp_dualHom]))
    (by rw [← RingHom.comp_assoc, e, Tangent.dualHom_comp, RingHom.comp_assoc])
  rw [← hw] at e
  have he (a : A) : w (g a) = v a :=
    congrArg TrivSqZeroExt.snd (RingHom.congr_fun e a)
  have : w = 0 := h.ext_tangent fun i => (he _).trans (congrFun hv (.inl i))
  rw [this] at he
  exact Tangent.ext fun a => (he a).symm

omit [IsLocalHom g] in
lemma UnramCoord.ker_eq_of_quotient
    (h : f.UnramCoord (Sum.elim z t)) (hb : (g.comp f).FormalCoord (g ∘ z))
    (hg : Function.Surjective g) (fg : (ker g).FG) (ht : ∀ i, t i ∈ ker g) :
    ker g = Ideal.span (Set.range t) := by
  let J := Ideal.span (Set.range t)
  have hj : J ≤ ker g := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ht i)
  let K := J ⊔ ker g * ker g
  let p := Ideal.Quotient.mk K
  have hK : K ≤ ker g := sup_le hj Ideal.mul_le_left
  let q := Ideal.Quotient.lift K g hK
  have e : q.comp p = g := rfl
  have nil : IsNilpotent (ker q) := by
    refine ⟨2, ?_⟩
    have eq : ker q = (ker g).map p := by
      exact (Ideal.map_comap_of_surjective p Ideal.Quotient.mk_surjective (ker q)).symm
    change _ = (⊥ : Ideal _)
    rw [eq, pow_two, ← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  obtain ⟨b, hp, he, hz⟩ := hb.lift (Ideal.Quotient.lift_surjective_of_surjective _ _ hg)
    nil (a := RingHom.id B) (r := p.comp f) rfl (p ∘ z) (fun _ => rfl)
  have eq : b.comp g = p := by
    refine h.ext nil (by rw [← RingHom.comp_assoc, hp, e]; rfl)
      (by rw [RingHom.comp_assoc, he]) (Sum.rec hz fun i => ?_)
    change b (g (t i)) = p (t i)
    rw [mem_ker.mp (ht i), map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show J ≤ K from le_sup_left) (Ideal.subset_span ⟨i, rfl⟩))).symm
  have hk : ker g ≤ K := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p a = 0
    rw [← eq, RingHom.comp_apply, mem_ker.mp ha, map_zero]
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot fg ?_ hk) hj
  rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  exact le_maximalIdeal (ker_ne_top g)

lemma FormalChart.extract_ker
    (h : (g.comp f).FormalChart (g ∘ z)) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ,
      f.FormalChart (Sum.elim z (t ∘ a)) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨a, ha⟩ := (h.formalCoord.of_postcomp hf ft).exists_chart_of_unramCoord ft
    (h.unramCoord.of_surjective ft hg hk)
  exact ⟨a, ha, ha.unramCoord.ker_eq_of_quotient h.formalCoord hg fg
    (fun i => hk.symm ▸ Ideal.subset_span ⟨_,rfl⟩)⟩

omit [IsLocalHom g] in
lemma FormalCoord.rdim_quotient (h : f.FormalCoord z) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (hk : ker g = Ideal.span (Set.range z)) :
    f.rdim = (g.comp f).rdim + Nat.card ι := by
  obtain ⟨u, hu⟩ := h.exists_chart ft
  rw [(hu.quotient hg hk).rdim_eq, Nat.card_fin, Nat.sub_add_cancel (h.card_le ft)]

lemma FormalChart.of_surjective
    (h : (g.comp f).FormalChart (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalChart (Sum.elim z t) := by
  have := (h.formalCoord.of_postcomp hf ft).finite ft
  exact (h.unramCoord.of_surjective ft hg hk).chart hf ft (by rw [Nat.card_sum, ← h.rdim_eq]; exact le)

lemma FormalCoord.of_surjective
    (h : (g.comp f).FormalCoord (g ∘ z))
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord (Sum.elim z t) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose v hv using fun i => hg (u i)
  have h' : (g.comp f).FormalChart (g ∘ Sum.elim z v) := by
    convert hu using 1
    exact funext (Sum.rec (fun _ => rfl) hv)
  convert (h'.of_surjective hf ft hg hk le).formalCoord.restrict
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Function.injective_id⟩) using 1
  exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma FormallySmooth.formalCoord_ker (h : (g.comp f).FormallySmooth)
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (hg : Function.Surjective g)
    (hk : ker g = Ideal.span (Set.range t)) [_root_.Finite κ]
    (le : (g.comp f).rdim + Nat.card κ ≤ f.rdim) :
    f.FormalCoord t :=
  ((formalCoord_empty.mpr h).of_surjective (z := Empty.elim) hf ft hg hk le).restrict (e := Sum.inr) Sum.inr_injective

lemma FormallySmooth.extract_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG)
    (hk : ker g = Ideal.span (Set.range t)) :
    ∃ a : Fin (f.rdim - (g.comp f).rdim) → κ,
      f.FormalCoord (t ∘ a) ∧ ker g = Ideal.span (Set.range (t ∘ a)) := by
  obtain ⟨u, hu⟩ := h.exists_chart (ft.comp (FiniteType.of_surjective g hg).essFiniteType)
  choose z hz using fun i => hg (u i)
  have hc : (g.comp f).FormalChart (g ∘ z) := by convert hu using 1; exact funext hz
  have he := hc.extract_ker hf ft hg fg hk
  rw [Nat.card_fin] at he
  obtain ⟨a, ha, eq⟩ := he
  exact ⟨a, ha.formalCoord.restrict (e := Sum.inr) Sum.inr_injective, eq⟩

lemma FormallySmooth.exists_formalCoord_ker
    (h : (g.comp f).FormallySmooth) (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hg : Function.Surjective g) (fg : (ker g).FG) :
    ∃ t : Fin (f.rdim - (g.comp f).rdim) → A,
      f.FormalCoord t ∧ ker g = Ideal.span (Set.range t) := by
  obtain ⟨a,h⟩ := h.extract_ker hf ft hg fg (t := ((↑) : ker g → A)) (by simp; exact (Ideal.span_eq _).symm)
  exact ⟨_,h⟩

end Coord
end RingHom

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

open IdealSheafData

section FP

variable {i : Z ⟶ X} [IsClosedImmersion i]

lemma forall_fpAt_iff_affine {U : S.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (∀ x ∈ V, f.FPAt x) ↔ (f.appLE U V e).hom.FinitePresentation := by
  rw [← Sp.fp_map_iff, fp_iff_forall_fpAt]
  constructor
  · intro h x
    apply FPAt.of_comp (g := hU.fromSpec) _ (fpAt ..)
    rw [show Sp.map (f.appLE U V e).hom ≫ hU.fromSpec = hV.fromSpec ≫ f from
      hU.SpecMap_appLE_fromSpec f hV e]
    exact (fpAt ..).comp (h _ (hV.range_fromSpec.le (Set.mem_range_self x)))
  · intro h x hx
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hx
    apply FPAt.of_open
    rw [← hU.SpecMap_appLE_fromSpec f hV e]
    exact (h y).comp (fpAt ..)

private lemma fp_iff_fg {R T : Type*} [CommRing R] [CommRing T] (p : R →+* T)
    (hp : Function.Surjective p) : p.FinitePresentation ↔ (RingHom.ker p).FG := by
  refine ⟨fun h => ?_, RingHom.FinitePresentation.of_surjective _ hp⟩
  algebraize [p]
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R T) hp
private lemma fp_iff_fg_ker_affine (U : X.affineOpens) :
    (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.ker.ideal U).FG := by
  have e : (∀ z, i z ∈ U.1 → i.FPAt z) ↔ (i.appLE U.1 _ le_rfl).hom.FinitePresentation :=
    forall_fpAt_iff_affine U.2 (U.2.preimage i) le_rfl
  rw [e, i.ker_apply, appLE_eq_app]
  exact fp_iff_fg _ (i.app_surjective _ U.2)

lemma fp_iff_fg_ker : LocallyOfFinitePresentation i ↔ i.ker.FG := by
  rw [fp_iff_forall_fpAt]
  refine ⟨fun h U => (fp_iff_fg_ker_affine U).mp fun z _ => h z, fun h z => ?_⟩
  obtain ⟨U,hz⟩ := exists_mem_affine (i z)
  exact (fp_iff_fg_ker_affine U).mpr (h U) z hz

private lemma refine_affine {x : X} {P : X → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, P y := by
  obtain ⟨t, ht, op, hx⟩ := mem_nhds_iff.mp h
  obtain ⟨U, hU, hx', hu⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨t,op⟩) hx
  exact ⟨⟨U,hU⟩, hx', fun _ hy => ht (hu hy)⟩
lemma fpAt_iff_fgAt_ker {z : Z} : i.FPAt z ↔ FGAt (i z) i.ker.stalk := by
  constructor
  · intro h
    have he := h.eventually
    rw [i.isClosedEmbedding.isInducing.nhds_eq_comap, Filter.eventually_comap] at he
    obtain ⟨U,hz,hu⟩ := refine_affine he
    exact (fg_ideal_iff U).mp ((fp_iff_fg_ker_affine U).mp fun z hz => hu _ hz z rfl) _ hz
  · intro h
    obtain ⟨U,hz,hu⟩ := refine_affine h.eventually
    exact (fp_iff_fg_ker_affine U).mpr ((fg_ideal_iff U).mpr hu) z hz

lemma FPAt.fg_ker_mapOs {z : Z} (h : i.FPAt z) : (RingHom.ker (i.mapOs z)).FG := by
  rw [← i.stalk_ker]
  exact (fpAt_iff_fgAt_ker.mp h).fg

end FP
end Hom

lemma IdealSheafData.fg_iff_fp (I : X.IdealSheafData) :
    I.FG ↔ LocallyOfFinitePresentation I.subschemeι := by
  rw [Hom.fp_iff_fg_ker, I.ker_subschemeι]

namespace Hom

variable {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}
    {ι κ : Type*} {t : ι → X.Os (i z)} {s : κ → X.Os (i z)}

lemma Coord.closed (h : f.Coord (i z) t) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).SmoothAt z := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.formallySmooth_quotient (i.stalkMap_surjective z)
    ((i.stalk_ker z).symm.trans hk)

lemma Coord.closed_sum (h : f.Coord (i z) (Sum.elim t s)) (hi : i.FPAt z)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    (i ≫ f).Coord z (i.mapOs z ∘ s) := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.quotient (i.stalkMap_surjective z) ((i.stalk_ker z).symm.trans hk)

lemma Coord.closed_set (h : f.Coord (i z) t) (hi : i.FPAt z) {a : Set ι}
    (hk : i.ker.stalk (i z) = Ideal.span (t '' a)) :
    (i ≫ f).Coord z (fun j : ↥(aᶜ) => i.mapOs z (t j)) := by
  refine ⟨hi.comp h.fpAt, ?_⟩
  rw [comp_mapOs]
  exact h.formal.quotient_set (i.stalkMap_surjective z) ((i.stalk_ker z).symm.trans hk)

lemma Coord.rdim_closed (h : f.Coord (i z) t)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card ι := by
  rw [rdim,rdim,comp_mapOs]
  exact h.formal.rdim_quotient h.fpAt.essFiniteType (i.stalkMap_surjective z) (by rwa [← stalk_ker])

lemma SmoothAt.exists_coord_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z)) :
    ∃ t : Fin (f.rdim (i z) - (i ≫ f).rdim z) → X.Os (i z),
      f.Coord (i z) t ∧ i.ker.stalk (i z) = Ideal.span (Set.range t) := by
  have hh := h.formal
  unfold rdim
  rw [comp_mapOs] at hh ⊢
  obtain ⟨t, ht, he⟩ := hh.exists_formalCoord_ker hf.formal hf.fpAt.essFiniteType
    (i.stalkMap_surjective z) (h.fpAt.of_comp hf.fpAt).fg_ker_mapOs
  exact ⟨t, ⟨hf.fpAt, ht⟩, (i.stalk_ker z).trans he⟩

lemma SmoothAt.rdim_le_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z)) :
    (i ≫ f).rdim z ≤ f.rdim (i z) := by
  obtain ⟨_, ht, he⟩ := h.exists_coord_closed hf
  exact le_trans (Nat.le_add_right _ _) (ht.rdim_closed he).ge

lemma coord_of_closed (h : (i ≫ f).SmoothAt z) (hf : f.SmoothAt (i z))
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) [Finite ι]
    (le : (i ≫ f).rdim z + Nat.card ι ≤ f.rdim (i z)) :
    f.Coord (i z) t := by
  have hh := h.formal
  unfold rdim at le
  rw [comp_mapOs] at hh le
  exact ⟨hf.fpAt, hh.formalCoord_ker hf.formal hf.fpAt.essFiniteType
    (i.stalkMap_surjective z) (by rwa [← stalk_ker]) le⟩

omit [IsClosedImmersion i] in
lemma Coord.of_precomp (h : (i ≫ f).Coord z (i.mapOs z ∘ t)) (hf : f.SmoothAt (i z)) :
    f.Coord (i z) t := by
  have hh := h.formal
  rw [comp_mapOs] at hh
  exact ⟨hf.fpAt, hh.of_postcomp hf.formal hf.fpAt.essFiniteType⟩

lemma Coord.of_closed (h : (i ≫ f).Coord z (i.mapOs z ∘ s))
    (ht : f.Coord (i z) t) (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    f.Coord (i z) (Sum.elim t s) := by
  have hh := h.formal
  have eq := ht.rdim_closed hk
  unfold rdim at eq
  rw [comp_mapOs] at hh eq
  have := ht.finite
  rw [i.stalk_ker] at hk
  have hc : f.Coord (i z) (Sum.elim s t) := ⟨ht.fpAt, hh.of_surjective
    ht.smoothAt.formal ht.fpAt.essFiniteType (i.stalkMap_surjective z) hk eq.ge⟩
  convert hc.reindex (Equiv.sumComm _ _) using 1
  exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

lemma smoothIdeal_ker_iff :
    f.SmoothIdeal i.ker ↔ Smooth (i ≫ f) ∧ ∀ z, f.SmoothAt (i z) := by
  have e := i.support_ker.trans i.isClosedEmbedding.isClosed_range.closure_eq
  rw [smooth_iff_forall_smoothAt]
  constructor
  · intro h
    have : LocallyOfFinitePresentation i := fp_iff_fg_ker.mpr h.fg
    have hz (z : Z) : i z ∈ i.ker.support := e.ge ⟨z,rfl⟩
    refine ⟨fun z => ?_, fun z => h.smoothAt (hz z)⟩
    obtain ⟨_, _, _, hc, he⟩ := h.coord _ (hz z)
    exact hc.closed (fpAt ..) he
  · rintro ⟨h, hf⟩
    refine ⟨fp_iff_fg_ker.mp (fp_iff_forall_fpAt.mpr fun z =>
      (h z).fpAt.of_comp (hf z).fpAt), fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := e.le hx
    obtain ⟨_, hc, he⟩ := (h z).exists_coord_closed (hf z)
    exact hc.smoothIdeal_coord he

lemma smoothIdeal_iff {I : X.IdealSheafData} :
    f.SmoothIdeal I ↔ Smooth (I.subschemeι ≫ f) ∧ ∀ x ∈ I.support, f.SmoothAt x := by
  have e := I.subschemeι.support_ker.trans
    I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq
  rw [I.ker_subschemeι] at e
  conv_lhs => rw [← I.ker_subschemeι, smoothIdeal_ker_iff]
  exact and_congr_right fun _ => ⟨fun h x hx => by obtain ⟨z,rfl⟩ := e.le hx; exact h z,
    fun h z => h _ (e.ge ⟨z,rfl⟩)⟩

lemma _root_.RingHom.FormalCoord.of_same_span
    {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {p : R →+* A} {u : ι → A} {v : κ → A}
    (h : p.FormalCoord u) (ft : p.EssFiniteType)
    (hne : Ideal.span (Set.range u) ≠ ⊤) (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [_root_.Finite κ] (hle : Nat.card κ ≤ Nat.card ι) :
    p.FormalCoord v := by
  let I := Ideal.span (Set.range u)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I) := .of_surjective _ Ideal.Quotient.mk_surjective
  exact (h.formallySmooth_quotient Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := I))).formalCoord_ker
    h.formallySmooth ft Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans he.symm)
    ((Nat.add_le_add_left hle _).trans (h.rdim_quotient ft Ideal.Quotient.mk_surjective Ideal.mk_ker).ge)

lemma Coord.of_same_span {x : X} {u : ι → X.Os x} {v : κ → X.Os x}
    (h : f.Coord x u) (hne : Ideal.span (Set.range u) ≠ ⊤)
    (he : Ideal.span (Set.range v) = Ideal.span (Set.range u))
    [Finite κ] (hle : Nat.card κ ≤ Nat.card ι) :
    f.Coord x v :=
  ⟨h.fpAt, h.formal.of_same_span h.fpAt.essFiniteType hne he hle⟩

end Hom

variable {ι κ : Type*} {x : X}

namespace IdealSheafData

lemma fgAt_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, FGAt x (D i).stalk) : FGAt x (iSup D).stalk := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun I : X.IdealSheafData => FGAt x I.stalk) ?_
    (fun _ a _ b => ?_) (fun i _ => h i)
  · exact (fgAt_bot x).congr (Filter.Eventually.of_forall fun _ => (stalk_bot _).symm)
  · exact (a.sup b).congr (Filter.Eventually.of_forall fun _ => (stalk_sup ..).symm)

lemma fg_iSup [Finite ι] {D : ι → X.IdealSheafData}
    (h : ∀ i, (D i).FG) : (iSup D).FG :=
  fg_iff.mpr fun _ => fgAt_iSup fun i => (h i).fgAt _

end IdealSheafData

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma SNCAt.exists_coord_range (h : f.SNCAt x D) {e : κ → ι}
    (he : Function.Injective e) (hx : x ∈ (⨆ j, D (e j)).support) :
    ∃ t : κ → X.Os x, f.Coord x t ∧
      (∀ j, (D (e j)).stalk x = Ideal.span {t j}) ∧
      (⨆ j, D (e j)).stalk x = Ideal.span (Set.range t) := by
  simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx
  obtain ⟨u, hu, hh⟩ := h.coord
  let p (j : κ) : active x D := ⟨_, hx j⟩
  have hp : Function.Injective p := fun _ _ h => he (congrArg (fun i => i.val) h)
  refine ⟨_, hu.restrict hp, fun j => hh (p j), ?_⟩
  rw [stalk_iSup, Ideal.span_range_eq_iSup]
  exact iSup_congr fun j => hh (p j)

lemma SNCAt.coord_of_span (h : f.SNCAt x D) {e : κ → ι}
    (he : Function.Injective e) (hx : x ∈ (⨆ j, D (e j)).support)
    {t : κ → X.Os x} (ht : (⨆ j, D (e j)).stalk x = Ideal.span (Set.range t)) :
    f.Coord x t := by
  obtain ⟨_, hc, -, he⟩ := h.exists_coord_range he hx
  have := hc.finite
  exact hc.of_same_span (by rwa [← he, ← mem_support_iff_stalk_ne_top])
    (ht.symm.trans he) le_rfl

lemma SNCAt.coord_of_gens (h : f.SNCAt x D) {t : active x D → X.Os x}
    (ht : ∀ j : active x D, (D j).stalk x = Ideal.span {t j}) :
    f.Coord x t := by
  apply h.coord_of_span (e := fun i : active x D => i.val) Subtype.val_injective
  · simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf]
    exact fun j => j.2
  · rw [stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr ht

lemma SNC.smoothIdeal_range (h : f.SNC D) {e : κ → ι} (he : Function.Injective e) :
    f.SmoothIdeal (⨆ j, D (e j)) := by
  have := h.finite
  have := Finite.of_injective _ he
  refine ⟨fg_iSup (fun _ => h.fg _), fun x hx => ?_⟩
  obtain ⟨_, hc, -, he⟩ := (h.sncAt x).exists_coord_range he hx
  exact hc.smoothIdeal_coord he

lemma SNC.smoothIdeal (h : f.SNC D) (s : Set ι) :
    f.SmoothIdeal (⨆ j : s, D j.val) :=
  h.smoothIdeal_range Subtype.val_injective

lemma SNC.smoothIdeal_mem (h : f.SNC D) (j : ι) : f.SmoothIdeal (D j) := by
  simpa using h.smoothIdeal_range (e := fun _ : Unit => j)
    (Function.injective_of_subsingleton _)

private lemma mem_support_image : i z ∈ i.ker.support :=
  i.support_ker.ge (subset_closure ⟨z,rfl⟩)

lemma SNCAt.rdim_stratum_range (h : f.SNCAt (i z) D)
    {e : κ → ι} (he : Function.Injective e) (hk : i.ker = ⨆ j, D (e j)) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card κ := by
  obtain ⟨_, hc, -, he⟩ := h.exists_coord_range he (hk ▸ mem_support_image)
  exact hc.rdim_closed (by rwa [hk])

lemma SNCAt.stratum_range {σ : Type*} (h : f.SNCAt (i z) D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNCAt z (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ he
  have := Finite.of_injective _ hm
  have fp : i.FPAt z := fpAt_iff_fgAt_ker.mpr (by
    rw [hk]
    exact fgAt_iSup fun j => h.fgAt (e j))
  let E := fun j => (D (m j)).comap i
  let p : κ ⊕ active z E → ι := Sum.elim e (m ∘ Subtype.val)
  have hp : Function.Injective p :=
    Sum.elim_injective.mpr ⟨he, hm.comp Subtype.val_injective, fun a b => hne a b⟩
  have hx : i z ∈ (⨆ j, D (p j)).support := by
    have hx : i z ∈ (⨆ j, D (e j)).support := hk ▸ mem_support_image
    simp only [support_iSup, TopologicalSpace.Closeds.mem_iInf] at hx ⊢
    refine Sum.rec hx fun j => ?_
    have hj : z ∈ ((D (m j)).comap i).support := j.2
    rw [support_comap] at hj
    exact hj
  obtain ⟨t, hc, ht, -⟩ := h.exists_coord_range hp hx
  have hc' : f.Coord (i z) (Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr)) := by
    convert hc using 1
    exact funext (Sum.rec (fun _ => rfl) (fun _ => rfl))
  refine ⟨inferInstance, fun j => ((h.fgAt (m j)).comap i z).congr
      (Filter.Eventually.of_forall fun _ => (stalk_comap ..).symm),
    _, hc'.closed_sum fp ?_, fun j => ?_⟩
  · rw [hk, stalk_iSup, Ideal.span_range_eq_iSup]
    exact iSup_congr fun j => ht (.inl j)
  · rw [stalk_comap, (show (D (m j)).stalk (i z) = _ from ht (.inr j)),
      Ideal.map_span, Set.image_singleton]
    rfl

lemma SNC.stratum_range {σ : Type*} (h : f.SNC D)
    {e : κ → ι} {m : σ → ι}
    (he : Function.Injective e) (hm : Function.Injective m) (hne : ∀ a b, e a ≠ m b)
    (hk : i.ker = ⨆ j, D (e j)) :
    (i ≫ f).SNC (fun j => (D (m j)).comap i) := by
  have := h.finite
  have := Finite.of_injective _ hm
  exact snc_iff.mpr fun _ => (h.sncAt _).stratum_range he hm hne hk

lemma SNC.rdim_stratum (h : f.SNC D) (s : Set ι)
    (hk : i.ker = ⨆ j : s, D j.val) (z : Z) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card s :=
  (h.sncAt _).rdim_stratum_range Subtype.val_injective hk

lemma SNC.stratum (h : f.SNC D) (s : Set ι) (hk : i.ker = ⨆ j : s, D j.val) :
    (i ≫ f).SNC (fun j : ↥(sᶜ) => (D j.val).comap i) :=
  h.stratum_range Subtype.val_injective Subtype.val_injective
    (fun a b e => b.2 (e ▸ a.2)) hk

lemma SNC.stratum_one (h : f.SNC D) (j : ι) (hk : i.ker = D j) :
    (i ≫ f).SNC (fun j' : {i // i ≠ j} => (D j'.val).comap i) :=
  h.stratum_range (e := fun _ : Unit => j) (Function.injective_of_subsingleton _)
    Subtype.val_injective (fun _ b => b.2.symm) (by simpa)

lemma SNCAt.of_smooth_stratum [Finite ι] (fg : ∀ j, FGAt (i z) (D j).stalk)
    (prin : ∀ j : active (i z) D, ∃ t, (D j).stalk (i z) = Ideal.span {t})
    (hk : i.ker.stalk (i z) = ⨆ j : active (i z) D, (D j).stalk (i z))
    (hf : f.SmoothAt (i z)) (hs : (i ≫ f).SmoothAt z)
    (le : (i ≫ f).rdim z + Nat.card (active (i z) D) ≤ f.rdim (i z)) :
    f.SNCAt (i z) D := by
  choose t ht using prin
  refine ⟨inferInstance, fg, t, coord_of_closed hs hf ?_ le, ht⟩
  rw [hk, Ideal.span_range_eq_iSup]
  exact iSup_congr ht

/-- Criterion by expected dimension of closed strata. -/
lemma snc_iff_strata [Finite ι] : f.SNC D ↔ Smooth f ∧ ∀ s : Set ι,
    let i := (⨆ j : s, D j.val).subschemeι
    Smooth (i ≫ f) ∧ ∀ z, f.rdim (i z) = (i ≫ f).rdim z + Nat.card s := by
  refine ⟨fun h => ⟨h.smooth, fun s =>
    ⟨(h.stratum s (ker_subschemeι _)).smooth, h.rdim_stratum s (ker_subschemeι _)⟩⟩, ?_⟩
  rintro ⟨_, hs⟩
  have hp (j : ι) : (D j).FG ∧ ∀ x ∈ (D j).support, ∃ t, (D j).stalk x = Ideal.span {t} := by
    have he := hs {j}
    rw [show (⨆ p : ({j} : Set ι), D p.val) = D j from iSup_unique _,
      Nat.card_unique] at he
    obtain ⟨h, hd⟩ := he
    refine ⟨(smoothIdeal_iff.mpr ⟨h, fun x _ => f.smoothAt x⟩).fg, fun x hx => ?_⟩
    obtain ⟨z, rfl⟩ := (D j).range_subschemeι.ge hx
    have hh := (smooth_iff_forall_smoothAt.mp h z).exists_coord_closed (f.smoothAt _)
    rw [hd, Nat.add_sub_cancel_left, ker_subschemeι] at hh
    obtain ⟨t, -, ht⟩ := hh
    rw [ht, Set.range_unique]
    exact ⟨_, rfl⟩
  apply snc_iff.mpr
  intro x
  let s : Set ι := {j | x ∈ (D j).support}
  let I := ⨆ j : s, D j.val
  have hx : x ∈ I.support := by
    simp only [I, support_iSup, TopologicalSpace.Closeds.mem_iInf]
    exact fun j => j.2
  obtain ⟨z,hz⟩ := I.range_subschemeι.ge hx
  rw [← hz]
  refine SNCAt.of_smooth_stratum (fun j => (hp j).1.fgAt _)
    (fun j => (hp j).2 _ j.2) ?_ (f.smoothAt _)
    (smooth_iff_forall_smoothAt.mp (hs s).1 z) ?_
  · rw [ker_subschemeι, hz]
    exact stalk_iSup ..
  · rw [(hs s).2, hz]
    exact le_rfl

end Hom
end AlgebraicGeometry.Scheme
