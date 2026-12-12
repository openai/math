module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Shared.Serre
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

/-!
# Residue degree and generic finite flatness

Background for comparing degrees after cutting. No characteristic assumption.
* `residueDegree` API
* finrank at the generic point
* miracle flatness for locally quasi-finite maps between smooth varieties
* finite flat over an open, of rank the generic degree
-/

public section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y Z : Scheme.{u}} {k : Type u} [Field k]
  {x : X}

section Residue

lemma residueDegree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  unfold residueDegree
  rw [residueFieldMap_comp]
  let φ := g.residueFieldMap (f x)
  let ψ := f.residueFieldMap x
  let K := Z.residueField (g (f x))
  let L := Y.residueField (f x)
  let M := X.residueField x
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  let := (φ ≫ ψ).hom.toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq' rfl
  exact (Module.finrank_mul_finrank K L M).symm

lemma residueDegree_of_preimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    f.residueDegree x = 1 := by
  let K := Y.residueField (f x)
  let L := X.residueField x
  let := (f.mapRes x).toAlgebra
  let e : K ≃ₗ[K] L := LinearEquiv.ofBijective (Algebra.linearMap K L) (f.bijective_mapRes x)
  change Module.finrank K L = _
  rw [← e.finrank_eq]
  exact CommSemiring.finrank_self _

lemma residueDegree_square {X' Y' : Scheme.{u}} (i : X' ⟶ X) (j : Y' ⟶ Y)
    (f' : X' ⟶ Y') (f : X ⟶ Y) (h : i ≫ f = f' ≫ j)
    [IsPreimmersion i] [IsPreimmersion j] (x : X') :
    f'.residueDegree x = f.residueDegree (i x) := by
  have e := residueDegree_comp i f x
  rw [h, residueDegree_comp, residueDegree_of_preimmersion i,
    residueDegree_of_preimmersion j, one_mul, mul_one] at e
  exact e

lemma residueDegree_zero_of_height_lt (f : X ⟶ Y) (g : Y ⟶ Sp k)
    [LocallyOfFiniteType g] [LocallyOfFiniteType f]
    (h : Order.height (f x) < Order.height x) :
    f.residueDegree x = 0 := by
  by_contra hn
  let := (f.mapRes x).toAlgebra
  have : Module.Finite (Y.residueField (f x)) (X.residueField x) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hn)
  have ht : (f.mapRes x).trdegENat = 0 :=
    show (Algebra.trdeg (Y.residueField (f x)) (X.residueField x)).toENat = 0 by
      rw [trdeg_eq_zero, map_zero]
  exact h.ne (by simpa only [ht, add_zero] using g.height_add f x)

end Residue

section GenericPoint

private lemma lift_flat_mono (g : Z ⟶ Y) [Flat g] [Mono g] [QuasiCompact g]
    (f : X ⟶ Y) (h : ∀ x, ∃ z, g z = f x) :
    ∃ l, l ≫ g = f := by
  have : Surjective (pullback.fst f g) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨z,hz⟩ := h x
    obtain ⟨w, he, -⟩ := exists_preimage_of_isPullback (IsPullback.of_hasPullback f g) x z hz.symm
    exact ⟨w, he⟩
  have := Flat.isIso_of_surjective_of_mono (pullback.fst f g)
  exact ⟨inv (pullback.fst f g) ≫ pullback.snd f g,
    by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- When the set-theoretic fiber consists of a single point `x` where the
local ring is a field, the scheme-theoretic fiber is Spec of the residue field. -/
lemma pullback_residueField (f : X ⟶ Y)
    (field : IsField (X.Os x)) (uniq : ∀ z, f z = f x → z = x) :
    IsPullback (X.fromSpecResidueField x) (Spec.map (f.residueFieldMap x))
      f (Y.fromSpecResidueField (f x)) := by
  have w := f.SpecMap_residueFieldMap_fromSpecResidueField x
  refine .mk' w.symm (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b e
  have : Flat (X.fromSpecResidueField x) :=
    Flat.of_stalkMap _ fun y => RingHom.Flat.of_isField
      (show IsField (X.Os _) by rwa [fromSpecResidueField_apply]) _
  have hx (t : T) : a t = x := uniq _ (by rw [← comp_apply, e, comp_apply, fromSpecResidueField_apply])
  obtain ⟨l, hl⟩ := lift_flat_mono (X.fromSpecResidueField x) a (fun t =>
    ⟨default, (fromSpecResidueField_apply ..).trans (hx t).symm⟩)
  refine ⟨l, hl, (cancel_mono (Y.fromSpecResidueField (f x))).mp ?_⟩
  rw [Category.assoc, w, ← Category.assoc, hl, e]

lemma finrank_spec_residueFieldMap (f : X ⟶ Y)
    [hf : IsFinite (Spec.map (f.residueFieldMap x))]
    (p : Spec (Y.residueField (f x))) :
    (Spec.map (f.residueFieldMap x)).finrank p = f.residueDegree x := by
  let K := Y.residueField (f x)
  let L := X.residueField x
  let := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite K L := (IsFinite.SpecMap_iff _).mp hf
  refine (finrank_SpecMap_algebraMap K L p).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  rfl

lemma finrank_generic (f : X ⟶ Y) [IsFinite f] [Flat f]
    (field : IsField (X.Os x)) (uniq : ∀ z, f z = f x → z = x) :
    f.finrank (f x) = f.residueDegree x := by
  have sq := f.pullback_residueField field uniq
  have := MorphismProperty.of_isPullback (P := @IsFinite) sq inferInstance
  have e := finrank_of_isPullback _ _ _ _ sq default
  rw [finrank_spec_residueFieldMap, fromSpecResidueField_apply] at e
  exact e.symm

end GenericPoint

section Miracle

-- Following Modularity/LLC/Surface/Flat (including this private lemma from there)
open IsLocalRing in
private lemma miracle_fiber {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    (g : A →+* B) (q : g.QuasiFinite) :
    ringKrullDim (B ⧸ Ideal.map g (maximalIdeal A)) ≤ 0 := by
  let := g.toAlgebra
  have : Algebra.QuasiFinite A B := q
  let K := ResidueField A
  have : Module.Finite K (TensorProduct A K B) := Module.Finite.of_quasiFinite
  have := IsArtinianRing.of_finite K (TensorProduct A K B)
  change ringKrullDim (B ⧸ Ideal.map (algebraMap A B) _) ≤ _
  rw [ringKrullDim_eq_of_ringEquiv
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal A)).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B K).toRingEquiv)]
  simpa using Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (TensorProduct A K B))

/-- Miracle flatness for locally quasi-finite maps of smooth varieties. -/
lemma flat_of_smooth_lqf (f : X ⟶ Y) [LocallyQuasiFinite f]
    (p : X ⟶ Sp k) (q : Y ⟶ Sp k) [Smooth p] [Smooth q]
    (h : ∀ x, q.rdim (f x) ≤ p.rdim x) :
    Flat f := by
  apply Flat.of_stalkMap
  intro x
  have := (p.smoothAt x).isRegularLocalRing
  have := (q.smoothAt (f x)).isRegularLocalRing
  apply (Shared.CohenMacaulay.of_regular _).miracle (f.mapOs x)
  refine (add_le_add le_rfl (miracle_fiber _ (f.quasiFiniteAt x))).trans ?_
  have dim {Z : Scheme.{u}} (z : Z) :
      ringKrullDim (Z.Os z) = (Order.coheight z : WithBot ℕ∞) := ringKrullDim_stalk_eq_coheight z
  rw [add_zero, dim, dim, WithBot.coe_le_coe]
  have hh := Order.height_le_height_apply_of_strictMono _
    f.strictMono_of_locallyQuasiFinite x
  rw [← ENat.add_le_add_iff_left (p.height_lt_top x).ne]
  refine (add_le_add hh le_rfl).trans ?_
  rw [← p.rdim_eq, ← q.rdim_eq]
  exact_mod_cast h x

end Miracle

lemma lqf_iff_all (f : X ⟶ Y) [LocallyOfFiniteType f] :
    LocallyQuasiFinite f ↔ ∀ x, f.QuasiFiniteAt x := by
  refine ⟨fun _ => f.quasiFiniteAt, fun h => ?_⟩
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  intro y
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, rfl : f x = y⟩
  rw [← (f.fiberHomeo (f x)).symm.isOpen_image, Set.image_singleton]
  exact quasiFiniteAt_iff_isOpen_singleton_asFiber.mp (h x)

lemma qf_of_unique (f : X ⟶ Y) [LocallyOfFiniteType f]
    (uniq : ∀ z, f z = f x → z = x) : f.QuasiFiniteAt x := by
  have : Subsingleton (f ⁻¹' {f x}) := ⟨fun z w =>
    Subtype.ext ((uniq z z.property).trans (uniq w w.property).symm)⟩
  rw [quasiFiniteAt_iff_isOpen_singleton_asFiber, ← (f.fiberHomeo (f x)).isOpen_image]
  exact isOpen_discrete _

/-- Finite-flat neighborhood of a point with singleton fiber and suitable
smoothness assumptions. -/
lemma finiteFlat_open (f : X ⟶ Y) [IsProper f]
    (uniq : ∀ z, f z = f x → z = x)
    {p : X ⟶ Sp k} {q : Y ⟶ Sp k}
    (hp : p.SmoothAt x) (hq : q.SmoothAt (f x))
    (hd : q.rdim (f x) ≤ p.rdim x) :
    ∃ U : Y.Opens, f x ∈ U ∧ (∀ z, f z ∈ U → p.SmoothAt z) ∧
      IsFinite (f ∣_ U) ∧ Flat (f ∣_ U) := by
  obtain ⟨V,hv,hv',hx⟩ := mem_nhds_iff.mp
    ((hp.eventually.and hp.eventually_rdim).and
      (f.isOpen_quasiFiniteAt.eventually_mem (f.qf_of_unique uniq)))
  obtain ⟨W,hw,hw',hy⟩ := mem_nhds_iff.mp (hq.eventually.and hq.eventually_rdim)
  let U : Y.Opens := ⟨W \ (f '' Vᶜ), hw'.sdiff (f.isClosedMap _ hv'.isClosed_compl)⟩
  let T := f ⁻¹ᵁ U
  have htv (z : T) : (z:X) ∈ V :=
    by_contra fun hn => z.property.2 ⟨_, hn, rfl⟩
  have lq : LocallyQuasiFinite (f ∣_ U) := by
    refine (lqf_iff_all _).mpr fun z => ?_
    rw [← quasiFiniteAt_comp_iff (g := U.ι), morphismRestrict_ι,
      quasiFiniteAt_comp_iff_of_isOpenImmersion]
    exact (hv (htv z)).2
  have hps (z : T) : p.SmoothAt (T.ι z) := (hv (htv z)).1.1
  have hqs (z : U) : q.SmoothAt (U.ι z) := (hw z.property.1).1
  refine ⟨U, ⟨hy, ?_⟩, fun z hz => hps ⟨z, hz⟩,
    IsFinite.of_isProper_of_locallyQuasiFinite _, ?_⟩
  · rintro ⟨z, hn, hz⟩
    exact hn (by rwa [uniq z hz])
  have : Smooth (T.ι ≫ p) := smooth_iff_forall_smoothAt.mpr
    fun z => (T.ι.smoothAt z).comp (hps z)
  have : Smooth (U.ι ≫ q) := smooth_iff_forall_smoothAt.mpr
    fun z => (U.ι.smoothAt z).comp (hqs z)
  refine flat_of_smooth_lqf _ (T.ι ≫ p) (U.ι ≫ q) (fun z => ?_)
  let y := (f ∣_ U) z
  rw [(T.ι.smoothAt z).rdim_comp (hps z),
      (U.ι.smoothAt y).rdim_comp (hqs y),
      T.ι.rdim_of_etale, U.ι.rdim_of_etale, zero_add, zero_add]
  exact ((hw y.property.1).2.le.trans hd).trans (hv (htv z)).1.2.ge

/-- The morphism is finite flat of rank n over U (pullback formulation). -/
@[expose] def FiniteFlatOn (f : X ⟶ Y) (U : Y.Opens) (n : ℕ) : Prop :=
  ∀ ⦃Z T : Scheme.{u}⦄ {i : Z ⟶ X} {g : Z ⟶ T} {j : T ⟶ Y},
    IsPullback i g f j → (∀ t, j t ∈ U) →
      IsFinite g ∧ Flat g ∧ ∀ t, g.finrank t = n

lemma finiteFlatOn_of_restrict (f : X ⟶ Y) (U : Y.Opens)
    [IsFinite (f ∣_ U)] [Flat (f ∣_ U)] {n : ℕ}
    (h : ∀ y, (f ∣_ U).finrank y = n) :
    f.FiniteFlatOn U n := by
  intro Z T i g j sq hj
  let t := IsOpenImmersion.lift U.ι j (by
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨_,hj z⟩,rfl⟩)
  have ht : t ≫ U.ι = j := IsOpenImmersion.lift_fac ..
  let pb := (isPullback_morphismRestrict f U).flip
  let u := pb.lift i (g ≫ t) (by rw [Category.assoc, ht]; exact sq.w)
  have sq' : IsPullback u g (f ∣_ U) t :=
    .of_right (by rw [show u ≫ _ = i from pb.lift_fst .., ht]; exact sq)
      (pb.lift_snd ..) pb
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) sq' inferInstance,
    MorphismProperty.of_isPullback (P := @Flat) sq' inferInstance,
    fun z => (finrank_of_isPullback _ _ _ _ sq' z).trans (h _)⟩

/-- Generic finite flatness (and source smooth on this preimage). -/
lemma genericFiniteFlat [PerfectField k] (f : X ⟶ Y) [IsProper f]
    [IsIntegral X] [IsIntegral Y] (q : Y ⟶ Sp k) [LocallyOfFiniteType q]
    (hx : IsMax x) (hy : IsMax (f x))
    (eq : Order.height (f x) = Order.height x) :
    0 < f.residueDegree x ∧
      ∃ U : Y.Opens, f x ∈ U ∧
        (∀ z, f z ∈ U → (f ≫ q).SmoothAt z) ∧
        f.FiniteFlatOn U (f.residueDegree x) := by
  have uniq (z) (hz : f z = f x) : z = x := by
    have le : z ≤ x := by
      have top (w : X) : w ≤ genericPoint X := genericPoint_specializes w
      exact (top z).trans (hx (top x))
    by_contra ne
    have h := q.height_apply_le f z
    rw [hz, eq] at h
    have hn := (Order.height_add_one_le
      (lt_of_le_not_ge le fun ge => ne (Specializes.antisymm ge le).eq)).trans h
    exact ((ENat.add_one_le_iff ((f ≫ q).height_lt_top z).ne).mp hn).false
  have sm := (f ≫ q).smoothAt_of_isMax hx
  have sm' := q.smoothAt_of_isMax hy
  have dim : q.rdim (f x) ≤ (f ≫ q).rdim x := by
    rw [← Nat.cast_le (α := ℕ∞), sm.rdim_eq_of_isMax hx, sm'.rdim_eq_of_isMax hy, eq]
  obtain ⟨U, hu, hsm, _, _⟩ := f.finiteFlat_open uniq sm sm' dim
  have := LocallyOfFiniteType.isLocallyNoetherian q
  let n := (f ∣_ U).finrank ((f ∣_ U) ⟨x, hu⟩)
  have pos : 1 ≤ n := (f ∣_ U).one_le_finrank_map ⟨x, hu⟩
  have : Nonempty (U : Scheme) := ⟨⟨_,hu⟩⟩
  have : IrreducibleSpace (U : Scheme) := by infer_instance
  have ff : f.FiniteFlatOn U n :=
    finiteFlatOn_of_restrict _ _ (fun _ =>
      (f ∣_ U).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _)
  have := sm.isDomain
  obtain ⟨hf, _, hr⟩ := ff (f.pullback_residueField (isField_os_of_isMax hx) uniq)
    (fun _ => by rwa [fromSpecResidueField_apply])
  have e := hr default
  rw [finrank_spec_residueFieldMap] at e
  rw [e]
  exact ⟨pos, U, hu, hsm, ff⟩

end AlgebraicGeometry.Scheme.Hom
