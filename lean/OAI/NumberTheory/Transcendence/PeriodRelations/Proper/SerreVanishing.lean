module

public import OAI.NumberTheory.Transcendence.Geo.QC.Projective
public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# A form of Serre vanishing for projective space twists

Also, a relative version for direct images along projective
morphisms. This is in preparation for extending coherent
cohomology finiteness from `Geo.QC` to proper schemes.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Function Filter

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Proper

open ModSh

universe u

/-! ## Serre vanishing -/

namespace Twists

open QC

variable {A ι : Type} [CommRing A] [Finite ι]

open Plane

private lemma pi_vanish (d : ℤ) (k : ℕ) (i : ℤ) (hi : 0 < i) (n : ℕ)
    (hn : 0 ≤ (n : ℤ) + d) :
    Subsingleton (((ModSh.pi fun _ : Fin k => twistModule A ι d).twist
      ((twistLine A ι)^n)).H i) := by
  let T := twistLine A ι
  have hv : Subsingleton (((twistModule A ι d).twist (T^n)).H i) := by
    change Subsingleton (((T^n * T^d).toMod).H i)
    rw [← zpow_natCast, ← zpow_add]
    exact (twist_cohom A ι).vanish ((n : ℤ) + d) i (by omega) (by omega)
  let M (_ : Fin k) := twistModule A ι d
  let N (j) := (M j).twist (T^n)
  have (j : Fin k) : Subsingleton ((N j).H i) := hv
  let p : ((ModSh.pi M).twist (T^n)).Hom (ModSh.pi N) :=
    ModSh.Hom.pi fun j => (ModSh.proj M j).twist (T^n)
  exact ((ModSh.piH N i).injective.comp
    (p.bijective_H (fun _ => bijective_id) i).injective).subsingleton

variable [IsNoetherianRing A]

private lemma step (i : ℤ)
    (ih : 0 < i+1 → ∀ {K : ModSh.{0,0,0} (space A ι).𝒪}, K.FP →
      ∀ᶠ n : ℕ in atTop, Subsingleton ((K.twist ((twistLine A ι)^n)).H (i+1)))
    (hi : 0 < i) {M : ModSh (space A ι).𝒪} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, Subsingleton ((M.twist ((twistLine A ι)^n)).H i) := by
  have := locally_noetherian A ι
  obtain ⟨d, k, K, u, p, exactSeq, hk⟩ := (ample A ι).resolution_step hM
  filter_upwards [ih (by omega) hk, eventually_ge_atTop (-d).toNat] with n hn nd
  let L := (twistLine A ι)^n
  have := pi_vanish (A := A) (ι := ι) d k i hi n (by omega)
  have ex : ModSh.ShortExact (u.twist L) (p.twist L) :=
    ⟨exactSeq.inj, exactSeq.exact, exactSeq.surj⟩
  exact Cx.zero_of_exact_zero (ex.les.right (i := i) rfl) this hn

private lemma vanishing_small (i : ℤ) :
    0 < i → ∀ {M : ModSh.{0,0,0} (space A ι).𝒪}, M.FP →
    ∀ᶠ n : ℕ in atTop, Subsingleton ((M.twist ((twistLine A ι)^n)).H i) := by
  induction i using descend (Nat.card ι : ℤ) with
  | h i hi =>
    intro _ M hM
    exact Eventually.of_forall fun _ => (good_qc (hM.twist _).qc).vanish i hi
  | s i hi => exact step i hi

lemma vanishing_space {M : ModSh (space A ι).𝒪} (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((twistLine A ι)^n)).ab.Acyclic := by
  have : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Set.Ioo 0 (Nat.card ι : ℤ),
      Subsingleton ((M.twist ((twistLine A ι)^n)).H i) :=
    (eventually_all_finite (Set.finite_Ioo ..)).mpr fun _ hi =>
      step _ (vanishing_small _) hi.1 hM
  filter_upwards [this] with n hn
  intro i hi
  rcases lt_or_ge i (Nat.card ι : ℤ) with h|h
  · exact hn i ⟨hi,h⟩
  exact (good_qc (hM.twist _).qc).vanish i h

variable {X : Scheme.{0}} {M : ModSh X.𝒪}

lemma vanishing_closed (j : X ⟶ space A ι) [IsClosedImmersion j] (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((j.lineMap (twistLine A ι))^n)).ab.Acyclic := by
  have := locally_noetherian A ι
  filter_upwards [vanishing_space (hM.pushMod j)] with n hn
  have hj := IsClosedImmersion.isClosedEmbedding j
  have hp := j.map𝒪.isPush_counitMod M
  have hp' : ((j.map𝒪.counitMod M).twist ((twistLine A ι)^n)).IsPush := by
    rw [ModSh.Map.isPush_iff_isClosedEmbedding hj] at hp ⊢
    exact hp
  rw [← map_pow]
  intro i hi
  have := hn i hi
  exact (hp'.bijective_H_closed hj i).surjective.subsingleton

variable {Y : Scheme.{0}} [IsLocallyNoetherian Y]
  (f : X ⟶ Y) (g : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift f g)]

include f

lemma vanishing_affine [IsAffine Y] (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((g.lineMap (PSpace.O1 ι))^n)).ab.Acyclic := by
  let A := Γ(Y, ⊤)
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨⊤, isAffineOpen_top _⟩
  let j : X ⟶ space A ι := prod.lift f g ≫ prod.map Y.isoSpec.hom (𝟙 _)
  have hj : j ≫ prod.snd = g := by rw [show j = _ ≫ _ from rfl, Category.assoc, prod.map_snd,
    Category.comp_id, prod.lift_snd]
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (_ ≫ _))
  rw [← hj, Scheme.Hom.comp_lineMap]
  exact vanishing_closed j hM

lemma vanishing_preimage {U : Y.Opens} (hU : IsAffineOpen U) (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, (M.twist ((g.lineMap (PSpace.O1 ι))^n)).ab.AcyclicOn
      ((TopSite X).yon (f ⁻¹ᵁ U)) := by
  have : IsAffine U := hU
  let j := (f ⁻¹ᵁ U).ι
  have : IsClosedImmersion (prod.lift (f ∣_ U) (j ≫ g)) :=
    MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback (isPullback_morphismRestrict f U).flip g)
      (inferInstanceAs (IsClosedImmersion (prod.lift f g)))
  have bc := j.map𝒪.isBC_unitMod M
  filter_upwards [vanishing_affine (f ∣_ U) (j ≫ g) (bc.fp hM)] with n hn
  apply ((j.map𝒪.unitMod M).twist _).acyclicOn_iff_open j.isOpenEmbedding
    (f ⁻¹ᵁ U).range_ι (fun x =>
      (bc x).bijective (ConcreteCategory.bijective_of_isIso (j.stalkMap x))) |>.mpr
  rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, ← map_pow] at hn
  exact hn

end Twists

/-! ## Twisting to compare to the direct image -/

open QC.Cech

variable {X Y : Scheme.{0}}

lemma cover [CompactSpace X] [X.IsSeparated] :
    ∃ (ι : Type) (_ : Finite ι) (U : ι → X.Opens), (⨆ i, U i) = ⊤ ∧
      ∀ s : Finset ι, s.Nonempty → IsAffineOpen (inter U s) := by
  choose V aff mem _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  refine ⟨t, inferInstance, fun i => V i, top_unique ?_, fun s hs => ?_⟩
  · intro x _
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
  · have : Nonempty {i // i ∈ s} := hs.to_subtype
    rw [inter, Cube.opens_obj, Opposite.unop_op, iInf_subtype']
    exact IsAffineOpen.iInf fun _ => aff _

lemma vanish_big [CompactSpace X] [X.IsSeparated] {M : ModSh X.𝒪} (h : M.QC) :
    ∃ b : ℤ, ∀ i > b, Subsingleton (M.H i) := by
  obtain ⟨ι,_,U,hU,aff⟩ := cover (X := X)
  have : Good U M.ab := ⟨hU, fun s hs => h.acyclicOn (aff s hs)⟩
  exact ⟨_,fun i hi => this.vanish i hi.le⟩

variable {M : ModSh X.𝒪} {f : X ⟶ Y}

lemma inter_preimage {ι : Type} (U : ι → Y.Opens) (s : Finset ι) :
    inter (fun i => f ⁻¹ᵁ U i) s = f ⁻¹ᵁ (inter U s) := by
  ext x
  change x ∈ inter (fun i => f ⁻¹ᵁ U i) s ↔ f x ∈ inter U s
  rw [mem_inter, mem_inter]
  rfl

lemma via_cech {N : ModSh Y.𝒪} {u : ModSh.Map f.map𝒪 N M} (hu : u.IsPush)
    {ι : Type} [Finite ι] {U : ι → Y.Opens}
    (hN : Good U N.ab) (hM : Good (fun i => f ⁻¹ᵁ U i) M.ab)
    (i : ℤ) : Bijective (u.H i) := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  have h : Over U (fun i => f ⁻¹ᵁ U i) u.arrow.base := fun _ => le_rfl
  apply ((hN.equiv i).bijective.of_comp_iff _).mp
  have e : u.H i ∘ hN.equiv i = hM.equiv i ∘ (QC.Cech.map u.arrow h).H i :=
    funext fun x => hN.equiv_nat hM u.arrow h x
  rw [e]
  suffices (QC.Cech.map u.arrow h).Qiso from (hM.equiv i).bijective.comp (this i)
  have aux (V : Y.Opens) (W : X.Opens) (e : W = f ⁻¹ᵁ V) :
      Bijective (u.arrow.onSection (u.arrow.base.pieceLE
        (show W ≤ u.arrow.base.invOpen V from e.le))) := by
    subst e
    exact hu.bijective_app V
  have b (s : Finset ι) : Bijective (secMap u.arrow h s) :=
    aux _ _ (inter_preimage U s)
  exact Cell.qiso_cohNat _ fun _ =>
    Cx.Hom.qiso_of_bijective _ fun _ =>
      ⟨Cx.single.map_f_injective _ _ _ (b _).injective,
       Cx.single.map_f_surjective _ _ _ (b _).surjective⟩

lemma compare_direct [CompactSpace Y] [Y.IsSeparated] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProjective f]
    {ι : Type} [Finite ι] (g : X ⟶ PSpace ι) [IsClosedImmersion (prod.lift f g)]
    (hM : M.FP) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℤ, Bijective
      ((f.map𝒪.counitMod (M.twist (g.lineMap (PSpace.O1 ι) ^ n))).H i) := by
  obtain ⟨J,_,U,hU,aff⟩ := cover (X := Y)
  have hr := (eventually_all_finite (Set.toFinite {s : Finset J | s.Nonempty})).mpr
    fun s hs => Twists.vanishing_preimage f g (aff s hs) hM
  have := IsProjective.isProper f
  filter_upwards [hr] with n hn
  apply via_cech (U := U) (f.map𝒪.isPush_counitMod _)
  · exact ⟨hU, fun s hs =>
      (ModSh.QC.acyclicOn
        ((f.map𝒪.isPush_counitMod _).qc (hM.twist _).qc)) (aff s hs)⟩
  refine ⟨by rw [← Scheme.Hom.preimage_iSup, hU]; rfl, fun s hs => ?_⟩
  rw [chart, inter_preimage]
  exact hn s hs

/-! ## Coherence of projective pushforward in degree zero -/

namespace Push

private abbrev piece (U : X.Opens) :=
  (TopSite.map U.ι.cts).pieceOpen (U := U) (fun x => x.property)

private lemma slice (U : X.Opens) : (piece U).IsSlice :=
  (TopSite.map U.ι.cts).isSlice_pieceOpen _ U.ι.isOpenEmbedding U.range_ι.ge

private def sectionRing (U : X.Opens) :
    X.𝒪.Sec U ≃+* (U : Scheme).𝒪.Sections :=
  RingEquiv.ofBijective (U.ι.map𝒪.over (piece U).hom)
    ((slice U).bijective_actHom U.ι.map𝒪.good fun x _ =>
      ConcreteCategory.bijective_of_isIso (U.ι.stalkMap x))

private lemma sectionRing_sq (U : Y.Opens) :
    (sectionRing (f ⁻¹ᵁ U)).toRingHom.comp (f.map𝒪.app U) =
      (f ∣_ U).map𝒪.sections.comp (sectionRing U).toRingHom := by
  let V := f ⁻¹ᵁ U
  let pull (v : (V : Scheme) ⟶ Y) (hv : ∀ x, v x ∈ U) :=
    v.map𝒪.over ((TopSite.map v.cts).pieceOpen (U := U) hv).hom
  have congr {v w} (e : v = w) (hv hw) : pull v hv = pull w hw := by cases e; rfl
  calc
    _ = pull (V.ι ≫ f) (fun x => x.property) := by
      dsimp only [pull]; rw [Scheme.Hom.map𝒪_comp]; rfl
    _ = pull ((f ∣_ U) ≫ U.ι) (fun x => ((f ∣_ U) x).property) :=
      congr (morphismRestrict_ι f U).symm _ _
    _ = _ := by
      dsimp only [pull]; rw [Scheme.Hom.map𝒪_comp]; rfl

variable {N : ModSh Y.𝒪} {u : ModSh.Map f.map𝒪 N M}

private lemma liftFinite {A R S M N : Type*}
    [CommRing A] [CommRing R] [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module R N]
    {φ : R →+* S} (g : N →ₛₗ[φ] M) (h : Bijective g)
    (α : A →+* R) {β : A →+* S} (e : φ.comp α = β)
    (m : letI := Module.compHom M β; Module.Finite A M) : Module.Finite R N := by
  subst β
  let := α.toAlgebra
  let := Module.compHom N α
  let := Module.compHom M (φ.comp α)
  have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
  let v : N →ₗ[A] M := ⟨g.toAddMonoidHom, fun a _ => g.map_smulₛₗ (α a) _⟩
  have : Module.Finite A N := Module.Finite.equiv (LinearEquiv.ofBijective v h).symm
  exact Module.Finite.of_restrictScalars_finite A _ _

private lemma finite_sec [IsProjective f] [IsLocallyNoetherian Y]
    (hM : M.FP) (h : u.IsPush) {U : Y.Opens} (hU : IsAffineOpen U) :
    Module.Finite (Y.𝒪.Sec U) (N.Sec U) := by
  let A := Γ(Y,U)
  let e : (U : Scheme) ⟶ Sp A := hU.isoSpec.hom
  have : IsIso e := inferInstanceAs (IsIso hU.isoSpec.hom)
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨U,hU⟩
  have : IsProjective (f ∣_ U) :=
    IsProjective.of_isPullback (isPullback_morphismRestrict f U).flip inferInstance
  let V := f ⁻¹ᵁ U
  let w := V.ι.map𝒪.unitMod M
  have bc := V.ι.map𝒪.isBC_unitMod M
  have fin := QC.FiniteFor.sections (QC.finite_projective ((f ∣_ U) ≫ e)) (bc.fp hM)
  have bw : Bijective (w.over (piece V).hom) :=
    (slice V).bijective_actHom w.good fun x _ =>
      (bc x).bijective (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap x))
  have : RingHomCompTriple (f.map𝒪.app U) (V.ι.map𝒪.over (piece V).hom)
      ((sectionRing V).toRingHom.comp (f.map𝒪.app U)) := ⟨rfl⟩
  let g := @LinearMap.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ this
    (w.over (piece V).hom) (u.app U)
  refine liftFinite g (bw.comp (h.bijective_app U))
    ((sectionRing U).symm.toRingHom.comp e.spSections) ?_ fin
  change ((sectionRing _).toRingHom.comp _).comp _ = _
  rw [sectionRing_sq, Scheme.Hom.comp_spSections]
  exact RingHom.ext fun a => congrArg (f ∣_ U).map𝒪.sections
    ((sectionRing U).apply_symm_apply (e.spSections a))

theorem coherent [IsLocallyNoetherian Y] [IsProjective f]
    (hM : M.FP) (h : u.IsPush) : N.FP := by
  have := IsProjective.isProper f
  have hN := h.qc hM.qc
  exact fp_iff_qc_ft.mpr ⟨hN,hN.ft_iff.mpr fun _ hU => finite_sec hM h hU⟩

end Push

end OAI.NumberTheory.Transcendence.PeriodRelations.Proper
