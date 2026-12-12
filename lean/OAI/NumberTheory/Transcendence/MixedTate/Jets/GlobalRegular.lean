module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.GlobalField
public import OAI.NumberTheory.Transcendence.Geo.RET.Spec
public import OAI.NumberTheory.Transcendence.Geo.An.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.Geo.An.ImageDensity
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Data.Finsupp.Encodable

/-!
# Algebraization via pointwise transcendence degree and normalization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets
open AlgebraicGeometry Analytic Exponential.Siegel
open CategoryTheory Function Filter Topology
open scoped Matrix.Norms.Elementwise

local notation "k" => (qbar : Type)
local notation "IF" => IntermediateField k ℂ
namespace Global
variable {X Y Z : Var}


scoped instance kCountable : Countable k := Cardinal.mk_le_aleph0_iff.mp
  ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ k).trans (by simp))

private lemma count_spec (R : CommRingCat.{0}) (f : Spec R ⟶ Sp k)
    [LocallyOfFiniteType f] : Countable (Spec R) := by
  let p : CommRingCat.of k ⟶ R := Spec.preimage f
  let : Algebra k R := p.hom.toAlgebra
  have : Algebra.FiniteType k R := HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType) (φ := p) |>.mp (by simpa [p] using
      (inferInstance : LocallyOfFiniteType f))
  obtain ⟨ι,_,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp this
  have : Countable (MvPolynomial ι k) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have : Countable R := hg.countable
  have := Algebra.FiniteType.isNoetherianRing k R
  have : Countable (Ideal R) :=
    (show Function.Surjective (fun s : Finset R => Ideal.span (s : Set R)) from
      fun I => IsNoetherian.noetherian I).countable
  exact (show Function.Injective (PrimeSpectrum.asIdeal (R := R)) from
    fun _ _ => PrimeSpectrum.ext).countable

lemma count_var (X : Var) : Countable X.X := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  let U := X.X.affineCover.finiteSubcover
  have hc (i) : Countable (U.X i) := @count_spec _ (U.f i ≫ X.π)
    (inferInstanceAs (LocallyOfFiniteType (U.f i ≫ X.π)))
  refine (show Function.Surjective (fun p : Σ i, (U.X i) => U.f p.1 p.2)
    from ?_).countable
  intro x
  obtain ⟨z,h⟩ := U.covers x
  exact ⟨⟨_,z⟩,h⟩

variable {M : Type} [TopologicalSpace M] [Plots M] [CManifold M]

lemma exists_patch (x : M) (s : Set M) (hs : s ∈ 𝓝 x) :
    ∃ p ∈ 𝓝 x, p ⊆ s ∧ IsCompact p ∧ _root_.IsPreconnected p := by
  obtain ⟨e,he⟩ := hasDim_cdim x
  have ew := e.symm.holIsoAt (e.map_source he)
  have el : e.symm (e x) = x := e.left_inv he
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (ew.holAt.continuousAt.preimage_mem_nhds (show s ∈ 𝓝 (e.symm (e x)) by rwa [el]))
    (e.open_target.mem_nhds (e.map_source he)))
  let b := Metric.closedBall (e x) (r/2)
  have h' : b ⊆ _ := (Metric.closedBall_subset_ball (half_lt_self hr)).trans h
  have hc : ContinuousOn e.symm b := e.symm.continuousOn.mono (fun _ hy => (h' hy).2)
  refine ⟨e.symm '' b, ?_, Set.image_subset_iff.mpr (fun _ hy => (h' hy).1),
    (isCompact_closedBall ..).image_of_continuousOn hc,
    (convex_closedBall ..).isPreconnected.image _ hc⟩
  rw [← congrArg nhds el, ← ew.map_nhds_eq]
  exact image_mem_map (Metric.closedBall_mem_nhds _ (half_pos hr))

lemma locCompact (M : Type) [TopologicalSpace M] [Plots M] [CManifold M] :
    LocallyCompactSpace M :=
  ⟨fun x s hs => let ⟨p,h,h',hc,_⟩ := exists_patch x s hs; ⟨p,h,h',hc⟩⟩

lemma generic_support [T2Space M] [ConnectedSpace M] {f : M → pts X} (hf : ∀ x, HolAt f x) :
    ∃ x, ∀ y, (f y).1.support ≤ (f x).1.support := by
  have := locCompact M
  have := count_var X
  let p (z : X.X) : Set M := {x | (f x).1.support ∉ closure {z}}
  have d : Dense (⋂ z : {z // (p z).Nonempty}, p z.val) := by
    have h (x) : HolAt (fun y => (f y).1) x := regAt_subtype_val.comp (hf x)
    apply dense_iInter_of_isOpen
    · intro z
      exact isClosed_closure.isOpen_compl.preimage
        (Scheme.pt.continuous_support.comp (continuous_iff_continuousAt.mpr fun x =>
          (h x).continuousAt))
    · exact fun z => Scheme.pt.dense_hol_preimage h isClosed_closure.isOpen_compl z.property
  obtain ⟨x,hx⟩ := d.nonempty
  refine ⟨x, fun y => ?_⟩
  rw [Scheme.le_iff_specializes, specializes_iff_mem_closure]
  by_contra hn
  exact Set.mem_iInter.mp hx ⟨_, y, hn⟩ (subset_closure rfl)

lemma allVar (X : Var) {P : X.X → Prop}
    (ho : IsOpen {x | P x}) (h : ∀ x : pts X, P x.1.support) : ∀ x, P x := by
  intro x
  by_contra hn
  obtain ⟨z,hz⟩ := X.π.exists_geom_of_locallyClosed kemb ⟨x,hn⟩
    ho.isClosed_compl.isLocallyClosed
  exact hz (h z)

open Limits in
lemma iso_var [Smooth X.π] [Smooth Y.π] (f : X ⟶ Y)
    (hb : Bijective (f.pt : pts X → _)) (ho : ∀ x : pts X, HolIsoAt f.pt x) :
    IsIso f := by
  have : Etale f.hom := Scheme.Hom.etale_iff_forall_etaleAt.mpr <|
    allVar X (isOpen_iff_mem_nhds.mpr fun _ => Scheme.Hom.EtaleAt.eventually)
      (fun x => (f.hom.etaleAt_iff_holIsoAt f.over (X.π.smoothAt _) (Y.π.smoothAt _)).mpr (ho x))
  have : AlgebraicGeometry.Surjective f.hom := ⟨by
    apply allVar Y f.hom.isOpenMap.isOpen_range
    intro y; obtain ⟨x,rfl⟩ := hb.2 y
    exact ⟨x.1.support, (Scheme.pt.support_pt ..).symm⟩⟩
  let a := pullback.fst f.hom f.hom
  let b := pullback.snd f.hom f.hom
  have ab : b ≫ X.π = a ≫ X.π := by
    rw [← f.over]; exact (pullback.condition_assoc _).symm
  have := Smooth.isReduced (a ≫ X.π)
  have w : a = b := Scheme.Hom.ext_geom _ ab.symm (a ≫ X.π) kemb (fun z => by
    let x : pts X := a.an rfl z
    let y : pts X := b.an ab z
    refine congrArg Subtype.val (hb.1 (a₁ := x) (a₂ := y) (Subtype.ext ?_))
    change f.hom.pt (a.pt _) = f.hom.pt (b.pt _)
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, show a ≫ f.hom = b ≫ f.hom from pullback.condition])
  have : Mono f.hom := ⟨fun g h e => by
    calc
      g = pullback.lift g h e ≫ a := (pullback.lift_fst ..).symm
      _ = pullback.lift g h e ≫ b := by rw [w]
      _ = h := pullback.lift_snd ..⟩
  have := Flat.isIso_of_surjective_of_mono f.hom
  exact SFT.isIso_of_hom f

lemma same_dim [PreconnectedSpace M] (x y : M) : cdim x = cdim y :=
  ((IsLocallyConstant.iff_eventually_eq _).mpr cdim_eventually).apply_eq_of_preconnectedSpace x y

theorem factor [NormalizeImage] [T2Space M] [ConnectedSpace M] [Smooth X.π]
    (f : M → pts X) (hf : ∀ m, HolImmersionAt f m)
    (hp : ∀ K : Set (pts X), IsCompact K →
      ∃ L : Set M, IsCompact L ∧ ∀ m, f m ∈ K →
        ∃ α : M → M, Continuous α ∧ f ∘ α = f ∧ α m ∈ L)
    (hd : ∀ m, Order.height (f m).1.support ≤ cdim m) :
    ∃ (Y : Var) (p : Y ⟶ X) (g : M → pts Y),
      IsIntegral Y.X ∧ Smooth Y.π ∧ (∀ m : M, topologicalKrullDim Y.X = cdim m) ∧
      IsFinite p.hom ∧ p.pt ∘ g = f ∧ Function.Surjective g ∧
      (∀ m, HolIsoAt g m) ∧ (∀ α : M → M, Continuous α → f ∘ α = f → g ∘ α = g) := by
  obtain ⟨m,h⟩ := generic_support fun t => (hf t).holAt
  obtain ⟨Y,p,g,i,s,d,q⟩ := NormalizeImage.factor
    (fun t => hasDim_iff.mpr (same_dim t m)) f hf hp ⟨_,hd m,h⟩
  exact ⟨Y,p,g,i,s,fun t => by rw [d,same_dim t m],q⟩

lemma holPt (p : X ⟶ Y) (x : pts X) : HolAt p.pt x := p.hom.regAt_an p.over x

lemma height_le [Smooth X.π] (x : pts X) : Order.height x.1.support ≤ cdim x := by
  change _ ≤ (cdim (show X.π.An kemb from x) : ℕ∞)
  rw [X.π.cdim_an, X.π.rdim_eq]
  exact le_self_add

theorem regular_of_height [NormalizeImage] [Smooth X.π] [Smooth Y.π]
    [ConnectedSpace (pts X)] (f : pts X → pts Y) (hf : ∀ x, HolAt f x)
    (hd : ∀ x, Order.height (SFT.pairPt x (f x)).1.support ≤ cdim x) :
    ∃ p : X ⟶ Y, p.pt = f := by
  have : Smooth (X.prod Y).π := by
    change Smooth (Limits.pullback.fst X.π Y.π ≫ X.π)
    infer_instance
  let j := fun x => SFT.pairPt x (f x)
  let a := X.fst Y
  let b := X.snd Y
  have ja : a.pt ∘ j = id := funext fun x => SFT.fst_pairPt ..
  have jb : b.pt ∘ j = f := funext fun x => SFT.snd_pairPt ..
  have hi (x) : HolImmersionAt j x := by
    refine .of_comp (holPt a _) ?_ (by rw [ja]; exact .id)
    apply ((SFT.prod_pb X Y).regAt_anPair_iff a.over).mpr
    change HolAt (a.pt ∘ j) x ∧ HolAt (b.pt ∘ j) x
    rw [ja,jb]
    exact ⟨regAt_id,hf x⟩
  obtain ⟨Z,p,g,_,s,_,_,pg,hg,ig,_⟩ := factor j hi
    (fun K h => ⟨a.pt '' K, h.image (SFT.Hom.continuous_pt ..),
      fun x hx => ⟨id,continuous_id,rfl,_,hx,congrFun ja x⟩⟩) hd
  have gx : (p ≫ a).pt ∘ g = id := by
    ext x : 1; simp only [Function.comp_apply, SFT.pt_comp]
    exact congrFun (show a.pt ∘ (p.pt ∘ g) = id by rw [pg,ja]) x
  have : IsIso (p ≫ a) := by
    refine iso_var _ (bijective_iff_has_inverse.mpr
      ⟨g, (fun z => by
        obtain ⟨x,rfl⟩ := hg z
        exact congrArg g (congrFun gx x)), congrFun gx⟩) ?_
    intro z
    obtain ⟨x,rfl⟩ := hg z
    exact (ig x).comp_iff.mp (by rw [gx]; exact .id)
  refine ⟨inv (p ≫ a) ≫ p ≫ b, ?_⟩
  rw [← jb, ← pg]
  funext x
  simp only [SFT.pt_comp, Function.comp_apply]
  rw [show (inv (p ≫ a)).pt x = g x from (SFT.Hom.pt_bijective (p ≫ a)).1 (by
    rw [← SFT.pt_comp, IsIso.inv_hom_id]
    exact (congrFun gx x).symm)]

theorem regular [NormalizeImage] [Smooth X.π] [Smooth Y.π]
    [ConnectedSpace (pts X)] (f : pts X → pts Y) (hf : ∀ x, HolAt f x)
    (hd : ∀ x, vf (f x) ≤ vf x) :
    ∃ p : X ⟶ Y, p.pt = f :=
  regular_of_height f hf fun x => (height_le_of_vf_le (vf_pair_le le_rfl (hd x))).trans (height_le x)

section Project
open AlgebraicGeometry.PSpace

variable {ι : Type} [Finite ι]
abbrev PVar (ι : Type) [Finite ι] : Var := PSpace.rel ι _

-- As Geo/Resolution/Main, smooth by affine cover
open CategoryTheory.Limits in
lemma smoothP : Smooth (PVar ι).π := by
  change Smooth (prod.fst : Sp k ⨯ PSpace ι ⟶ _)
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart (Sp k) x
  rw [← PSpace.opensRange_ofAffine] at hi
  obtain ⟨y,rfl⟩ := hi
  apply Scheme.Hom.SmoothAt.of_open
  rw [PSpace.ofAffine_fst]
  exact Scheme.Hom.smoothAt _ _

def cp : pts (PVar ι) ≃ₜ CP ι := Scheme.anFstHomeomorph (PSpace ι) kemb

lemma cp_rel (x : pts (PVar ι)) : cp x = relPt x := rfl

lemma cp_iso (x : pts (PVar ι)) : HolIsoAt cp x :=
  .ofHomeomorph cp (Scheme.holAt_anFstHomeomorph _) (Scheme.holAt_anFstHomeomorph_symm _)

lemma cp_symm_iso (x : CP ι) : HolIsoAt cp.symm x :=
  .ofHomeomorph cp.symm (Scheme.holAt_anFstHomeomorph_symm _) (Scheme.holAt_anFstHomeomorph _)

lemma cp_relLift (g : X.X ⟶ PSpace ι) (x : pts X) :
    cp ((relLift X g).pt x) = g.pt x.1 :=
  relPt_relLift ..

lemma normVec_mem {x : pts (PVar ι)} {i : ι} (h : InChart (cp x) i) (j : ι) :
    normVec i (cp x) j ∈ vf x := by
  rw [h.normVec_eq_eval]
  apply vf0_le
  rw [mem_vf0]
  exact Scheme.pt.range_eval_pt_subset (relSnd ι _) x.1 ⟨_,rfl⟩

lemma cp_vf_le {x : pts (PVar ι)} {L : IF} [IsAlgClosed L]
    {v : ι → ℂ} (h : Rep (cp x) v) (hv : ∀ j, v j ∈ L) :
    vf x ≤ L := by
  apply vf_le_of_fixed
  refine .of_forall fun σ => ?_
  let f : ℂ →+* ℂ := σ.toRingEquiv.toRingHom
  apply cp.injective
  rw [show cp (autoPt σ x) = (cp x).map f from Scheme.pt.pt_map (relSnd ι _) _ _]
  have h' := h.map f
  rw [show f ∘ v = v from funext fun j => σ.commutes ⟨_, hv j⟩] at h'
  exact h'.unique h

lemma cp_vf_rep (x : pts (PVar ι)) : ∃ v, Rep (cp x) v ∧ ∀ i, v i ∈ vf x := by
  obtain ⟨i,h⟩ := exists_inChart (cp x)
  exact ⟨_,h.rep,normVec_mem h⟩

end Project
