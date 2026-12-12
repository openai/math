module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Branch
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange

/-! # Local analytic count from branch lemma

`LocalCount` means: In some sufficiently small neighborhood of x,
all fibers over nearby points away from the exceptional set have
exactly m elements there, converging to x as the base point converges
to f(x).

Main conclusion `Family.face_count`: this holds for a projection map
along the face under hypotheses met in the intended situation.
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Transcendence

section

variable {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']

/-- Local count of preimages off the exceptional set. -/
def LocalCount (f : X → Y) (x : X) (D : Set Y) (m : ℕ) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 (f x), y ∉ D →
    U ∩ f ⁻¹' {y} ⊆ V ∧ (U ∩ f ⁻¹' {y}).Finite ∧ (U ∩ f ⁻¹' {y}).ncard = m

variable {f : X → Y} {g : X' → Y'} {D : Set Y} {m : ℕ}

lemma LocalCount.closed (hc : IsClosedMap f) {x : X}
    (hr : ∀ t, f t = f x → t = x)
    (hh : ∀ y, y ∉ D → (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard = m) :
    LocalCount f x D m := by
  refine ⟨Set.univ, univ_mem, fun V hV => ?_⟩
  have hn : f x ∈ (f '' (interior V)ᶜ)ᶜ := by
    rintro ⟨t,ht,e⟩
    rw [hr _ e] at ht
    exact ht (mem_interior_iff_mem_nhds.mpr hV)
  filter_upwards [(hc _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds hn] with y hy h
  rw [Set.univ_inter]
  refine ⟨fun t ht => interior_subset ?_, hh y h⟩
  by_contra htv
  exact hy ⟨t,htv,ht⟩

lemma LocalCount.descend {i : X' → X} {j : Y' → Y} {x : X'}
    (hi : IsLocalHomeomorph i) (hj : IsLocalHomeomorph j) (hg : Continuous g)
    (w : ∀ t, f (i t) = j (g t))
    (h : LocalCount g x (j ⁻¹' D) m) :
    LocalCount f (i x) D m := by
  obtain ⟨U,hU,h⟩ := h
  obtain ⟨S,hS,hx,hs⟩ := hi.isLocallyInjective x
  obtain ⟨T,hT,hy,ht⟩ := hj.isLocallyInjective (g x)
  have hW := inter_mem (inter_mem hU (hS.mem_nhds hx))
    ((hg.tendsto x) (hT.mem_nhds hy))
  let W := U ∩ S ∩ g ⁻¹' T
  refine ⟨_, hi.isOpenMap.image_mem_nhds hW, fun V hV => ?_⟩
  rw [w, ← hj.isOpenMap.map_nhds_eq hj.continuous.continuousAt, eventually_map]
  filter_upwards [h _ (inter_mem hW (hi.continuous.continuousAt hV)),
    hT.mem_nhds hy] with y hh hyT hyD
  obtain ⟨hle,hfin,hnum⟩ := hh hyD
  have e : i '' W ∩ f ⁻¹' {j y} = i '' (U ∩ g ⁻¹' {y}) := by
    rw [← Set.image_inter_preimage]
    congr 1
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, w]
    exact ⟨fun h => ⟨h.1.1.1, ht h.1.2 hyT h.2⟩, fun h => ⟨(hle h).1, congrArg _ h.2⟩⟩
  rw [e]
  exact ⟨Set.image_subset_iff.mpr (fun _ hz => (hle hz).2), hfin.image _,
    (hs.mono (fun _ hz => (hle hz).1.1.2)).ncard_image.trans hnum⟩

lemma LocalCount.lift {i : X' → X} {j : Y' → Y} {x : X'}
    (hi : IsEmbedding i) (hj : Continuous j)
    (w : ∀ t, f (i t) = j (g t))
    (lift : ∀ z y, f z = j y → ∃ t, i t = z ∧ g t = y)
    (h : LocalCount f (i x) D m) :
    LocalCount g x (j ⁻¹' D) m := by
  obtain ⟨U,hU,h⟩ := h
  refine ⟨_, hi.continuous.continuousAt hU, fun V hV => ?_⟩
  rw [hi.nhds_eq_comap] at hV
  obtain ⟨W,hW,hWV⟩ := hV
  specialize h W hW
  rw [w] at h
  filter_upwards [(hj.tendsto (g x)).eventually h] with y hh hy
  have e : U ∩ f ⁻¹' {j y} = i '' (i ⁻¹' U ∩ g ⁻¹' {y}) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro z ⟨hz,e⟩
      obtain ⟨t,rfl,ht⟩ := lift z y e
      exact ⟨t,⟨hz,ht⟩,rfl⟩
    rintro _ ⟨t,⟨ht,rfl⟩,rfl⟩
    exact ⟨ht,w t⟩
  rw [e, hi.injective.injOn.ncard_image] at hh
  obtain ⟨hle,hfin,hnum⟩ := hh hy
  exact ⟨(Set.image_subset_iff.mp hle).trans hWV,
    hfin.of_finite_image hi.injective.injOn, hnum⟩

end

end OAI.NumberTheory.Transcendence

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.BranchSquare

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {x : X} {D : Set Y} {S : Set X} {m : ℕ}

attribute [local instance] eti etj

lemma count (b : BranchSquare f x D S) [IsFinite b.p] [Flat b.p]
    (hm : ∀ t, b.p.finrank t = m)
    (het : ∀ z ∈ S, f z ∉ D → f.EtaleAt z)
    (z : X.pt ℂ) (hz : z.support ∈ Set.range b.i) (hd : f z.support ∈ D) :
    LocalCount f.pt z (Scheme.pt.support ⁻¹' D) m := by
  obtain ⟨v,rfl⟩ := (b.i.ac_mem_range z).mpr hz
  apply LocalCount.descend b.i.isLocalHomeomorph_pt b.j.isLocalHomeomorph_pt
    b.p.continuous_pt (fun _ => by rw [← Scheme.pt.pt_comp, b.w, Scheme.pt.pt_comp])
  apply LocalCount.closed b.p.isProperMap_pt.isClosedMap
  · rw [Scheme.pt.support_pt, ← Scheme.Hom.comp_apply, b.w] at hd
    exact fun t h => (b.rad ℂ v t hd h.symm).symm
  intro y hy
  refine ⟨b.p.finite_pointsFiber y, ?_⟩
  rw [← Nat.card_coe_set_eq, ← hm y.support]
  symm
  apply b.p.finrank_eq_card_pointsFiber
  rintro w rfl
  refine .of_comp ?_ (b.j.etaleAt _)
  rw [← b.w]
  refine (b.i.etaleAt _).comp (het _ (b.maps _) ?_)
  rw [← Scheme.Hom.comp_apply, b.w]
  exact hy

end AlgebraicGeometry.BranchSquare

namespace AlgebraicGeometry.SFT.Hom

variable {k : Type} [Field k] [CharZero k] {X Y : SchFT k}

lemma branch_count {f : X ⟶ Y} [Smooth Y.π] {x : X.X} {I : Y.X.IdealSheafData}
    (b : BranchSquare f.hom x I.support Set.univ)
    {C : Scheme} [IsAffine C] [IsIntegral C] (h : Y.X ⟶ C) [Flat (f.hom ≫ h)]
    (hn : ¬ IsMax (h (f.hom x))) (hd : Order.coheight (f.hom x) ≤ 1)
    (hl : I.colength (f.hom x) = 1)
    (het : ∀ᶠ z in 𝓝 x, f.hom z ∉ I.support → f.hom.EtaleAt z)
    {m : ℕ} (hm : (I.comap f.hom).colength x = m) :
    ∃ U : X.X.Opens, x ∈ U ∧ ∀ {s : (Sp k).pt ℂ} (z : X.pt s), z.val.support ∈ U →
      f.hom z.val.support ∈ I.support →
      LocalCount f.pt z {y | y.val.support ∈ I.support} m := by
  obtain ⟨c,_,_,_,hc⟩ := b.exists_finite_flat Y.π h hn hd hl
    (mem_interior_iff_mem_nhds.mpr het)
  have := c.eti
  refine ⟨⟨_,c.i.isOpenMap.isOpen_range⟩, ⟨_, c.lift⟩, fun z hz hy => ?_⟩
  have hnum t : c.p.finrank t = m := by exact_mod_cast (hc t).trans hm
  exact LocalCount.lift (f := f.hom.pt) (D := Scheme.pt.support ⁻¹' I.support)
    IsEmbedding.subtypeVal continuous_subtype_val (fun _ => rfl)
    (fun t y e => ⟨⟨t, by rw [← pt_over (f := f), e]; exact y.property⟩,
      rfl, Subtype.ext e⟩)
    (c.count hnum (fun _ h => h) z.val hz hy)

end AlgebraicGeometry.SFT.Hom

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] [CharZero k] {X Y : SchFT k}

open OAI.NumberTheory.Transcendence.Spectral TopologicalSpace

omit [CharZero k] in
lemma eventually_imp_open {x : X.X} {U V : Set X.X} (hu : IsOpen U) (hv : IsOpen V)
    (h : ∀ z, x ≤ z → z ∈ U → z ∈ V) :
    ∀ᶠ z in 𝓝 x, z ∈ U → z ∈ V := by
  have : SpectralSpace X.X := {}
  have hc : IsPatchClosed (U ∩ Vᶜ) :=
    (isPatchClosed_of_isCompact (NoetherianSpace.isCompact _)
      hu.stableUnderGeneralization).inter (isPatchClosed_of_isClosed hv.isClosed_compl)
  have hx : x ∈ (closure (U ∩ Vᶜ))ᶜ := by
    intro g
    obtain ⟨z,⟨hu,hv⟩,hle⟩ := hc.mem_closure_iff.mp g
    exact hv (h z hle hu)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with z hz hzu
  exact not_not.mp fun hzv => hz (subset_closure ⟨hzu,hzv⟩)

lemma Hom.etaleAt_generic [IsReduced X.X] [Smooth Y.π] (f : X ⟶ Y) {x : X.X}
    (hx : IsMax x) (hy : IsMax (f.hom x)) (hd : Order.height x ≤ Order.height (f.hom x)) :
    f.hom.EtaleAt x := by
  have := Y.π.isRegularLocalRing (f.hom x)
  have := IsRegularLocalRing.isDomain (Y.X.Os (f.hom x))
  let := (Scheme.isField_os_of_isMax hx).toField
  let := (Scheme.isField_os_of_isMax hy).toField
  have := Y.π.charZero_residueField (f.hom x)
  have := (Y.X.res (f.hom x)).charZero
  have hs : f.hom.SmoothAt x := by
    let := (f.hom.mapOs x).toAlgebra
    have : Algebra.EssFiniteType (Y.X.Os (f.hom x)) (X.X.Os x) :=
      (f.hom.fpAt x).essFiniteType
    exact ⟨f.hom.fpAt x, Algebra.FormallySmooth.of_perfectField⟩
  refine Scheme.Hom.etaleAt_iff_rdim.mpr ⟨hs, ?_⟩
  have h : (f.hom ≫ Y.π).rdim x ≤ Y.π.rdim (f.hom x) := by
    rw [← Nat.cast_le (α := ℕ∞), (hs.comp (Y.π.smoothAt _)).rdim_eq, Y.π.rdim_eq,
      Order.coheight_eq_zero.mpr hx, Order.coheight_eq_zero.mpr hy]
    exact add_le_add hd le_rfl
  rw [hs.rdim_comp (Y.π.smoothAt _)] at h
  omega

omit [CharZero k] in
lemma isMax_of_off {D : Set X.X} (hc : IsClosed D) {x z : X.X} (hx : x ∈ D)
    (hd : Order.coheight x ≤ 1) (hle : x ≤ z) (hz : z ∉ D) :
    x < z ∧ IsMax z := by
  have h : x < z := lt_of_le_not_ge hle (fun g => hz (Specializes.mem_closed g hc hx))
  rw [← Nat.cast_one, Order.coheight_le_coe_iff] at hd
  have hz := hd z h
  rw [Nat.cast_one, Order.lt_one_iff, Order.coheight_eq_zero] at hz
  exact ⟨h,hz⟩

lemma Hom.eventually_etaleAt_off [IsReduced X.X] [Smooth Y.π] (f : X ⟶ Y)
    {D : Set Y.X} (hc : IsClosed D)
    {x : X.X} (hx : f.hom x ∈ D) (hd : Order.coheight x ≤ 1)
    (hd' : Order.coheight (f.hom x) ≤ 1)
    (hh : Order.height x ≤ Order.height (f.hom x)) :
    ∀ᶠ z in 𝓝 x, f.hom z ∉ D → f.hom.EtaleAt z := by
  have hc' := hc.preimage f.hom.continuous
  refine eventually_imp_open (V := {z | f.hom.EtaleAt z}) hc'.isOpen_compl
    (isOpen_iff_mem_nhds.mpr (fun _ hz => Scheme.Hom.EtaleAt.eventually hz)) ?_
  intro z hle hz
  obtain ⟨hlt,hm⟩ := isMax_of_off hc hx hd' (Specializes.map hle f.hom.continuous) hz
  exact f.etaleAt_generic (isMax_of_off hc' hx hd hle hz).2 hm
    ((X.π.height_le_height_add_coheight hle).trans
      ((add_le_add hh hd).trans (Order.height_add_one_le hlt)))

omit [CharZero k] in
lemma eventually_off_mem {x : X.X} {D G : Set X.X}
    (hc : IsClosed D) (ho : IsOpen G) (hx : x ∈ D) (hd : Order.coheight x ≤ 1)
    (hg : ∀ z, IsMax z → z ∈ G) :
    ∀ᶠ z in 𝓝 x, z ∉ D → z ∈ G :=
  eventually_imp_open hc.isOpen_compl ho (fun z hle hz => hg z (isMax_of_off hc hx hd hle hz).2)

omit [CharZero k] in
lemma Hom.height_of_etale [Smooth Y.π] (f : X ⟶ Y) [Etale f.hom] (x : X.X) :
    Order.height (f.hom x) = Order.height x := by
  have e := (f.hom ≫ Y.π).rdim_eq x
  rw [f.hom.rdim_comp, (f.hom.etaleAt x).rdim, zero_add, Y.π.rdim_eq,
    f.hom.coheight_of_etale] at e
  exact (WithTop.add_right_inj (X.π.coheight_lt_top x).ne).mp e

namespace Family

noncomputable abbrev faceDiv (Y : SchFT k) (n : ℕ) := (Y.face n).hom.ker

attribute [local instance] line_integral smooth_cylinder

omit [CharZero k] in
lemma colength_face [Smooth Y.π] (n : ℕ) {y : Y.X} (hy : IsMax y) :
    (faceDiv Y n).colength ((Y.face n).hom y) = 1 := by
  rw [Scheme.Hom.colength_ker, Module.length_eq_one_iff]
  have := Y.π.isRegularLocalRing y
  have := IsRegularLocalRing.isDomain (Y.X.Os y)
  let := (Scheme.isField_os_of_isMax hy).toField
  infer_instance

omit [CharZero k] in
lemma endpoint_not_isMax (n : ℕ) (z : (base (Sp k)).X) :
    ¬ IsMax ((endpoint k n).hom z) := by
  have := instLocallyNoetherian (line k)
  rw [← Order.coheight_eq_zero,
    Scheme.Hom.coheight_of_cartier _ (endpoint_cartier k n)]
  simp

omit [CharZero k] in
lemma line_affine : IsAffine (line k).X := by
  change IsAffine 𝔸(Unit; Sp k)
  infer_instance

open Scheme.IdealSheafData

/-- Local count along a face for a map whose special support is étale over
that face. On some Zariski neighborhood, off-face étale and everywhere
on the special support we have the analytic local count `m`. -/
lemma face_count [IsReduced X.X] [Smooth Y.π]
    (f : X ⟶ Y.cylinder) [Flat (f.hom ≫ (snd _ _).hom)] (n : ℕ)
    {S : SchFT k} (u : S ⟶ X) [IsClosedImmersion u.hom] (g : S ⟶ Y) [Etale g.hom]
    (w : u ≫ f = g ≫ Y.face n)
    (hu : Set.range u.hom = f.hom ⁻¹' (faceDiv Y n).support)
    {a : S.X} (ha : IsMax a) (hd : Order.coheight (u.hom a) ≤ 1)
    {m : ℕ} (hm : ((faceDiv Y n).comap f.hom).colength (u.hom a) = m) :
    ∃ U : X.X.Opens, u.hom a ∈ U ∧
      (∀ z ∈ U, f.hom z ∉ (faceDiv Y n).support → f.hom.EtaleAt z) ∧
      ∀ {s : (Sp k).pt ℂ} (z : X.pt s), z.val.support ∈ U →
        f.hom z.val.support ∈ (faceDiv Y n).support →
        LocalCount f.pt z {y | y.val.support ∈ (faceDiv Y n).support} m := by
  have := instLocallyNoetherian Y.cylinder
  have := line_affine (k := k)
  have hxy : f.hom (u.hom a) = (Y.face n).hom (g.hom a) := by
    rw [← Scheme.Hom.comp_apply, ← comp_hom, w]; rfl
  have hx : f.hom (u.hom a) ∈ (faceDiv Y n).support := hu.le ⟨a,rfl⟩
  have hy : IsMax (g.hom a) := by
    rwa [← Order.coheight_eq_zero, g.hom.coheight_of_etale, Order.coheight_eq_zero]
  have hd' : Order.coheight (f.hom (u.hom a)) ≤ 1 := by
    rw [hxy, Scheme.Hom.coheight_of_cartier _ (face_cartier Y n),
      Order.coheight_eq_zero.mpr hy, zero_add]
  have : Etale (u.hom ≫ f.hom ≫ (fst _ _).hom) := by
    rw [← comp_hom, ← comp_hom, reassoc_of% w, face_fst, Category.comp_id]; infer_instance
  obtain ⟨b⟩ := BranchSquare.seed f.hom hx u.hom hu (fst _ _).hom
  have he := f.eventually_etaleAt_off (faceDiv Y n).support.isClosed hx hd hd' (by
    rw [hxy, Scheme.Hom.height_of_isClosedImmersion, Scheme.Hom.height_of_isClosedImmersion,
      g.height_of_etale])
  have hn : ¬ IsMax ((snd Y (line k)).hom (f.hom (u.hom a))) := by
    rw [hxy, ← Scheme.Hom.comp_apply, ← comp_hom, (face_sq Y n).w, comp_hom,
      Scheme.Hom.comp_apply]
    exact endpoint_not_isMax _ _
  obtain ⟨U,hU,h⟩ := Hom.branch_count b _ hn hd' (by rw [hxy, colength_face n hy]) he hm
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp he
  exact ⟨U ⊓ ⟨W,ho⟩, ⟨hU,hw⟩, fun _ hz => hW hz.2, fun z hz => h z hz.1⟩

end Family

end AlgebraicGeometry.SFT
