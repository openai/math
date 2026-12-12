module

public import OAI.NumberTheory.Transcendence.Geo.QC.AffineModel
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Proj.Extension
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Quasi-coherence on affine opens

* `IsAffineOpen.affineData`: the homeomorphism to Spec of
  our concrete section ring and localization property.
* `ModSh.extends_of_qcAt`: clear denominators of sections over qcqs.
* `ModSh.secModels_iff_qcAt`: on an affine, quasi-coherence is
  equivalent to being modeled by the module of sections.
* As consequences: exactness of sections and detection of exactness;
  finite generation; pullback and scalar extension; stability under
  kernels and cokernels. On locally Noetherian schemes we characterize
  finite presentation too.

All uses of affineness of a scheme open, and of local Noetherianity,
use the Mathlib definitions. We start with a couple of lemmas for the
ringed space generality.
-/

@[expose] public section
noncomputable section

open TopologicalSpace Filter Topology Function OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

variable {X : Scheme.{0}} {U : X.Opens}

/-- On an affine open of a scheme, identification with Spec of the ring of sections. -/
def IsAffineOpen.affineData (hU : IsAffineOpen U) : X.𝒪.AffineData U where
  toSpec :=
    let e : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
    e.trans (PrimeSpectrum.homeomorphOfRingEquiv (X.secEquiv U))
  loc x := by
    let := (X.𝒪.germ U x ⟨x.property⟩).toAlgebra
    let e := (X.secEquiv U).symm
    change IsLocalization ((hU.primeIdealOf x).asIdeal.primeCompl.comap e) (X.𝒪 x)
    apply (IsLocalization.isLocalization_iff_of_base_ringEquiv _ _ e).mpr
    rw [Submonoid.map_comap_eq_self_of_surjective e.surjective]
    exact hU.isLocalization_stalk x

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
namespace ModSh

section twist

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)} {M : ModSh R}

lemma extends_iff_twistExtension {U : Set X} {a : R.Raw} :
    M.Extends U a ↔ TwistExtension (fun _ ↦ M.sheets)
      (fun n x s ↦ (a x) ^ n • s) U {x | IsUnit (a x)} := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro _ s t hs ht e
      obtain ⟨n, hn⟩ := h.kill (hs.sub ht)
        (fun x hx hx' ↦ sub_eq_zero.mpr (e x ⟨hx, hx'⟩))
      refine ⟨n, fun x hx ↦ ?_⟩
      rw [← sub_eq_zero, ← smul_sub]
      exact hn x hx
    · intro _ s hs
      obtain ⟨n, t, ht, e⟩ := h.extend hs
      exact ⟨n, t, ht, fun x hx ↦ e x hx.1 hx.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs e
      obtain ⟨n, hn⟩ := h.inj (k := 0) hs (M.regOn_zero U) fun x hx ↦ e x hx.1 hx.2
      exact ⟨n, fun x hx ↦ (hn x hx).trans (smul_zero _)⟩
    · intro s hs
      obtain ⟨n, t, ht, e⟩ := h.surj (k := 0) hs
      exact ⟨n, t, ht, fun x hx hx' ↦ e x ⟨hx, hx'⟩⟩

lemma extends_of_local {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    {a : R.Raw} (ha : R.RegOn U a)
    (loc : ∀ x ∈ U, ∀ W ∈ 𝓝 x, ∃ V : Opens X, IsCompact (V : Set X) ∧
      x ∈ V ∧ ↑V ⊆ W ∧ M.Extends V a) :
    M.Extends U a := by
  refine extends_iff_twistExtension.mpr <| TwistExtension.of_loc ho hc hs ?_
    (fun n _ _ hx _ ht ↦ ((ha hx).pow n).smul ht) ?_
  · intros; rw [pow_add, mul_smul]
  · intro W hW hWU x hx
    obtain ⟨V, hV, hx', hVW, h⟩ := loc x (hWU hx) W (hW.mem_nhds hx)
    exact ⟨V, V.isOpen, hV, hVW, hx', extends_iff_twistExtension.mp h⟩

end twist

open AlgebraicGeometry
variable {X : Scheme.{0}} {M : ModSh X.𝒪} {x : X}

lemma exists_affine {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ↑V ⊆ W := by
  obtain ⟨V, hV, hx, hVW⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr h)
  exact ⟨V, hV, hx, hVW.trans interior_subset⟩

/-- Clear denominators for a quasi-coherent sheaf over a qcqs open. -/
lemma extends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (hq : ∀ x ∈ U, M.QCAt x)
    {a : X.𝒪.Raw} (ha : X.𝒪.RegOn U a) :
    M.Extends U a := by
  refine extends_of_local ho hc hs ha (fun x hx W hW ↦ ?_)
  obtain ⟨_, _, _, hN, hp⟩ := hq x hx
  obtain ⟨V, hV, hx', hle⟩ := exists_affine (inter_mem (inter_mem hW hN) (ho.mem_nhds hx))
  have hm := (hp.mono (fun _ hy ↦ (hle hy).1.2)).secModels hV.affineData
  exact ⟨V, hV.isCompact, hx', fun _ hy ↦ (hle hy).1.1,
    hm.extends_on hV.affineData (fun _ hy ↦ ha (hle hy).2)⟩

variable {U : X.Opens}

/-- On an affine open, quasi-coherence is equivalent to being modeled by sections. -/
lemma secModels_iff_qcAt (hU : IsAffineOpen U) :
    M.SecModels U ↔ ∀ x ∈ U, M.QCAt x := by
  refine ⟨fun h _ ↦ h.qcAt, fun h ↦ (secModels_iff_extends hU.affineData).mpr ?_⟩
  exact fun _ ↦ extends_of_qcAt U.isOpen hU.isCompact hU.isQuasiSeparated h

lemma QC.secModels (h : M.QC) (hU : IsAffineOpen U) : M.SecModels U :=
  (secModels_iff_qcAt hU).mpr fun x _ ↦ h x

lemma QC.extends_affine (h : M.QC) (hU : IsAffineOpen U)
    {a : X.𝒪.Raw} (ha : X.𝒪.RegOn U a) :
    M.Extends U a :=
  (h.secModels hU).extends_on hU.affineData ha

lemma qc_iff_secModels :
    M.QC ↔ ∀ U : X.Opens, IsAffineOpen U → M.SecModels U := by
  refine ⟨fun h _ ↦ h.secModels, fun h x ↦ ?_⟩
  obtain ⟨V, hV, hx, -⟩ := exists_affine (univ_mem (f := 𝓝 x))
  exact (h V hV).qcAt hx

lemma qc_iff_secModels_top [IsAffine X] : M.QC ↔ M.SecModels ⊤ :=
  ⟨fun h ↦ h.secModels (isAffineOpen_top _), fun h _ ↦ h.qcAt trivial⟩

lemma QC.isBC_germ (h : M.QC) (hU : IsAffineOpen U) (x : X) (hx) :
    IsBC (X.𝒪.germ U x hx) (M.germ U x hx) :=
  (h.secModels hU).isBC_germ x hx

end ModSh

/-! ## Uniqueness and functoriality of models -/

open AlgebraicGeometry CategoryTheory
namespace ModSh
section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {M : ModSh R} {N : ModSh S} {U : Opens X} {V : Opens Y}

section

variable {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]
variable {σ : A →+* R.Sec U} {f : D →ₛₗ[σ] M.Sec U}

/-- If a semilinear map into sections exhibits all stalks by scalar extension,
it exhibits the section module itself by scalar extension (on an affine). -/
lemma Models.isBC (h : M.Models U σ f) (w : R.AffineData U) :
    IsBC σ f := by
  let := σ.toAlgebra
  have ht : IsBC σ (TensorProduct.mk A (R.Sec U) D 1) :=
    IsBC.tensor A (R.Sec U) D
  refine (ht.iff_lift_bijective f).mpr <| Models.bijective ⟨fun x hx ↦ ?_⟩ w
  refine ht.of_comp ((M.germ U x hx).comp (ht.lift f)) <| (h.bc x hx).congr rfl (fun d ↦ ?_)
  rw [LinearMap.comp_apply, ht.lift_apply]
  rfl

lemma models_iff (w : R.AffineData U) :
    M.Models U σ f ↔ M.SecModels U ∧ IsBC σ f :=
  ⟨fun h ↦ ⟨h.secModels (h.isBC w), h.isBC w⟩,
    fun ⟨hs, hb⟩ ↦ ⟨fun x hx ↦ (hs.bc x hx).comp hb⟩⟩

end

lemma SecModels.res {U' : Opens X} (h : M.SecModels U) (i : U' ⟶ U) :
    M.Models U' (R.res i) (M.res i) :=
  ⟨fun x hx ↦ h.bc x ⟨leOfHom i hx.down⟩⟩

lemma SecModels.isBC_res {U' : Opens X} (h : M.SecModels U)
    (w : R.AffineData U') (i : U' ⟶ U) :
    IsBC (R.res i) (M.res i) :=
  (h.res i).isBC w

variable {g : C(X, Y)} {φ : RingSh.Map (TopSite.map g) S R}

lemma SecModels.map_iff (h : N.SecModels V)
    (u : Map φ N M) (e : U ≤ Opens.comap g V) :
    M.Models U (φ.appLE e) (u.appLE e) ↔ ∀ x ∈ U, IsBC (φ x) (u x) :=
  ⟨fun hu x hx ↦ (h.bc (g x) ⟨e hx⟩).of_comp (u x) (hu.bc x ⟨hx⟩),
   fun hu ↦ ⟨fun x hx ↦ (hu x hx.down).comp (h.bc (g x) ⟨e hx.down⟩)⟩⟩

lemma SecModels.isBC_appLE (h : N.SecModels V) (w : R.AffineData U)
    (u : Map φ N M) (e : U ≤ Opens.comap g V)
    (hu : ∀ x ∈ U, IsBC (φ x) (u x)) :
    IsBC (φ.appLE e) (u.appLE e) :=
  ((h.map_iff u e).mpr hu).isBC w

end

/-! ## Local criteria on an affine -/

section localMethods
variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
variable {U : Opens X} {M N P : ModSh R}

lemma SecModels.mem_span (h : M.SecModels U) (w : R.AffineData U)
    (B : Set (M.Sec U)) (s : M.Sec U) :
    s ∈ Submodule.span (R.Sec U) B ↔
    ∀ x hx, M.germ U x hx s ∈ Submodule.span (R x) ((M.germ U x hx) '' B) := by
  constructor
  · intro hs x hx
    refine (Submodule.span_le (p := (Submodule.span _ _).comap (M.germ U x hx))).mpr ?_ hs
    exact fun _ ht ↦ Submodule.subset_span ⟨_, ht, rfl⟩
  intro hs
  let x (p : Ideal (R.Sec U)) [p.IsMaximal] := w.toSpec.symm ⟨p, inferInstance⟩
  have e (p : Ideal (R.Sec U)) [p.IsMaximal] : (w.toSpec (x p)).asIdeal = p :=
    congrArg PrimeSpectrum.asIdeal (w.toSpec.apply_symm_apply _)
  let := M.germModule U
  have (p : Ideal (R.Sec U)) [p.IsMaximal] :
      IsLocalizedModule p.primeCompl (M.germLinear U (x p)) := by
    simpa only [e p] using (secModels_iff_loc w).mp h (x p)
  refine @Submodule.mem_of_localization_maximal _ _ _ _ _ (fun p _ ↦ M (x p)) _ _
    (fun p _ ↦ M.germLinear U (x p)) this s _ (fun p _ ↦ ?_)
  have := this p
  let := (R.germ U (x p) ⟨(x p).property⟩).toAlgebra
  have : IsLocalization p.primeCompl (R (x p)) := by
    simpa only [IsLocalization.AtPrime, e p] using w.loc (x p)
  have : IsScalarTower (R.Sec U) (R (x p)) (M (x p)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  change _ ∈ Submodule.localized' (R (x p)) p.primeCompl (M.germLinear U (x p)) _
  rw [Submodule.localized'_span]
  exact hs (x p) ⟨(x p).property⟩

lemma SecModels.span_eq_top (h : M.SecModels U) (w : R.AffineData U)
    (B : Set (M.Sec U)) :
    Submodule.span (R.Sec U) B = ⊤ ↔
    ∀ x hx, Submodule.span (R x) ((M.germ U x hx) '' B) = ⊤ := by
  constructor
  · intro hB x hx
    apply top_unique
    rw [← (h.bc x hx).span_range, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact (h.mem_span w _ _).mp (hB.symm ▸ Submodule.mem_top) x hx
  · intro hB
    exact top_unique fun _ _ ↦ (h.mem_span w _ _).mpr (fun x hx ↦ by rw [hB x hx]; trivial)

lemma SecModels.finite (h : M.SecModels U) (w : R.AffineData U)
    (hft : ∀ x ∈ U, M.FTAt x) :
    Module.Finite (R.Sec U) (M.Sec U) := by
  obtain ⟨I, hI⟩ := exists_finset_span w.compact hft
    (fun s : M.Sec U ↦ s.regOn_extend) (fun x hx ↦ by
      simp_rw [Sheets.Hom.extend_of_mem _ hx]
      exact (h.bc x ⟨hx⟩).span_range)
  exact ⟨I, (h.span_eq_top w _).mpr fun x hx ↦ by
    simpa only [Sheets.Hom.extend_of_mem _ hx.down] using! hI x hx.down⟩

variable {f : ∀ x, M x →ₗ[R x] N x} {g : ∀ x, N x →ₗ[R x] P x}

namespace HomRegOn

lemma injective_sec_of (hf : M.HomRegOn N U f)
    (hi : ∀ x ∈ U, Injective (f x)) : Injective hf.sec :=
  fun _ _ e ↦ Sheets.Hom.ext (funext fun x ↦ funext fun hx ↦ hi x hx.down
    (congrArg (fun s : N.Sec U ↦ s x hx) e))

/-- Left exactness of sections without affineness. -/
lemma exact_sec_of_injective (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (hi : ∀ x ∈ U, Injective (f x)) (he : ∀ x ∈ U, Exact (f x) (g x)) :
    Exact hf.sec hg.sec := by
  intro t
  constructor
  · intro ht
    choose! s hs using fun (x : X) (hx : x ∈ U) ↦ (he x hx (t.extend x)).mp (by
      rw [t.extend_of_mem hx]; exact congrArg (fun u : P.Sec U ↦ u x ⟨hx⟩) ht)
    have hr : M.RegOn U s := fun x hx ↦ by
      obtain ⟨a, ha, e⟩ := M.exists_regAt (s x)
      refine ha.congr ?_
      filter_upwards [U.isOpen.mem_nhds hx,
        (hf hx ha).eventuallyEq (t.regOn_extend hx) (e.symm ▸ hs x hx)]
        with y hy ey using hi y hy (ey.trans (hs y hy).symm)
    refine ⟨hr.sec, ?_⟩
    ext x hx
    exact (hs x hx.down).trans (t.extend_of_mem hx.down)
  · rintro ⟨s, rfl⟩
    ext x hx
    exact (he x hx.down).apply_apply_eq_zero _

lemma secModels_of_left_exact (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (hi : ∀ x ∈ U, Injective (f x)) (he : ∀ x ∈ U, Exact (f x) (g x))
    (hN : N.SecModels U) (hP : P.SecModels U)
    (w : R.AffineData U) :
    M.SecModels U :=
  ⟨fun x hx ↦ IsBC.of_left_exact hf.sec hg.sec (f x) (g x)
    (M.germ U x hx) (N.germ U x hx) (P.germ U x hx)
    (w.germ_flat x hx) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (hf.exact_sec_of_injective hg hi he) (hf.injective_sec_of hi)
    (he x hx.down) (hi x hx.down) (hN.bc x hx) (hP.bc x hx)⟩

lemma secModels_of_right_exact (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (he : ∀ x ∈ U, Exact (f x) (g x)) (hs : ∀ x ∈ U, Surjective (g x))
    (hM : M.SecModels U) (hN : N.SecModels U)
    (w : R.AffineData U) :
    P.SecModels U := by
  obtain ⟨_, h, -⟩ := models_coker hM hN hf hg he hs
  exact ((models_iff w).mp h).1

lemma mem_range_sec (hf : M.HomRegOn N U f)
    (w : R.AffineData U) (hM : M.SecModels U) (hN : N.SecModels U) (t : N.Sec U) :
    t ∈ Set.range hf.sec ↔ ∀ x hx, t x hx ∈ Set.range (f x) := by
  constructor
  · rintro ⟨s, rfl⟩ x hx
    exact ⟨s x hx, rfl⟩
  · intro h
    change _ ∈ LinearMap.range hf.sec
    rw [← Submodule.span_eq (p := LinearMap.range hf.sec), hN.mem_span w]
    intro x hx
    obtain ⟨m, hm⟩ := h x hx
    change t x hx ∈ _
    rw [← hm]; clear hm
    induction m using (hM.bc x hx).induction with
    | smul r s =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hf.sec s, ⟨s, rfl⟩, rfl⟩)
    | add _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh

lemma injective_sec_iff (hf : M.HomRegOn N U f)
    (w : R.AffineData U) (hM : M.SecModels U) (hN : N.SecModels U) :
    Injective hf.sec ↔ ∀ x ∈ U, Injective (f x) :=
  ⟨fun h x hx ↦ IsBC.map_injective hf.sec (f x) (hM.bc x ⟨hx⟩) (hN.bc x ⟨hx⟩)
    (fun _ ↦ rfl) h (w.germ_flat _ _), hf.injective_sec_of⟩

lemma surjective_sec_iff (hf : M.HomRegOn N U f)
    (w : R.AffineData U) (hM : M.SecModels U) (hN : N.SecModels U) :
    Surjective hf.sec ↔ ∀ x ∈ U, Surjective (f x) :=
  ⟨fun h x hx ↦ IsBC.map_surjective hf.sec (f x)
    (i₁ := M.germ U x ⟨hx⟩) (hN.bc x ⟨hx⟩) (fun _ ↦ rfl) h,
    fun h t ↦ (hf.mem_range_sec w hM hN t).mpr fun x hx ↦ h x hx.down _⟩

lemma exact_sec_iff (hf : M.HomRegOn N U f) (hg : N.HomRegOn P U g)
    (w : R.AffineData U) (hM : M.SecModels U) (hN : N.SecModels U) (hP : P.SecModels U) :
    Exact hf.sec hg.sec ↔ ∀ x ∈ U, Exact (f x) (g x) := by
  constructor
  · exact fun h x hx ↦ IsBC.map_exact_or hf.sec hg.sec (f x) (g x)
      (hM.bc x ⟨hx⟩) (hN.bc x ⟨hx⟩) (hP.bc x ⟨hx⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) h
      (.inr (w.germ_flat _ _))
  · intro h t
    rw [hf.mem_range_sec w hM hN]
    exact ⟨fun e x hx ↦ (h x hx.down _).mp (congrArg (fun s : P.Sec U ↦ s x hx) e),
      fun e ↦ Sheets.Hom.ext (funext fun x ↦ funext fun hx ↦
        (h x hx.down _).mpr (e x hx))⟩

end HomRegOn
end localMethods

/-! ## Exact sequences on schemes -/

variable {X : Scheme.{0}} {M N P : ModSh X.𝒪} {x : X} {U : X.Opens}

lemma QCAt.of_left_exact {f : ∀ x, M x →ₗ[X.𝒪 x] N x} {g : ∀ x, N x →ₗ[X.𝒪 x] P x}
    (hf : M.HomRegAt N x f) (hg : N.HomRegAt P x g)
    (hi : ∀ᶠ y in 𝓝 x, Injective (f y)) (he : ∀ᶠ y in 𝓝 x, Exact (f y) (g y))
    (hN : N.QCAt x) (hP : P.QCAt x) :
    M.QCAt x := by
  obtain ⟨V, hV, hx, h⟩ := exists_affine (inter_mem
    (inter_mem (inter_mem hf hg) (inter_mem hi he))
    (inter_mem hN.eventually hP.eventually))
  have hf' : M.HomRegOn N V f := fun _ hy ↦ (h hy).1.1.1
  have hg' : N.HomRegOn P V g := fun _ hy ↦ (h hy).1.1.2
  exact (hf'.secModels_of_left_exact hg' (fun _ hy ↦ (h hy).1.2.1)
    (fun _ hy ↦ (h hy).1.2.2)
    ((secModels_iff_qcAt hV).mpr fun _ hy ↦ (h hy).2.1)
    ((secModels_iff_qcAt hV).mpr fun _ hy ↦ (h hy).2.2)
    hV.affineData).qcAt hx

lemma QCAt.of_right_exact {f : ∀ x, M x →ₗ[X.𝒪 x] N x} {g : ∀ x, N x →ₗ[X.𝒪 x] P x}
    (hf : M.HomRegAt N x f) (hg : N.HomRegAt P x g)
    (he : ∀ᶠ y in 𝓝 x, Exact (f y) (g y)) (hs : ∀ᶠ y in 𝓝 x, Surjective (g y))
    (hM : M.QCAt x) (hN : N.QCAt x) :
    P.QCAt x := by
  obtain ⟨V, hV, hx, h⟩ := exists_affine (inter_mem
    (inter_mem (inter_mem hf hg) (inter_mem he hs))
    (inter_mem hM.eventually hN.eventually))
  have hf' : M.HomRegOn N V f := fun _ hy ↦ (h hy).1.1.1
  have hg' : N.HomRegOn P V g := fun _ hy ↦ (h hy).1.1.2
  exact (hf'.secModels_of_right_exact hg' (fun _ hy ↦ (h hy).1.2.1)
    (fun _ hy ↦ (h hy).1.2.2)
    ((secModels_iff_qcAt hV).mpr fun _ hy ↦ (h hy).2.1)
    ((secModels_iff_qcAt hV).mpr fun _ hy ↦ (h hy).2.2)
    hV.affineData).qcAt hx

lemma QC.of_left_exact (f : M.Hom N) (g : N.Hom P)
    (hi : ∀ x, Injective (f x)) (he : ∀ x, Exact (f x) (g x))
    (hN : N.QC) (hP : P.QC) : M.QC :=
  fun x ↦ .of_left_exact (f.homRegAt x) (g.homRegAt x) (.of_forall hi)
    (.of_forall he) (hN x) (hP x)

lemma QC.of_right_exact (f : M.Hom N) (g : N.Hom P)
    (he : ∀ x, Exact (f x) (g x)) (hs : ∀ x, Surjective (g x))
    (hM : M.QC) (hN : N.QC) : P.QC :=
  fun x ↦ .of_right_exact (f.homRegAt x) (g.homRegAt x) (.of_forall he)
    (.of_forall hs) (hM x) (hN x)

lemma QC.ker (f : M.Hom N) (hM : M.QC) (hN : N.QC) : f.ker.mod.QC :=
  .of_left_exact f.ker.subtype f f.ker.subtype_injective
    (fun x ↦ (f x).exact_subtype_ker_map) hM hN

lemma QC.coker (f : M.Hom N) (hM : M.QC) (hN : N.QC) : f.range.quotient.QC :=
  .of_right_exact f f.range.mkQ (fun x ↦ (f x).exact_map_mkQ_range)
    f.range.mkQ_surjective hM hN

lemma QC.quotient_iff (hM : M.QC) (L : M.Sub) :
    L.quotient.QC ↔ L.mod.QC := by
  have he (x : X) : Exact (L.subtype x) (L.mkQ x) := LinearMap.exact_subtype_mkQ (L x)
  exact ⟨fun h ↦ .of_left_exact _ _ L.subtype_injective he hM h,
    fun h ↦ .of_right_exact _ _ he L.mkQ_surjective h hM⟩

lemma QC.range (f : M.Hom N) (hM : M.QC) (hN : N.QC) : f.range.mod.QC :=
  (hN.quotient_iff _).mp (.coker f hM hN)

namespace Hom

lemma scheme_injective_sec_iff (f : M.Hom N) (hM : M.QC) (hN : N.QC) (hU : IsAffineOpen U) :
    Injective (f.sec U) ↔ ∀ x ∈ U, Injective (f x) :=
  (f.homRegOn U).injective_sec_iff hU.affineData (hM.secModels hU) (hN.secModels hU)

lemma scheme_surjective_sec_iff (f : M.Hom N) (hM : M.QC) (hN : N.QC) (hU : IsAffineOpen U) :
    Surjective (f.sec U) ↔ ∀ x ∈ U, Surjective (f x) :=
  (f.homRegOn U).surjective_sec_iff hU.affineData (hM.secModels hU) (hN.secModels hU)

lemma scheme_exact_sec_iff (f : M.Hom N) (g : N.Hom P)
    (hM : M.QC) (hN : N.QC) (hP : P.QC) (hU : IsAffineOpen U) :
    Exact (f.sec U) (g.sec U) ↔ ∀ x ∈ U, Exact (f x) (g x) :=
  (f.homRegOn U).exact_sec_iff (g.homRegOn U) hU.affineData
    (hM.secModels hU) (hN.secModels hU) (hP.secModels hU)

end Hom

lemma QC.isBC_res (h : M.QC) {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ⟶ U) :
    IsBC (X.𝒪.res i) (M.res i) :=
  (h.secModels hU).isBC_res hV.affineData i

lemma QC.isBC_appLE (h : M.QC) {Y : Scheme.{0}} {L : ModSh Y.𝒪}
    {V : Y.Opens} {f : Y ⟶ X}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (u : Map f.map𝒪 M L) (e : V ≤ f ⁻¹ᵁ U)
    (hu : ∀ y ∈ V, IsBC (f.map𝒪 y) (u y)) :
    IsBC (f.map𝒪.appLE e) (u.appLE e) :=
  (h.secModels hU).isBC_appLE hV.affineData u e hu

/-! ## Coherent modules

On a locally Noetherian scheme, the finitely presented modules
(`FP`) are precisely the finite type quasi-coherent ones.
-/

lemma FP.finite_sec (h : M.FP) (hU : IsAffineOpen U) :
    Module.Finite (X.𝒪.Sec U) (M.Sec U) :=
  (h.qc.secModels hU).finite hU.affineData fun x _ ↦ (h x).ftAt

lemma QC.ft_iff (h : M.QC) :
    M.FT ↔ ∀ U : X.Opens, IsAffineOpen U → Module.Finite (X.𝒪.Sec U) (M.Sec U) := by
  refine ⟨fun hf _ hU ↦ (h.secModels hU).finite hU.affineData (fun x _ ↦ hf x), fun hf x ↦ ?_⟩
  obtain ⟨V, hV, hx, -⟩ := exists_affine (univ_mem (f := 𝓝 x))
  have := hf V hV
  exact (h.secModels hV).ftAt hx

variable [IsLocallyNoetherian X]

lemma _root_.AlgebraicGeometry.IsAffineOpen.noetherian_sec (hU : IsAffineOpen U) :
    IsNoetherianRing (X.𝒪.Sec U) := by
  have : IsNoetherianRing Γ(X, U) :=
    IsLocallyNoetherian.component_noetherian (X := X) ⟨U, hU⟩
  exact isNoetherianRing_of_surjective _ _ (X.secEquiv U).toRingHom (X.secEquiv U).surjective

lemma fpAt_iff_qc_ft : M.FPAt x ↔ M.QCAt x ∧ M.FTAt x := by
  refine ⟨fun h ↦ ⟨h.qcAt, h.ftAt⟩, fun ⟨hq, hf⟩ ↦ ?_⟩
  obtain ⟨V, hV, hx, h⟩ := exists_affine (hq.eventually.and hf.eventually)
  have hm := (secModels_iff_qcAt hV).mpr (fun _ hy ↦ (h hy).1)
  have := hV.noetherian_sec
  have := hm.finite hV.affineData fun _ hy ↦ (h hy).2
  have := Module.finitePresentation_of_finite (X.𝒪.Sec V) (M.Sec V)
  exact hm.fpAt hx

lemma fp_iff_qc_ft : M.FP ↔ M.QC ∧ M.FT :=
  ⟨fun h ↦ ⟨h.qc, h.ft⟩, fun ⟨hq, hf⟩ x ↦ fpAt_iff_qc_ft.mpr ⟨hq x, hf x⟩⟩

lemma FPAt.of_injective {f : ∀ x, M x →ₗ[X.𝒪 x] N x}
    (hf : M.HomRegAt N x f) (hi : ∀ᶠ y in 𝓝 x, Injective (f y))
    (hM : M.QCAt x) (hN : N.FPAt x) : M.FPAt x := by
  obtain ⟨V, hV, hx, h⟩ := exists_affine (inter_mem (inter_mem hf hi)
    (hM.eventually.and hN.eventually))
  have hf' : M.HomRegOn N V f := fun _ hy ↦ (h hy).1.1
  have hm := (secModels_iff_qcAt hV).mpr (fun _ hy ↦ (h hy).2.1)
  have hn := (secModels_iff_qcAt hV).mpr (fun _ hy ↦ (h hy).2.2.qcAt)
  have := hn.finite hV.affineData fun _ hy ↦ (h hy).2.2.ftAt
  have := hV.noetherian_sec
  have := Module.Finite.of_injective _ (hf'.injective_sec_of (fun _ hy ↦ (h hy).1.2))
  exact fpAt_iff_qc_ft.mpr ⟨hM, hm.ftAt hx⟩

lemma FP.of_injective (f : M.Hom N) (hi : ∀ x, Injective (f x)) (hM : M.QC) (hN : N.FP) :
    M.FP :=
  fun x ↦ .of_injective (f.homRegAt x) (.of_forall hi) (hM x) (hN x)

lemma FP.of_surj_qc (f : M.Hom N) (hs : ∀ x, Surjective (f x)) (hM : M.FP) (hN : N.QC) :
    N.FP :=
  fp_iff_qc_ft.mpr ⟨hN, fun x ↦ (hM x).ftAt.of_surjective (f.homRegAt x) (.of_forall hs)⟩

lemma FP.ker (f : M.Hom N) (hM : M.FP) (hN : N.QC) : f.ker.mod.FP :=
  .of_injective f.ker.subtype f.ker.subtype_injective (.ker f hM.qc hN) hM

lemma FP.coker (f : M.Hom N) (hM : M.QC) (hN : N.FP) : f.range.quotient.FP :=
  .of_surj_qc f.range.mkQ f.range.mkQ_surjective hN (.coker f hM hN.qc)

end ModSh
end OAI.NumberTheory.Transcendence
