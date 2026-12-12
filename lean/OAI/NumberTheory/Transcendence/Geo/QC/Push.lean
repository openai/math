module

public import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
public import OAI.NumberTheory.Transcendence.Geo.ModSh.PushTop
public import OAI.NumberTheory.Transcendence.Geo.ModSh.BC
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Pushforward, pullback and coherence

* Preservation wrappers for pullbacks (`Map.IsBC.qc`, etc.).
* Scheme pushforward preserves quasi-coherence for qcqs morphisms;
  coherence for finite morphisms.
* Commuting pullback with pushforward along a closed embedding (a
  pointwise base-change criterion).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh
namespace Map

section pull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) S R}
variable {u : Map φ N M}

lemma isPullOn (u : Map φ N M) {W : Set X}
    (hu : ∀ x ∈ W, OAI.NumberTheory.Transcendence.IsBC (φ x) (u x)) :
    N.IsPullOn M W f (fun x => φ x) (fun x => u x) where
  continuousAt _ _ := f.continuous.continuousAt
  map_zero _ := map_zero _
  regAt_ring _ _ hs := φ.regAt hs
  regAt _ _ hs := u.regAt hs
  bc x hx := ⟨φ x, rfl, hu x hx⟩

namespace IsBC

lemma isPullOn (h : u.IsBC) :
    N.IsPullOn M Set.univ f (fun x => φ x) (fun x => u x) :=
  u.isPullOn fun _ _ => h _

lemma action (h : u.IsBC) : N.action.IsPull M.action φ u.ab := h

lemma qc (h : u.IsBC) (hN : N.QC) : M.QC :=
  fun _ => h.isPullOn.qcAt univ_mem (hN _)

lemma ft (h : u.IsBC) (hN : N.FT) : M.FT :=
  fun _ => h.isPullOn.ftAt univ_mem (hN _)

lemma fp (h : u.IsBC) (hN : N.FP) : M.FP :=
  fun _ => h.isPullOn.fpAt univ_mem (hN _)

lemma vb (h : u.IsBC) (hN : N.VB) : M.VB :=
  fun _ => h.isPullOn.vbAt univ_mem (hN _)

end IsBC

namespace IsPush

lemma eq_raw (h : u.IsPush) {V : Set Y} (ho : IsOpen V) {s t : N.Raw}
    (hs : N.RegOn V s) (ht : N.RegOn V t)
    (e : ∀ x, f x ∈ V → u.rawMap s x = u.rawMap t x) :
    ∀ y ∈ V, s y = t y := by
  have : hs.sec = ht.sec :=
    (h.bijective_app ⟨V,ho⟩).injective (by ext x hx; exact e x hx.down)
  exact fun y hy => congrArg (fun w => w y ⟨hy⟩) this

lemma surj_raw (h : u.IsPush) {V : Set Y} (ho : IsOpen V) {t : M.Raw}
    (ht : M.RegOn (f ⁻¹' V) t) :
    ∃ s : N.Raw, N.RegOn V s ∧ ∀ x, f x ∈ V → u.rawMap s x = t x := by
  obtain ⟨s,hs⟩ := (h.bijective_app ⟨V,ho⟩).surjective ht.sec
  refine ⟨s.extend, s.regOn_extend, fun x hx => ?_⟩
  change u x (s.extend (f x)) = t x
  rw [s.extend_of_mem hx]
  exact congrArg (fun w => w x ⟨hx⟩) hs

lemma extends_of_local (h : u.IsPush) {V : Set Y} (ho : IsOpen V)
    (hl : ∀ x, IsLocalHom (φ x)) {a : S.Raw} (ha : S.RegOn V a)
    (he : M.Extends (f ⁻¹' V) (φ.rawMap a)) :
    N.Extends V a := by
  have hv : IsOpen {y ∈ V | IsUnit (a y)} :=
    isOpen_iff_mem_nhds.mpr fun y hy =>
      inter_mem (ho.mem_nhds hy.1) ((ha hy.1).eventually_isUnit hy.2)
  constructor
  · intro s hs hs'
    obtain ⟨n,hn⟩ := he.kill (u.regOn hs) fun x hx hu => by
      change u x (s (f x)) = 0
      rw [hs' _ hx ((hl x).map_nonunit _ hu), map_zero]
    refine ⟨n, h.eq_raw ho ((ha.pow n).smul hs) (N.regOn_zero V) fun x hx => ?_⟩
    change u x ((a (f x))^n • s (f x)) = u x 0
    rw [LinearMap.map_smulₛₗ, map_pow, map_zero]
    exact hn x hx
  · intro s hs
    obtain ⟨n,t,ht,ht'⟩ := he.extend (s := u.rawMap s) fun x hx =>
      u.regAt (hs ⟨hx.1, (hl x).map_nonunit _ hx.2⟩)
    obtain ⟨w,hw,hw'⟩ := h.surj_raw ho ht
    refine ⟨n,w,hw,fun y hy hu => h.eq_raw hv (fun _ hz => hw hz.1)
      (((ha.mono (Set.inter_subset_left)).pow n).smul hs) ?_ y ⟨hy,hu⟩⟩
    intro x hx
    rw [hw' x hx.1, ht' x hx.1 (hx.2.map (φ x))]
    change _ = u x ((a (f x))^n • s (f x))
    rw [LinearMap.map_smulₛₗ, map_pow]
    rfl

lemma finite_sec (h : u.IsPush) {V : Opens Y} (hφ : (φ.app V).Finite)
    (hM : Module.Finite (R.Sec (V.comap f)) (M.Sec (V.comap f))) :
    Module.Finite (S.Sec V) (N.Sec V) := by
  let := (φ.app V).toAlgebra
  let := Module.compHom (M.Sec (V.comap f)) (φ.app V)
  have : IsScalarTower (S.Sec V) (R.Sec (V.comap f)) (M.Sec (V.comap f)) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite (S.Sec V) (R.Sec (V.comap f)) := hφ
  have : Module.Finite (S.Sec V) (M.Sec (V.comap f)) :=
    Module.Finite.trans (R.Sec (V.comap f)) _
  let i : N.Sec V →ₗ[S.Sec V] M.Sec (V.comap f) :=
    ⟨(u.app V).toAddMonoidHom, (u.app V).map_smulₛₗ⟩
  exact Module.Finite.equiv (LinearEquiv.ofBijective i (h.bijective_app V)).symm

end IsPush
end pull

namespace IsPush

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {u : Map f.map𝒪 N M}

lemma qc (h : u.IsPush) [QuasiCompact f] [QuasiSeparated f] (hM : M.QC) :
    N.QC := by
  refine qc_iff_secModels.mpr fun V hV => (secModels_iff_extends hV.affineData).mpr
    fun a ha => h.extends_of_local V.isOpen (fun x => inferInstanceAs (IsLocalHom (f.mapOs x))) ha ?_
  exact extends_of_qcAt (f ⁻¹ᵁ V).isOpen (f.isCompact_preimage hV.isCompact)
    (f.isQuasiSeparated_preimage hV.isQuasiSeparated) (fun x _ => hM x) (f.map𝒪.regOn ha)

lemma _root_.AlgebraicGeometry.Scheme.Hom.finite_map𝒪_app (f : X ⟶ Y)
    [IsFinite f] {V : Y.Opens} (hV : IsAffineOpen V) : (f.map𝒪.app V).Finite := by
  have e : f.map𝒪.app V = (X.secEquiv (f ⁻¹ᵁ V)).toRingHom.comp
      ((f.app V).hom.comp (Y.secEquiv V).symm.toRingHom) := by
    exact RingHom.ext fun s => (congrArg (f.map𝒪.app V)
      ((Y.secEquiv V).apply_symm_apply s).symm).trans (f.secEquiv_app V _).symm
  rw [e]
  exact (RingHom.Finite.of_surjective _ (X.secEquiv _).surjective).comp
    ((f.finite_app _ hV).comp (.of_surjective _ (Y.secEquiv _).symm.surjective))

lemma ft (h : u.IsPush) [IsFinite f] (hq : M.QC) (hf : M.FT) : N.FT := by
  refine (h.qc hq).ft_iff.mpr fun V hV =>
    h.finite_sec (f.finite_map𝒪_app hV) ((hq.ft_iff.mp hf) _ ?_)
  exact IsAffineHom.isAffine_preimage V hV

lemma fp (h : u.IsPush) [IsFinite f] [IsLocallyNoetherian Y] (hM : M.FP) :
    N.FP :=
  fp_iff_qc_ft.mpr ⟨h.qc hM.qc, h.ft hM.qc hM.ft⟩

end IsPush

end Map

variable {X Y : Scheme.{0}} {M : ModSh X.𝒪}

lemma QC.pushMod (h : M.QC) (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] :
    (f.map𝒪.pushMod M).QC :=
  (f.map𝒪.isPush_counitMod M).qc h

lemma FP.pushMod (h : M.FP) (f : X ⟶ Y) [IsFinite f] [IsLocallyNoetherian Y] :
    (f.map𝒪.pushMod M).FP :=
  (f.map𝒪.isPush_counitMod M).fp h

end ModSh

namespace IsBC

universe u

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {σ : R →+* S} {τ : A →+* B} {α : R →+* A} {β : S →+* B}
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module A P] [Module B Q]

lemma restrict_pushout_bijective {v : P → Q} (hv : IsBC τ v)
    (h : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom α)
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ))
    (u : M → N) (c : M →ₛₗ[α] P) (d : N →ₛₗ[β] Q)
    (hc : Bijective c) (hd : Bijective d) (e : ∀ x, d (u x) = v (c x)) :
    IsBC σ u := by
  let := Module.compHom P α
  let := Module.compHom Q β
  let c' : M →ₗ[R] P := ⟨c.toAddMonoidHom, c.map_smulₛₗ⟩
  let d' : N →ₗ[S] Q := ⟨d.toAddMonoidHom, d.map_smulₛₗ⟩
  let D := LinearEquiv.ofBijective d' hd
  refine ((of_linearEquiv D.symm).comp ((hv.restrict_pushout h).comp
    ((iff_bijective_id c').mpr hc))).congr rfl ?_
  exact fun x => D.symm_apply_eq.mpr (e x).symm

end IsBC

namespace QC

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {R : RingSh.{0} (TopSite X)} {S : RingSh.{0} (TopSite Y)}
variable {A : RingSh.{0} (TopSite Z)} {B : RingSh.{0} (TopSite W)}
variable {f : C(Y, X)} {i : C(Z, X)} {j : C(W, Y)} {g : C(W, Z)}

/-- A square with closed embeddings as vertical arrows and cartesian
properties for the topology and the stalks. -/
structure ClosedSquare (φ : RingSh.Map (TopSite.map f) R S)
    (α : RingSh.Map (TopSite.map i) R A)
    (β : RingSh.Map (TopSite.map j) S B)
    (ψ : RingSh.Map (TopSite.map g) A B) : Prop where
  left : IsClosedEmbedding i
  right : IsClosedEmbedding j
  sub : f ⁻¹' Set.range i ⊆ Set.range j
  eq : ∀ w, i (g w) = f (j w)
  pushout (w : W) : IsPushout (CommRingCat.ofHom (φ (j w)))
    (CommRingCat.ofHom (α.stalk' (g w) _ (eq w)))
    (CommRingCat.ofHom (β w)) (CommRingCat.ofHom (ψ w))

namespace ClosedSquare
open ModSh

variable {φ : RingSh.Map (TopSite.map f) R S} {α : RingSh.Map (TopSite.map i) R A}
  {β : RingSh.Map (TopSite.map j) S B} {ψ : RingSh.Map (TopSite.map g) A B}
variable (h : ClosedSquare φ α β ψ)
include h


lemma geo :
    (TopSite.map i).comp (TopSite.map g) = (TopSite.map f).comp (TopSite.map j) := by
  rw [← TopSite.map_comp, ← TopSite.map_comp]
  exact congrArg _ (ContinuousMap.ext h.eq)

lemma raw (s : R.Raw) : β.rawMap (φ.rawMap s) = ψ.rawMap (α.rawMap s) := by
  funext w
  refine (CategoryTheory.congr_fun (h.pushout w).w (s (f (j w)))).trans ?_
  refine congrArg (ψ w) ?_
  suffices ∀ x (e : i (g w) = x), α.stalk' (g w) x e (s x) = α.rawMap s (g w) from this _ _
  rintro _ rfl
  rfl

variable {M : ModSh R} {N : ModSh S} {P : ModSh A} {Q : ModSh B}

/-- Under pushforward, pullback is preserved. -/
lemma bc (u : Map φ M N) {c : Map α M P} {d : Map β N Q} {v : Map ψ P Q}
    (hc : c.IsPush) (hd : d.IsPush) (hv : v.IsBC)
    (e : ∀ s, d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s)) :
    u.IsBC := by
  obtain ⟨bc₁,bc₂⟩ := (Map.isPush_iff_isClosedEmbedding h.left).mp hc
  obtain ⟨bd₁,bd₂⟩ := (Map.isPush_iff_isClosedEmbedding h.right).mp hd
  intro y
  by_cases hy : y ∈ Set.range j
  case neg =>
    have := bd₂ y hy
    have := bc₂ (f y) (fun e => hy (h.sub e))
    exact IsBC.of_subsingleton _ _
  obtain ⟨w,rfl⟩ := hy
  have hb : ∀ x (e : i (g w) = x), Bijective (c.stalk' (g w) x e) := by
    rintro _ rfl
    exact bc₁ (g w)
  refine (hv w).restrict_pushout_bijective (h.pushout w) _ _ (d w)
    (hb _ (h.eq w)) (bd₁ w) (fun x => ?_)
  exact ((d.comp u).stalk'_eq_of_rawMap (v.comp c) e w (f (j w)) rfl (h.eq w) x).trans
    (v.comp_stalk'_apply c w _ _ rfl (h.eq w) x)

/-- Produce the pullback arrow on pushforwards. -/
lemma exists_bc {c : Map α M P} {d : Map β N Q} {v : Map ψ P Q}
    (hc : c.IsPush) (hd : d.IsPush) (hv : v.IsBC) :
    ∃ u : Map φ M N, u.IsBC ∧ ∀ s, d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s) := by
  let z := v.compAs c (β.comp φ) h.geo h.raw
  let u := hd.liftMap z
  have e (s) : d.rawMap (u.rawMap s) = v.rawMap (c.rawMap s) :=
    (show d.rawMap (u.rawMap s) = z.rawMap s from funext fun w => hd.liftMap_apply _ _ _).trans
      (v.compAs_rawMap_apply c _ _ _ _)
  exact ⟨u, h.bc u hc hd hv e, e⟩

end ClosedSquare
end QC
end OAI.NumberTheory.Transcendence
