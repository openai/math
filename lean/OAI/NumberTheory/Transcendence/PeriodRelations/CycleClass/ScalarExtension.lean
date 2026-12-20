module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.CrystallineExtension
public import OAI.NumberTheory.Transcendence.LinearAlgebra.BCCancel

import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Extension of coefficients

Total cohomology under scalar extension. The comparison of cycles
is automatic from first Chern classes (using `CompareChern`). We
also state invariance of `Strong` across scalar extensions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v

namespace Coh

section

variable {k k' R S : Type} [CommRing k] [CommRing k'] [CommRing R] [CommRing S]
variable {H : Coh.{u} k R} {K : Coh.{v} k' S}
variable {X : SchFT k} {Y : SchFT k'}
variable {σ : R →+* S} (f : ∀ i : ℤ, H.g X i →ₛₗ[σ] K.g Y i)

def mapTotalₛₗ : H.Total X →ₛₗ[σ] K.Total Y where
  __ := mapTotal (fun i => (f i).toAddMonoidHom)
  map_smul' a x := by
    apply Total.ext
    intro i
    change K.proj Y i (mapTotal _ (a • x)) =
      K.proj Y i (σ a • mapTotal (fun i => (f i).toAddMonoidHom) x)
    rw [map_smul (K.proj Y i), proj_mapTotal, proj_mapTotal, map_smul]
    exact (f i).map_smul' ..

@[simp] lemma mapTotalₛₗ_incl (i : ℤ) (x : H.g X i) :
    mapTotalₛₗ f (H.incl X i x) = K.incl Y i (f i x) :=
  mapTotal_incl (fun i => (f i).toAddMonoidHom) x

@[simp] lemma proj_mapTotalₛₗ (i : ℤ) (x : H.Total X) :
    K.proj Y i (mapTotalₛₗ f x) = f i (H.proj X i x) :=
  proj_mapTotal (fun i => (f i).toAddMonoidHom) i x

lemma isBC_mapTotalₛₗ (h : ∀ i, IsBC σ (f i)) :
    IsBC σ (mapTotalₛₗ f) := by
  let := σ.toAlgebra
  let (i : ℤ) := Module.compHom (K.g Y i) σ
  have (i : ℤ) : IsScalarTower R S (K.g Y i) :=
    ⟨fun a b x => mul_smul (σ a) b x⟩
  let g (i : ℤ) : H.g X i →ₗ[R] K.g Y i :=
    { (f i).toAddMonoidHom with map_smul' := (f i).map_smul' }
  have hb (i : ℤ) : IsBaseChange S (g i) := IsBC.isBaseChange (h i)
  exact (IsBaseChange.directSum hb).isBC

end

section Extension

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S}
variable {σ : R →+* S} {good : SchFT k → Prop}
variable (e : H.Ext K σ good) {X Y : SchFT k}

namespace Ext

variable (hx : good X)

lemma maps : Maps (fun i => (e.map hx i).toAddMonoidHom) where
  one := e.one hx
  cup := e.cup hx

def total : H.Total X →ₛₗ[σ] K.Total X := mapTotalₛₗ (e.map hx)

@[simp] lemma total_incl (i : ℤ) (x : H.g X i) :
    e.total hx (H.incl X i x) = K.incl X i (e.map hx i x) :=
  mapTotalₛₗ_incl ..

@[simp] lemma proj_total (i : ℤ) (x : H.Total X) :
    K.proj X i (e.total hx x) = e.map hx i (H.proj X i x) :=
  proj_mapTotalₛₗ ..

@[simp] lemma total_one : e.total hx 1 = 1 := (e.maps hx).mapTotal_one

lemma total_mul (x y : H.Total X) :
    e.total hx (x * y) = e.total hx x * e.total hx y :=
  (e.maps hx).mapTotal_mul ..

lemma total_pow (x : H.Total X) (n : ℕ) :
    e.total hx (x ^ n) = e.total hx x ^ n :=
  map_pow (e.maps hx).mapTotalHom ..

lemma total_pull (hy : good Y) (f : X ⟶ Y) (x : H.Total Y) :
    e.total hx (H.pullTotal f x) = K.pullTotal f (e.total hy x) := by
  ext i
  rw [proj_total, proj_pullTotal, proj_pullTotal, proj_total, e.pull hx hy]

lemma isBC_total : IsBC σ (e.total hx) := isBC_mapTotalₛₗ _ (e.isBC hx)

/-! ## Rescaling by degree (e.g. for two choices of generator on the projective line) -/

def rescale (a : Sˣ) : H.Ext K σ good where
  map hx i := (a^i : Sˣ).val • e.map hx i
  one hx := by simpa using e.one hx
  pull hx hy _ _ _ := by simp [e.pull hx hy]
  cup hx i j n t x y := by
    dsimp
    rw [e.cup]
    subst n
    rw [zpow_add, Units.val_mul, mul_smul,
      map_smul _ ((a^i : Sˣ).val), LinearMap.smul_apply, map_smul]
  isBC {X} hx i :=
    (IsBC.of_linearEquiv (LinearEquiv.smulOfUnit (a^i) : K.g X i ≃ₗ[S] _)).comp (e.isBC hx i)

@[simp] lemma rescale_map (a : Sˣ) (i : ℤ) :
    (e.rescale a).map hx i = (a^i : Sˣ).val • e.map hx i := rfl

end Ext

end Extension

variable {k R S : Type}

section

variable [CommRing k] [CommRing R] [CommRing S] {H : Coh.{u} k R} {K : Coh.{v} k S}
variable {c : H.C1} {d : K.C1}
variable {good : SchFT k → Prop} {X : SchFT k}

/-- Compatibility of (integral) power sums across a comparison. -/
lemma compare_psum [CompareChern.{u,v}] (h : H.Splitting c good) (g : K.Splitting d good)
    (f : ∀ {X}, good X → ∀ i, H.g X i →+ K.g X i)
    (hm : ∀ {X} (hx : good X), Maps (f hx))
    (hp : ∀ {X Y} (hx : good X) (hy : good Y) (a : X ⟶ Y) (i) (x),
      f hx i (H.pull a i x) = K.pull a i (f hy i x))
    (hc : ∀ {X} (hx : good X) (L), f hx 2 (c X L) = d X L)
    (hx : good X) (i : ℕ) (x : K0 X.X) :
    f hx _ (H.psum c X i x) = K.psum d X i x := by
  suffices ComparesPowers c d X (𝟙 X.X) (𝟙 X.X) i (f hx _) by
    simpa only [K0.pull_id] using CompareChern.psum this (h.qp hx) h g hx hx x
  intro T a _ _
  have ht := h.stable hx a
  have sq : IsPullback a.hom (𝟙 _) (𝟙 _) a.hom := .of_vert_isIso ⟨by simp⟩
  refine ⟨T,a,𝟙 _,T,a,𝟙 _,f ht _,sq,sq,hp ht hx a _,fun _ => ?_⟩
  rw [(hm ht).pow, hc]

end

namespace Ext

variable [Field k] [Field R] [Field S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S} {σ : R →+* S}
variable {c : H.C1} {d : K.C1}
variable {e : H.Ext K σ SP}
variable {X : SchFT k}

/-- Scalar extension reflects the projective bundle formula. -/
lemma pbf_iff (hc : e.WithC1 c d) : H.BundleFormula c SP ↔ K.BundleFormula d SP := by
  refine ⟨e.pbf hc, fun g => ?_⟩
  exact {
    pull_id hx i := by
      ext x
      apply (e.isBC hx i).field_injective
      rw [e.pull hx hx, g.pull_id hx]
      rfl
    pull_comp hx hy hz f f' i := by
      ext x
      apply (e.isBC hx i).field_injective
      simp only [e.pull hx hz, LinearMap.comp_apply, e.pull hx hy, e.pull hy hz,
        g.pull_comp hx hy hz]
    pull_one hx hy f := by
      apply (e.isBC hx _).field_injective
      rw [e.pull hx hy, e.one, e.one, g.pull_one hx hy]
    pull_cup hx hy f _ _ _ _ _ _ := by
      apply (e.isBC hx _).field_injective
      simp only [e.cup, e.pull hx hy, g.pull_cup hx hy]
    iso hx _ _ iso := by
      apply (e.isBC hx _).field_injective
      rw [hc, hc, g.iso hx iso]
    mul hx _ _ := by
      apply (e.isBC hx _).field_injective
      rw [hc, map_add, hc, hc, g.mul hx]
    pull hx hy f L := by
      apply (e.isBC hx _).field_injective
      rw [e.pull hx hy, hc, hc, g.pull hx hy]
    neg hx i hi := by
      have := g.neg hx hi
      exact (e.isBC hx i).field_injective.subsingleton
    partition hx ι _ U hu f hf i := by
      let b := IsBC.pi (fun t => e.isBC (hu t) i)
      exact ((e.isBC hx i).map_bijective_iff (a := LinearMap.pi fun t => H.pull (f t) i)
        (b := LinearMap.pi fun t => K.pull (f t) i) (g := b.linearMap) b fun x =>
        funext fun t => (e.pull (hu t) hx (f t) i x).symm).mp (g.partition hx hu f hf i)
    pbf {X P} hx hp π {n L} h i := by
      let b := IsBC.pi (fun j : Fin n => e.isBC hx (i-2*j.val))
      refine (IsBC.map_bijective_iff (f := b.linearMap) b (e.isBC hp i) ?_).mp
        (g.pbf hx hp π h i)
      intro x
      simp only [pbfMap_apply, map_sum, e.cup, e.pow, hc hp, e.pull hp hx]
      rfl
  }

namespace WithC1

variable [CompareChern.{u,v}] (hc : e.WithC1 c d) (h : H.BundleFormula c SP)
include hc h

lemma ch (hx : SP X) (i : ℕ) (x : K0 X.X) :
    e.map hx _ (H.ch c X i x) = K.ch d X i x := by
  rw [ch_apply, ch_apply, map_smulₛₗ, map_inv₀, map_natCast]
  congr 1
  exact compare_psum h.splitting (e.pbf hc h).splitting
    (fun hx i => (e.map hx i).toAddMonoidHom) (fun hx => e.maps hx)
    (fun hx hy => e.pull hx hy) hc _ _ _

lemma cycle (hx : SP X) (i : ℕ) (Z) :
    e.map hx _ (H.cycle c X i Z) = K.cycle d X i Z :=
  hc.ch h hx i _

lemma totalCycle (hx : SP X) (i : ℕ) (Z) :
    e.total hx (H.totalCycle c X i Z) = K.totalCycle d X i Z := by
  rw [← incl_cycle, total_incl, hc.cycle h, incl_cycle]

lemma prime (hx : SP X) (x : X.X) :
    e.total hx (H.prime c X x) = K.prime d X x :=
  hc.totalCycle h hx _ _

lemma mem_classes_iff (hx : SP X) (i : ℕ) (x) :
    e.map hx _ x ∈ K.classes (K.cycle d) X i ↔ x ∈ H.classes (H.cycle c) X i := by
  rw [mem_classes, mem_classes]
  refine exists_congr fun _ => and_congr Iff.rfl (exists_congr fun _ => ?_)
  rw [← hc.cycle h hx, ← map_nsmul]
  exact (e.isBC hx _).field_injective.eq_iff

variable [CharZero S]

lemma image_classes (hx : SP X) (i : ℕ) :
    Set.image (e.map hx (2*i)) (H.classes (H.cycle c) X i) =
      K.classes (K.cycle d) X i := by
  ext y
  constructor
  · rintro ⟨x,hx',rfl⟩; exact (hc.mem_classes_iff h hx i x).mpr hx'
  · intro hy
    suffices y ∈ Set.range (e.map hx _) by
      obtain ⟨x,rfl⟩ := this
      exact ⟨x, (hc.mem_classes_iff h hx i x).mp hy, rfl⟩
    obtain ⟨n,hn,Z,hZ⟩ := hy
    refine ⟨(n : R)⁻¹ • H.cycle c X i Z, ?_⟩
    rw [map_smulₛₗ, map_inv₀, map_natCast, hc.cycle h, hZ,
      ← Nat.cast_smul_eq_nsmul S, inv_smul_smul₀ (show (n:S) ≠ 0 by exact_mod_cast hn.ne')]

lemma image_alg (hx : SP X) :
    Set.image (e.total hx) (H.alg (H.cycle c) X) =
      K.alg (K.cycle d) X := by
  ext y
  constructor
  · rintro ⟨x,hx',rfl⟩
    refine algInduction x hx' ?_ ?_
    · intro i x ih
      rw [total_incl]
      exact incl_mem_alg ((hc.mem_classes_iff h hx i x).mpr ih)
    · intro x y _ _ ih jh; rw [map_add]; exact AddSubgroup.add_mem _ ih jh
  · intro hy
    refine algInduction y hy ?_ ?_
    · intro i x ih
      have hs := hc.image_classes h hx i
      obtain ⟨x,hx',rfl⟩ := hs.ge ih
      exact ⟨_, incl_mem_alg hx', e.total_incl hx _ x⟩
    · rintro _ _ _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩
      exact ⟨x+y, AddSubgroup.add_mem _ a b, map_add _ _ _⟩

lemma mem_alg_iff (hx : SP X) (x) :
    e.total hx x ∈ K.alg (K.cycle d) X ↔ x ∈ H.alg (H.cycle c) X := by
  change _ ∈ (K.alg _ X : Set (K.Total X)) ↔ _
  rw [← hc.image_alg h hx]
  exact (e.isBC_total hx).field_injective.mem_set_image

end WithC1
end Ext
end Coh

class ScalarThm : Prop where
  strong {k R S : Type} [Field k] [IsAlgClosed k] [Field R] [CharZero R] [Field S] [CharZero S]
      {H : Coh.{u} k R} {K : Coh.{v} k S} {σ : R →+* S} {e : H.Ext K σ SP}
      {c : H.C1} {d : K.C1} (hc : e.WithC1 c d) :
    (∃ t, H.Strong c t) ↔ (∃ u, K.Strong d u)
  trace {k R S : Type} [Field k] [IsAlgClosed k] [Field R] [CharZero R] [Field S] [CharZero S]
      {H : Coh.{u} k R} {K : Coh.{v} k S} {σ : R →+* S} {e : H.Ext K σ SP}
      {c : H.C1} {d : K.C1} (hc : e.WithC1 c d)
      {t : H.Trace} {u : K.Trace} (h : H.Strong c t) (g : K.Strong d u)
      {X} (hx : SP X) (x : H.Total X) :
    u X (e.total hx x) = σ (t X x)

namespace Coh

variable {k R : Type} [Field k] [IsAlgClosed k] [Field R] [CharZero R]
variable {H : Coh.{u} k R} {c : H.C1} {t : H.Trace}
variable {X Y : SchFT k}

variable {S : Type} [Field S] [CharZero S]

namespace Ext.WithC1

variable [ScalarThm.{u,v}]
variable {K : Coh.{v} k S} {σ : R →+* S} {e : H.Ext K σ SP}
variable {d : K.C1} {u : K.Trace}
variable (hc : e.WithC1 c d)
include hc

lemma strong (h : H.Strong c t) :
    K.Strong d (K.canonicalTrace d) := by
  obtain ⟨_,hu⟩ := (ScalarThm.strong hc).mp ⟨t,h⟩
  exact K.strong_canonical d hu

lemma strong_of (g : K.Strong d u) :
    H.Strong c (H.canonicalTrace c) := by
  obtain ⟨_,ht⟩ := (ScalarThm.strong hc).mpr ⟨u,g⟩
  exact H.strong_canonical c ht

variable (h : H.Strong c t) (g : K.Strong d u)
include h g

lemma trace (hx : SP X) (x : H.Total X) : u X (e.total hx x) = σ (t X x) :=
  ScalarThm.trace hc h g hx x

lemma total_push (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (x : H.Total X) :
    e.total hy (H.push t f x) = K.push u f (e.total hx x) := by
  apply g.toDuality.ext_left hy
  intro y
  induction y using (e.isBC_total hy).induction with
  | add _ _ a b => simp only [mul_add, map_add, a, b]
  | smul =>
    simp only [mul_smul_comm, map_smul]
    rw [← total_mul, hc.trace h g, h.toDuality.trace_push_mul hy,
        g.toDuality.trace_push_mul hy, ← e.total_pull hx hy, ← total_mul, hc.trace h g]

end Ext.WithC1

lemma Strong.extend [ScalarThm.{u,u}] (h : H.Strong c t) (σ : R →+* S) :
    (H.extend σ).Strong (H.extendC1 σ c) ((H.extend σ).canonicalTrace (H.extendC1 σ c)) :=
  Ext.WithC1.strong (H.extIncl_withC1 σ SP c) h

end Coh

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
