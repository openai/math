module

public import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Base change on sections

* `ModSh.Map.isBC_app_affine`: base change on modules of sections
  over affine opens, for arbitrary base change of affine base.
* `ModSh.Map.isBC_app_flat`, `ModSh.Map.isBC_sections_flat`: flat
  base change for sections of a quasi-coherent module over qcqs.
* `ModSh.FlatOver`, including flatness of sections over affine opens.
* `QC.mv_binary`: induction on a qcqs open.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace IsBC

universe u

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]

/-- For a pushout square with top map `σ` and bottom map `τ`,
base change along `τ` implies base change along `σ`. -/
lemma restrict_pushout {σ : R →+* S} {τ : A →+* B} {α : R →+* A} {β : S →+* B}
    {i : M → N} (hi : IsBC τ i)
    (h : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom α)
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ)) :
    letI := Module.compHom M α
    letI := Module.compHom N β
    IsBC σ i := by
  let := σ.toAlgebra
  let := α.toAlgebra
  let := β.toAlgebra
  let := τ.toAlgebra
  let := (β.comp σ).toAlgebra
  have : IsScalarTower R S B := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower R A B := .of_algebraMap_eq (fun r =>
    CategoryTheory.congr_fun h.w r)
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp h
  let := Module.compHom M α
  let := Module.compHom N β
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have : IsScalarTower S B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

  change IsBC (algebraMap A B) i at hi
  apply IsBC.of_equiv ((Algebra.IsPushout.cancelBaseChange R S A B M).symm.trans
      (hi.equiv.restrictScalars S))
  intro x
  rw [LinearEquiv.trans_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
  exact hi.equiv_apply _

end IsBC

namespace QC

/-- Mayer–Vietoris induction: a property of open sets, stable under binary gluing
including a hypothesis on the intersection, need only be checked on affines. -/
lemma mv_binary {X : Scheme.{0}} {U : X.Opens} (P : X.Opens → Prop)
    (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    (aff : ∀ V ≤ U, IsAffineOpen V → P V)
    (sup : ∀ V W : X.Opens, P V → P W → P (V ⊓ W) → P (V ⊔ W)) : P U := by
  have aux (D : X.Opens) (d : D ≤ U) (a : IsAffineOpen D)
      (V : X.Opens) (c : IsCompact (V : Set X)) :
      V ≤ D → ∀ W ≤ D, IsAffineOpen W → P (V ⊓ W) := by
    refine compact_open_induction_on V c ?_ ?_
    · intro _ W _ _
      rw [bot_inf_eq]
      exact aff _ bot_le (isAffineOpen_bot _)
    · rintro V _ ⟨B, b⟩ ih h W w hw
      change V ⊔ B ≤ D at h
      change P ((V ⊔ B) ⊓ W)
      obtain ⟨v, bD⟩ := sup_le_iff.mp h
      have hb : IsAffineOpen (B ⊓ W) :=
        (isAffineHom_diagonal_iff (f := 𝟙 X)).mp inferInstance D a B bD W w b hw
      have le := (inf_le_left (b := W)).trans bD
      rw [inf_sup_right]
      refine sup _ _ (ih v _ w hw) (aff _ (le.trans d) hb) ?_
      rw [inf_assoc, inf_eq_right.mpr (inf_le_right (a := B))]
      exact ih v _ le hb
  suffices ∀ V : X.Opens, IsCompact (V : Set X) → V ≤ U → P V from this U hc le_rfl
  intro V c
  refine compact_open_induction_on V c (fun _ => aff _ bot_le (isAffineOpen_bot _)) ?_
  rintro V c ⟨W, a⟩ ih h
  obtain ⟨v, w⟩ := sup_le_iff.mp (show V ⊔ W ≤ U from h)
  apply sup V W (ih v) (aff W w a)
  have hc' : IsCompact ((V ⊓ W : X.Opens) : Set X) :=
    hs _ _ v V.isOpen c w W.isOpen a.isCompact
  simpa only [inf_assoc, inf_idem] using aux W w a _ hc' inf_le_right W le_rfl a

end QC

variable {A B : Type} [CommRing A] [CommRing B]

namespace QC
variable {X Y : Scheme.{0}} {U : X.Opens}
variable {σ : A →+* B} {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {p : Y ⟶ X}

private lemma commute_spSec (f : X ⟶ Sp A) (U : X.Opens) :
    f.appLE ⊤ U le_top ≫ (X.secEquiv U).toCommRingCatIso.hom =
      (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom (f.spSec U) := by
  apply ConcreteCategory.hom_ext
  intro a
  change X.secEquiv U _ = f.spSec U (Sp.global.symm a)
  rw [Scheme.Hom.spSec_eq, RingEquiv.apply_symm_apply]
  rfl

lemma affine_base_change (h : IsPullback p g f (Sp.map σ)) (hU : IsAffineOpen U) :
    IsAffineOpen (p ⁻¹ᵁ U) :=
  letI : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  IsAffineHom.isAffine_preimage U hU

lemma isPushoutSp (h : IsPullback p g f (Sp.map σ)) (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom (f.spSec U))
      (CommRingCat.ofHom (g.spSec (p ⁻¹ᵁ U))) (CommRingCat.ofHom (p.map𝒪.app U)) := by
  have po := (isIso_pushoutSection_iff h (UT := ⊤) (US := ⊤) (UX := U) le_top le_top
    (UY := p ⁻¹ᵁ U) (by simp)).mp
    (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hU)

  refine po.flip.of_iso (Scheme.ΓSpecIso (.of A)) (Scheme.ΓSpecIso (.of B))
    (X.secEquiv U).toCommRingCatIso (Y.secEquiv (p ⁻¹ᵁ U)).toCommRingCatIso
    ?_ (commute_spSec _ _) (commute_spSec _ _) ?_
  · rw [show (Sp.map σ).appLE ⊤ ⊤ le_top = _ from
        (Sp.map σ).appLE_eq_app (U := ⊤)]
    exact Scheme.ΓSpecIso_naturality _
  · rw [p.appLE_eq_app]
    exact ConcreteCategory.hom_ext _ _ (p.secEquiv_app U)

end QC

/-! ### The first part of Mayer–Vietoris -/

lemma Sheets.glue_two {T : Type} [TopologicalSpace T] {F : T → Type*} [∀ x, Zero (F x)]
    {a : TopSheets F} {U V : Opens T} (s : a.Sec U) (t : a.Sec V)
    (h : ∀ x (hx : x ∈ U) (hy : x ∈ V), s x ⟨hx⟩ = t x ⟨hy⟩) :
    ∃ w : a.Sec (U ⊔ V), w.res (homOfLE le_sup_left) = s ∧ w.res (homOfLE le_sup_right) = t := by
  classical
  let r (x : T) := if x ∈ U then s.extend x else t.extend x
  have hs (x : T) (hx : x ∈ U) : r x = s.extend x := ite_eq_left hx
  have ht (x : T) (hx : x ∈ V) : r x = t.extend x := by
    by_cases hx' : x ∈ U
    · rw [hs x hx', s.extend_of_mem hx', t.extend_of_mem hx]; exact h x _ _
    exact ite_eq_right hx'
  have hr : a.RegOn ((U ⊔ V : Opens T) : Set T) r := by
    rintro x (hx | hx)
    · exact (s.regOn_extend hx).congr ((U.isOpen.eventually_mem hx).mono
        fun y hy => (hs y hy).symm)
    · exact (t.regOn_extend hx).congr ((V.isOpen.eventually_mem hx).mono
        fun y hy => (ht y hy).symm)
  refine ⟨a.mkSec _ hr.good, ?_, ?_⟩
  · ext x hx; exact (hs x hx.down).trans (s.extend_of_mem hx.down)
  · ext x hx; exact (ht x hx.down).trans (t.extend_of_mem hx.down)

namespace QC.MV

variable {T : Type} [TopologicalSpace T] (F : AbSh (TopSite T))
variable (A) [F.Scalar A]

def restr {V U : Opens T} (e : V ≤ U) : F.Sec U →ₗ[A] F.Sec V where
  toFun s := s.res (homOfLE e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def glue (U V : Opens T) : F.Sec (U ⊔ V) →ₗ[A] F.Sec U × F.Sec V :=
  (restr A F le_sup_left).prod (restr A F le_sup_right)

def diff (U V : Opens T) : F.Sec U × F.Sec V →ₗ[A] F.Sec (U ⊓ V) :=
  (restr A F inf_le_left).comp (LinearMap.fst ..) -
  (restr A F inf_le_right).comp (LinearMap.snd ..)

lemma glue_inj (U V : Opens T) : Injective (glue A F U V) := by
  intro s t h
  ext x hx
  rcases hx.down with hx' | hx'
  · exact congrArg (fun w => w.1 x ⟨hx'⟩) h
  · exact congrArg (fun w => w.2 x ⟨hx'⟩) h

lemma glue_exact (U V : Opens T) : Exact (glue A F U V) (diff A F U V) := by
  intro w
  change restr A F (show U ⊓ V ≤ U from inf_le_left) w.1 - restr A F inf_le_right w.2 = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro h
    obtain ⟨s,h₁,h₂⟩ := Sheets.glue_two w.1 w.2 fun x hx hy =>
      congrArg (fun s : F.Sec (U ⊓ V) => s x ⟨hx,hy⟩) h
    exact ⟨s, Prod.ext h₁ h₂⟩
  · rintro ⟨s,rfl⟩; rfl

/-- Sections on `⊤`. -/
def all : F.Sections ≃ₗ[A] F.Sec ⊤ where
  toFun s := F.sheets.mkSec _ (s.isGlobal _)
  invFun s := F.sheets.mkGlobal (fun x => s x ⟨trivial⟩)
    (Sheets.global_of_regAt fun _ =>
      (s.regOn_extend trivial).congr (Eventually.of_forall fun _ => s.extend_of_mem trivial))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end QC.MV

/-! ### Base change on sections -/

namespace ModSh.Map
open OAI.NumberTheory.Transcendence.QC

variable {X Y : Scheme.{0}} {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
variable {σ : A →+* B} {f : X ⟶ Sp A} {g : Y ⟶ Sp B} {p : Y ⟶ X}

/-- For a commutative square, semilinearity on sections over opens. -/
def spApp (w : p ≫ f = g ≫ Sp.map σ) (u : Map p.map𝒪 M N) (U : X.Opens) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
    M.Sec U →ₛₗ[σ] N.Sec (p ⁻¹ᵁ U) :=
  letI := Module.compHom (M.Sec U) (f.spSec U)
  letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
  { (u.app U).toAddMonoidHom with
    map_smul' := fun a s => by
      ext y hy
      change u y ((f.spSections a) (p y) () • s (p y) ⟨hy.down⟩) =
        g.spSections (σ a) y () • u y (s (p y) ⟨hy.down⟩)
      rw [LinearMap.map_smulₛₗ, (Scheme.Hom.liesOver_spSections w).stalk] }

/-- Base change on affine sections for any base change of affine base. -/
lemma isBC_app_affine (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    {U : X.Opens} (hU : IsAffineOpen U)
    (hm : ∀ x ∈ U, M.QCAt x) (hu : ∀ y, p y ∈ U → IsBC (p.map𝒪 y) (u y)) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
    IsBC σ (show M.Sec U → N.Sec (p ⁻¹ᵁ U) from u.app U) :=
  have hc := ((secModels_iff_qcAt hU).mpr hm).isBC_appLE
    (affine_base_change h hU).affineData u le_rfl hu
  IsBC.restrict_pushout hc (isPushoutSp h hU)

/-- Base change on sections over any qcqs open. -/
lemma isBC_app_flat (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    (hσ : σ.Flat) {U : X.Opens}
    (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    (hm : ∀ x ∈ U, M.QCAt x) (hu : ∀ y, p y ∈ U → IsBC (p.map𝒪 y) (u y)) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    letI := Module.compHom (N.Sec (p ⁻¹ᵁ U)) (g.spSec (p ⁻¹ᵁ U))
    IsBC σ (show M.Sec U → N.Sec (p ⁻¹ᵁ U) from u.app U) := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  let i (V : X.Opens) : M.ab.Sec V →ₛₗ[σ] N.ab.Sec (p ⁻¹ᵁ V) := u.spApp h.w V
  refine mv_binary (fun V => IsBC σ (i V)) hc hs ?_ ?_
  · intro V le a
    exact u.isBC_app_affine h a (fun x hx => hm _ (le hx)) (fun y hy => hu _ (le hy))
  intro V W hV hW hVW
  let P := p ⁻¹ᵁ V
  let Q := p ⁻¹ᵁ W
  let j : M.ab.Sec V × M.ab.Sec W →ₛₗ[σ] N.ab.Sec P × N.ab.Sec Q :=
    (hV.prod hW).linearMap
  refine IsBC.of_left_exact (MV.glue A M.ab V W) (MV.diff A M.ab V W)
    (MV.glue B N.ab P Q) (MV.diff B N.ab P Q) (i _) j (i (V ⊓ W))
    hσ (fun _ => rfl) ?_ (MV.glue_exact _ _ _ _) (MV.glue_inj _ _ _ _)
    (MV.glue_exact _ _ _ _) (MV.glue_inj _ _ _ _) (hV.prod hW) hVW
  intro w
  ext y hy
  exact (map_sub (u y) (w.1 (p y) ⟨hy.down.1⟩) (w.2 (p y) ⟨hy.down.2⟩)).symm

/-- Flat base change on global sections. -/
lemma isBC_sections_flat [CompactSpace X] [QuasiSeparatedSpace X]
    (h : IsPullback p g f (Sp.map σ)) (u : Map p.map𝒪 M N)
    (hσ : σ.Flat) (hm : M.QC) (hu : ∀ y, IsBC (p.map𝒪 y) (u y)) :
    letI := Module.compHom M.Sections f.spSections
    letI := Module.compHom N.Sections g.spSections
    IsBC σ u.sections := by
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have top : IsBC σ (show M.ab.Sec ⊤ → N.ab.Sec ⊤ from u.app ⊤) :=
    u.isBC_app_flat h hσ (U := ⊤) isCompact_univ isQuasiSeparated_univ
      (fun _ _ => hm _) (fun _ _ => hu _)
  exact (IsBC.of_linearEquiv (MV.all B N.ab).symm).comp
    (top.comp (IsBC.of_linearEquiv (MV.all A M.ab)))

end ModSh.Map

/-! ### Relative flatness -/

variable {X : Scheme.{0}} {U : X.Opens}

lemma _root_.AlgebraicGeometry.Scheme.Hom.flat_spSec (f : X ⟶ Sp A)
    [Flat f] (hU : IsAffineOpen U) : (f.spSec U).Flat := by
  have e : f.spSec U = (X.secEquiv U).toRingHom.comp
      ((f.appLE ⊤ U le_top).hom.comp Sp.global.toRingHom) :=
    RingHom.ext (f.spSec_eq U)
  rw [e]
  exact ((RingHom.Flat.of_bijective Sp.global.bijective).comp
    (f.flat_appLE (isAffineOpen_top _) hU _)).comp
    (.of_bijective (X.secEquiv U).bijective)

lemma _root_.AlgebraicGeometry.Scheme.Hom.flat_spStalk (f : X ⟶ Sp A)
    [Flat f] (x : X) : (f.spStalk x).Flat := by
  obtain ⟨U,hU,hx,-⟩ := ModSh.exists_affine (x := x) univ_mem
  exact (f.flat_spSec hU).comp (hU.affineData.germ_flat x ⟨hx⟩)

namespace ModSh

/-- Flat over the affine base, stalkwise. -/
def FlatOver (M : ModSh X.𝒪) (f : X ⟶ Sp A) : Prop :=
  ∀ x : X, letI := Module.compHom (M x) (f.spStalk x); Module.Flat A (M x)

variable {M : ModSh X.𝒪} {f : X ⟶ Sp A}

lemma flatOver_of_flat (f : X ⟶ Sp A) [Flat f]
    (h : ∀ x : X, Module.Flat (X.𝒪 x) (M x)) : M.FlatOver f := by
  intro x
  let := (f.spStalk x).toAlgebra
  let := Module.compHom (M x) (f.spStalk x)
  have : IsScalarTower A (X.𝒪 x) (M x) := .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat A (X.𝒪 x) := f.flat_spStalk x
  exact Module.Flat.trans A (X.𝒪 x) (M x)

lemma VB.flatOver (h : M.VB) (f : X ⟶ Sp A) [Flat f] : M.FlatOver f := by
  apply flatOver_of_flat
  intro x
  have := (h x).free
  infer_instance

lemma FlatOver.flat_sec (h : M.FlatOver f) (hq : M.QC) (hu : IsAffineOpen U) :
    letI := Module.compHom (M.Sec U) (f.spSec U)
    Module.Flat A (M.Sec U) := by
  let x (p : Ideal (X.𝒪.Sec U)) [p.IsMaximal] :=
    hu.affineData.toSpec.symm ⟨p, inferInstance⟩
  let := (f.spSec U).toAlgebra
  let := Module.compHom (M.Sec U) (f.spSec U)
  have : IsScalarTower A (X.𝒪.Sec U) (M.Sec U) :=
    .of_algebraMap_smul fun _ _ => rfl
  let (x : X) := Module.compHom (M x) (f.spStalk x)
  let := M.germModule U
  have (x : U) : IsScalarTower A (X.𝒪.Sec U) (M x) :=
    .of_algebraMap_smul fun _ _ => rfl
  have loc (p : Ideal (X.𝒪.Sec U)) [p.IsMaximal] :
      IsLocalizedModule p.primeCompl (M.germLinear U (x p)) := by
    have e : (hu.affineData.toSpec (x p)).asIdeal = p :=
      congrArg PrimeSpectrum.asIdeal (hu.affineData.toSpec.apply_symm_apply _)
    simpa only [e] using (secModels_iff_loc hu.affineData).mp (hq.secModels hu) (x p)
  exact @Module.flat_of_isLocalized_maximal A (X.𝒪.Sec U) _ _ _ (M.Sec U) _ _ _ _
    (fun p _ => M (x p)) _ _ _ _ (fun p _ => M.germLinear U (x p)) loc (fun p _ => h (x p))

end ModSh
end OAI.NumberTheory.Transcendence
