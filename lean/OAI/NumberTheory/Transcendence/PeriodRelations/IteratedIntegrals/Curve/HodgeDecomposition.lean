module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Homology
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Periods
public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Duo.Basic

/-!
# Hodge decomposition on H

Vocabulary and basic facts on Hodge structure and rational
structures on first homology. For Paper 5 (iterated integrals).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Betti Cell
open scoped ComplexConjugate TensorProduct

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  Cell.coh Cell.cohNat
  Curve.Form

variable (Y : Curve)

local notation "ι" => algebraMap qbar ℂ

/-- From algebraic de Rham rows to covectors on H. -/
def drow : (single Y.X).HD 1 →ₛₗ[ι] Module.Dual ℂ (Y.H ℂ) :=
  (Y.kr ℂ).comp ((singleB MixedTate.qfiber ℂ 1 Y.X).toLinearMap.comp
    ((single Y.X).period ι 1))

/-- Rational structures on H. -/
def hDuo : Duo (Y.H ℂ) where
  B := Set.range (Y.hBase ℚ ℂ)
  dR := {x | ∀ t, Y.drow t x ∈ qbar}

/-- Rational homology inside complex. -/
def hRat : Submodule ℚ (Y.H ℂ) := LinearMap.range (Y.hBase ℚ ℂ)

lemma drow_formD (a : Y.Form) : Y.drow (Y.formD a) = Y.per ℂ a := rfl

lemma drow_mem_dual_dR (a : (single Y.X).HD 1) :
    Y.drow a ∈ Y.hDuo.dual.dR :=
  fun _ hx => hx a

lemma per_mem_dual_dR (a : Y.Form) : Y.per ℂ a ∈ Y.hDuo.dual.dR :=
  Y.drow_mem_dual_dR (Y.formD a)

/-- Realized holomorphic subspace. ("Real" here for "realization".) -/
def realHol : Submodule ℂ (Module.Dual ℂ (Y.H ℂ)) :=
  Submodule.span ℂ (Set.range (Y.per ℂ))

lemma per_mem_realHol (a : Y.Form) : Y.per ℂ a ∈ Y.realHol :=
  Submodule.subset_span ⟨a,rfl⟩

def hConjDual : Module.Dual ℂ (Y.H ℂ) →ₗ⋆[ℂ] Module.Dual ℂ (Y.H ℂ) where
  toFun t :=
    { toFun := fun x => conj (t (Y.hConj x))
      map_add' := by simp
      map_smul' := by simp }
  map_add' t u := LinearMap.ext fun x => map_add conj (t (Y.hConj x)) (u (Y.hConj x))
  map_smul' c t := LinearMap.ext fun x => map_mul conj c (t (Y.hConj x))

lemma hConjDual_apply (t : Module.Dual ℂ (Y.H ℂ)) (x : Y.H ℂ) :
    Y.hConjDual t x = conj (t (Y.hConj x)) := rfl

@[simp]
lemma hConjDual_hConjDual (t : Module.Dual ℂ (Y.H ℂ)) :
    Y.hConjDual (Y.hConjDual t) = t :=
  LinearMap.ext fun x => by simp [hConjDual_apply]

/-- Type (0,−1): annihilator of holomorphic forms. -/
def antiSpace : Submodule ℂ (Y.H ℂ) :=
  Y.realHol.dualCoannihilator

lemma mem_antiSpace (x : Y.H ℂ) :
    x ∈ Y.antiSpace ↔ ∀ t ∈ Y.realHol, t x = 0 :=
  Submodule.mem_dualCoannihilator _

/-- Type (−1,0). -/
def holoSpace : Submodule ℂ (Y.H ℂ) := Y.antiSpace.comap Y.hConj

lemma mem_holoSpace (x : Y.H ℂ) :
    x ∈ Y.holoSpace ↔ Y.hConj x ∈ Y.antiSpace := Iff.rfl

open Classical in
/-- Projection to the (0,−1) piece. -/
def hAnti : Module.End ℂ (Y.H ℂ) :=
  if h : IsCompl Y.antiSpace Y.holoSpace then Y.antiSpace.projection Y.holoSpace h else 0

/-- Complex-linear periods. -/
def perExtend : ℂ ⊗[qbar] Y.Form →ₗ[ℂ] Module.Dual ℂ (Y.H ℂ) :=
  LinearMap.liftBaseChange ℂ
    { __ := Y.per ℂ
      map_smul' := fun c x =>
        (map_smulₛₗ (Y.per ℂ) c x).trans (algebraMap_smul ℂ c _) }

@[simp]
lemma perExtend_tmul (z : ℂ) (a : Y.Form) :
    Y.perExtend (z ⊗ₜ a) = z • Y.per ℂ a :=
  LinearMap.liftBaseChange_tmul ..

lemma range_perExtend : LinearMap.range Y.perExtend = Y.realHol := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    induction w with
    | tmul z a => rw [perExtend_tmul]; exact Submodule.smul_mem _ _ (Y.per_mem_realHol _)
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ a, by simp⟩

/-- Riemann bilinear relations and dimension identities (assembly node). -/
class Hodge : Prop extends Rank where
  perExtend_injective (Y : Curve) : Function.Injective Y.perExtend
  hol_isotropic (Y : Curve) : ∀ t ∈ Y.realHol, ∀ s ∈ Y.realHol, s ((Y.sf ℂ).sharp t) = 0
  hol_positive (Y : Curve) : ∀ t ∈ Y.realHol, t ≠ 0 →
    0 < - (Y.hConjDual t ((Y.sf ℂ).sharp t)).im

  drow_pullD {X Y : Curve} (f : X.X ⟶ Y.X) (t : (single Y.X).HD 1) (x : X.H ℂ) :
    X.drow (pullD 1 (singleMap f) t) x = Y.drow t (hMap ℂ f x)

export Hodge (perExtend_injective hol_isotropic hol_positive drow_pullD)

lemma linearIndependent_base {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K]
    {V : Type*} [AddCommGroup V] [Module k V] {I : Type*} {a : I → V} (ha : LinearIndependent k a) :
    LinearIndependent K (fun i => (1 : K) ⊗ₜ[k] a i) := by
  have s := ha.linearIndepOn_id
  let g (i : I) : s.extend (Set.subset_univ _) := ⟨a i, s.subset_extend _ (Set.mem_range_self _)⟩
  have hg : Function.Injective g := fun _ _ e => ha.injective (congrArg Subtype.val e)
  simpa only [Function.comp_def, Module.Basis.baseChange_apply,
    Module.Basis.extend_apply_self, g] using
    (((Module.Basis.extend s).baseChange K).linearIndependent.comp g hg)

section

variable [Hodge]

lemma linearIndependent_per {I : Type*} {a : I → Y.Form}
    (ha : LinearIndependent qbar a) :
    LinearIndependent ℂ (fun i => Y.per ℂ (a i)) := by
  simpa only [Function.comp_def, perExtend_tmul, one_smul] using
    ((linearIndependent_base ℂ ha).map' Y.perExtend
      (LinearMap.ker_eq_bot.mpr Y.perExtend_injective))

lemma per_injective : Function.Injective (Y.per ℂ) := by
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective qbar Y.Form ℂ
  apply Y.perExtend_injective
  change Y.perExtend (1 ⊗ₜ x) = Y.perExtend (1 ⊗ₜ y)
  rw [perExtend_tmul, perExtend_tmul, h]

lemma finrank_realHol : Module.finrank ℂ Y.realHol = Y.genus := by
  rw [← range_perExtend, LinearMap.finrank_range_of_inj Y.perExtend_injective,
    Module.finrank_baseChange]
  rfl

lemma finrank_antiSpace : Module.finrank ℂ Y.antiSpace = Y.genus := by
  have e := Subspace.finrank_add_finrank_dualCoannihilator_eq Y.realHol
  rw [finrank_realHol, finrank_h, two_mul] at e
  exact Nat.add_left_cancel e

lemma sharp_mem_antiSpace {t : Module.Dual ℂ (Y.H ℂ)} (ht : t ∈ Y.realHol) :
    (Y.sf ℂ).sharp t ∈ Y.antiSpace :=
  (Y.mem_antiSpace _).mpr (Y.hol_isotropic _ ht)

def holSharp : Y.realHol ≃ₗ[ℂ] Y.antiSpace :=
  let f : Y.realHol →ₗ[ℂ] Y.antiSpace :=
    ((Y.sf ℂ).sharp.comp Y.realHol.subtype).codRestrict _ (fun t => Y.sharp_mem_antiSpace t.property)
  f.linearEquivOfInjective
    (fun _ _ h => Subtype.ext ((Y.sf ℂ).sharp_injective (congrArg Subtype.val h)))
    (Y.finrank_realHol.trans Y.finrank_antiSpace.symm)

lemma holSharp_val (t : Y.realHol) :
    (Y.holSharp t).val = (Y.sf ℂ).sharp t := rfl

lemma flat_mem_realHol {x : Y.H ℂ} (hx : x ∈ Y.antiSpace) :
    (Y.sf ℂ).flat x ∈ Y.realHol := by
  obtain ⟨t,ht⟩ := Y.holSharp.surjective ⟨x,hx⟩
  have e : (Y.sf ℂ).sharp t = x := congrArg Subtype.val ht
  rw [← e, SurfaceForm.flat_sharp]
  exact t.property

lemma anti_isotropic {x y : Y.H ℂ} (hx : x ∈ Y.antiSpace) (hy : y ∈ Y.antiSpace) :
    (Y.sf ℂ).prod x y = 0 :=
  (Y.mem_antiSpace x).mp hx ((Y.sf ℂ).flat y) (Y.flat_mem_realHol hy)

lemma anti_positive {x : Y.H ℂ} (hx : x ∈ Y.antiSpace) (h : x ≠ 0) :
    0 < ((Y.sf ℂ).prod (Y.hConj x) x).im := by
  have he := Y.hol_positive _ (Y.flat_mem_realHol hx)
    ((map_ne_zero_iff _ (Y.sf ℂ).flat_injective).mpr h)
  rwa [SurfaceForm.sharp_flat, hConjDual_apply, Complex.conj_im, neg_neg, SurfaceForm.flat_apply] at he

lemma finrank_holoSpace : Module.finrank ℂ Y.holoSpace = Y.genus := by
  let f : Y.holoSpace ≃ₗ[ℝ] Y.antiSpace :=
    { toFun := fun x => ⟨Y.hConj x, x.property⟩
      invFun := fun y => ⟨Y.hConj y, (Y.mem_holoSpace _).mpr (by rw [hConj_hConj]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (Y.hConj_hConj _)
      right_inv := fun y => Subtype.ext (Y.hConj_hConj _)
      map_add' := fun x y => Subtype.ext (map_add Y.hConj _ _)
      map_smul' := fun c x => Subtype.ext (by
        change Y.hConj (c • _) = c • _
        rw [← algebraMap_smul ℂ c, map_smulₛₗ]
        simp) }
  have e := f.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ, ← Module.finrank_mul_finrank ℝ ℂ Y.antiSpace,
      Complex.finrank_real_complex, finrank_antiSpace] at e
  omega

lemma isCompl_anti_holo : IsCompl Y.antiSpace Y.holoSpace := by
  have h : Disjoint Y.antiSpace Y.holoSpace := by
    refine Submodule.disjoint_def.mpr fun x hx hc => ?_
    by_contra hn
    have := Y.anti_positive hx hn
    rw [Y.anti_isotropic hc hx] at this
    exact lt_irrefl (0:ℝ) this
  refine ⟨h, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq ?_)⟩
  have e := Y.antiSpace.finrank_sup_add_finrank_inf_eq Y.holoSpace
  rw [h.eq_bot, finrank_bot, add_zero, finrank_antiSpace, finrank_holoSpace] at e
  rw [e, finrank_h, two_mul]

lemma hAnti_eq : Y.hAnti = Y.antiSpace.projection Y.holoSpace Y.isCompl_anti_holo :=
  dite_eq_left Y.isCompl_anti_holo

lemma hAnti_eq_self (x : Y.H ℂ) : Y.hAnti x = x ↔ x ∈ Y.antiSpace := by
  rw [hAnti_eq, Submodule.projection_eq_self_iff]

lemma hAnti_eq_zero (x : Y.H ℂ) : Y.hAnti x = 0 ↔ x ∈ Y.holoSpace := by
  rw [hAnti_eq, Submodule.projection_apply_eq_zero_iff]

lemma hAnti_mem (x : Y.H ℂ) : Y.hAnti x ∈ Y.antiSpace := by
  rw [hAnti_eq]; apply Submodule.projection_apply_mem

lemma sub_hAnti_mem (x : Y.H ℂ) : x - Y.hAnti x ∈ Y.holoSpace := by
  rw [hAnti_eq]; apply Submodule.sub_projection_mem

@[simp]
lemma hAnti_hAnti (x : Y.H ℂ) : Y.hAnti (Y.hAnti x) = Y.hAnti x :=
  (Y.hAnti_eq_self _).mpr (Y.hAnti_mem x)

lemma hAnti_eq_of_sub_mem {x y : Y.H ℂ}
    (hy : y ∈ Y.antiSpace) (h : x - y ∈ Y.holoSpace) :
    Y.hAnti x = y := by
  have := (Y.hAnti_eq_zero _).mpr h
  rwa [map_sub, (Y.hAnti_eq_self _).mpr hy, sub_eq_zero] at this

lemma hAnti_hConj (x : Y.H ℂ) :
    Y.hAnti (Y.hConj x) = Y.hConj (x - Y.hAnti x) := by
  refine Y.hAnti_eq_of_sub_mem (Y.sub_hAnti_mem x) ?_
  rw [← map_sub, sub_sub_cancel, mem_holoSpace, hConj_hConj]
  exact Y.hAnti_mem x

lemma mem_realHol_iff (t : Module.Dual ℂ (Y.H ℂ)) :
    t ∈ Y.realHol ↔ ∀ x, t (Y.hAnti x) = 0 := by
  constructor
  · intro ht x
    exact (Y.mem_antiSpace _).mp (Y.hAnti_mem x) t ht
  · intro h
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Y.realHol),
      Submodule.mem_dualAnnihilator]
    intro x hx
    rw [← (Y.hAnti_eq_self x).mpr hx, h]

lemma anti_not_real {x : Y.H ℂ} (hx : x ∈ Y.antiSpace) (hr : Y.hConj x = x) :
    x = 0 :=
  Submodule.disjoint_def.mp Y.isCompl_anti_holo.disjoint x hx
    ((Y.mem_holoSpace _).mpr (hr.symm ▸ hx))

end

/-! ## Functoriality -/

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R ℂ] [Algebra S ℂ]

lemma per_hBase [Algebra R S] [IsScalarTower R S ℂ] (a : Y.Form) (x : Y.H R) :
    Y.per S a (Y.hBase R S x) = Y.per R a x := by
  have e := (frame Y.C).map_pairH
    (AddMonoidHom.smul.flip : ℂ →+ R →+ ℂ)
    (AddMonoidHom.smul.flip : ℂ →+ S →+ ℂ)
    (.id _) (algebraMap R S).toAddMonoidHom (.id _)
    (fun s r => (algebraMap_smul S r s).symm)
    (add_neg_cancel 1) (Y.formB a) x
  rw [Frame.post_id, Cx.Hom.id_H] at e
  exact e.symm

variable {X Y Z : Curve}

section
attribute [local semireducible] Form
attribute [local irreducible]
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

lemma formD_pull (f : X.X ⟶ Y.X) (a : Y.Form) :
    X.formD (formPull f a) = pullD 1 (singleMap f) (Y.formD a) := by
  change X.X.formsD 1 _ = pullD 1 _ (Y.X.formsD 1
    (((Geo.NΓ qbar).obj (.op Y.X)).cl a))
  rw [SFT.pullD_formsD, Cx.Hom.H_cl _ (Y.form_cycle a)]
  rfl

@[simp]
lemma formPull_id (a : Y.Form) :
    formPull (𝟙 Y.X) a = a := by
  change ((Geo.NΓ qbar).map (𝟙 (.op Y.X))).f 1 a = a
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma formPull_comp (f : X.X ⟶ Y.X) (g : Y.X ⟶ Z.X) (a : Z.Form) :
    formPull (f ≫ g) a = formPull f (formPull g a) := by
  change ((Geo.NΓ qbar).map (g.op ≫ f.op)).f 1 a = _
  rw [Functor.map_comp]
  rfl

end

variable [Hodge]

lemma per_hMap (f : X.X ⟶ Y.X) (a : Y.Form) (x : X.H R) :
    Y.per R a (hMap R f x) = X.per R (formPull f a) x := by
  rw [← Y.per_hBase (S := ℂ), ← hMap_hBase, ← X.per_hBase (S := ℂ),
      ← Y.drow_formD, ← X.drow_formD, formD_pull, drow_pullD]

lemma hMap_duo (f : X.X ⟶ Y.X) :
    Duo.Maps X.hDuo Y.hDuo (hMap ℂ f) where
  B := by
    rintro _ ⟨x, rfl⟩
    exact ⟨hMap ℚ f x, (hMap_hBase f x).symm⟩
  dR := by
    intro x hx t
    rw [← drow_pullD]
    exact hx _

lemma realHol_map (f : X.X ⟶ Y.X) {t : Module.Dual ℂ (Y.H ℂ)} (ht : t ∈ Y.realHol) :
    t.comp (hMap ℂ f) ∈ X.realHol := by
  have : Y.realHol ≤ X.realHol.comap (hMap ℂ f).dualMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    change (Y.per ℂ a).comp (hMap ℂ f) ∈ X.realHol
    rw [show (Y.per ℂ a).comp (hMap ℂ f) = X.per ℂ (formPull f a) from LinearMap.ext (per_hMap f a)]
    exact X.per_mem_realHol _
  exact this ht

omit [Hodge] in
lemma hMap_hConj (f : X.X ⟶ Y.X) (x : X.H ℂ) :
    hMap ℂ f (X.hConj x) = Y.hConj (hMap ℂ f x) :=
  hMap_hCoe _ f x

lemma antiSpace_map (f : X.X ⟶ Y.X) {x : X.H ℂ} (hx : x ∈ X.antiSpace) :
    hMap ℂ f x ∈ Y.antiSpace :=
  (Y.mem_antiSpace _).mpr (fun _ ht =>
    (X.mem_antiSpace x).mp hx _ (realHol_map f ht))

lemma holoSpace_map (f : X.X ⟶ Y.X) {x : X.H ℂ} (hx : x ∈ X.holoSpace) :
    hMap ℂ f x ∈ Y.holoSpace := by
  rw [mem_holoSpace, ← hMap_hConj]
  exact antiSpace_map f hx

lemma hMap_hAnti (f : X.X ⟶ Y.X) (x : X.H ℂ) :
    hMap ℂ f (X.hAnti x) = Y.hAnti (hMap ℂ f x) := by
  symm
  refine Y.hAnti_eq_of_sub_mem (antiSpace_map f (X.hAnti_mem x)) ?_
  rw [← map_sub]
  exact holoSpace_map f (X.sub_hAnti_mem x)

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
