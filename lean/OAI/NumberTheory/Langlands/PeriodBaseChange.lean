module

public import OAI.NumberTheory.Langlands.TensorBase
public import OAI.NumberTheory.Langlands.ScalarRestrict
import OAI.NumberTheory.Langlands.RegularExact

/-!
# Periods and change of coefficients

Both scalar restriction and extension commute with periods and preserve
and reflect admissibility.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped TensorProduct

variable {k E L X A : Type} [Field k] [Field E] [Field L]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

namespace PT

variable [AddCommGroup X] [AddCommGroup A] [Module k A]

open TensorProduct.AlgebraTensorModule

section

variable [Module E X]

variable (L) in
/-- Period tensors and coefficient extension. -/
def baseChange : L ⊗[E] PT k E X A ≃ₗ[L] PT k L (L ⊗[E] X) A :=
  (assoc E E L L (E ⊗[k] A) X).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (cancelBaseChange k E L L A) (.refl E X) ≪≫ₗ
    (cancelBaseChange E L L (L ⊗[k] A) X).symm

@[simp] theorem baseChange_tmul (c : L) (x : X) (a : A) :
    baseChange L (c ⊗ₜ[E] tmul k E x a) = tmul k L (c ⊗ₜ[E] x) a := by
  change baseChange L (c ⊗ₜ[E] (((1 : E) ⊗ₜ[k] a) ⊗ₜ[E] x)) =
    ((1 : L) ⊗ₜ[k] a) ⊗ₜ[L] (c ⊗ₜ[E] x)
  rw [baseChange, LinearEquiv.trans_apply, LinearEquiv.trans_apply, assoc_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, cancelBaseChange_tmul, one_smul, LinearEquiv.refl_apply,
    cancelBaseChange_symm_tmul]
  have he : c ⊗ₜ[E] x = c • ((1 : L) ⊗ₜ[E] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [he, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem map_baseChange {Y B : Type} [AddCommGroup Y] [Module E Y]
    [AddCommGroup B] [Module k B]
    (f : X →ₗ[E] Y) (g : A →ₗ[k] B) (x : L ⊗[E] PT k E X A) :
    map (f.baseChange L) g (baseChange L x) =
      baseChange L ((map f g).baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul c x =>
    rw [LinearMap.baseChange_tmul]
    induction x using PT.induction_on with
    | zero => simp
    | add _ _ ih ih' => simp only [map_add, TensorProduct.tmul_add, ih, ih']
    | tmul _ _ => rw [map_tmul, baseChange_tmul, baseChange_tmul, map_tmul,
        LinearMap.baseChange_tmul]

theorem map_right_baseChange {B : Type} [AddCommGroup B] [Module k B]
    (g : A →ₗ[k] B) (x : L ⊗[E] PT k E X A) :
    map LinearMap.id g (baseChange L x) =
      baseChange L ((map LinearMap.id g).baseChange L x) := by
  simpa only [LinearMap.baseChange_id] using map_baseChange LinearMap.id g x

end

variable [Module L X]

attribute [local instance] ResScalar.moduleOrig in
theorem exists_res :
    ∃ e : PT k E (ResScalar E L X) A ≃ₗ[E] PT k L X A,
      ∀ x a, e (tmul k E x a) = tmul k L (ResScalar.addEquiv E L X x) a := by
  let Y := ResScalar E L X
  let : Module k Y := Module.compHom Y (algebraMap k L)
  let : IsScalarTower k L Y := ⟨fun a b x => by
    change (a • b) • x = algebraMap k L a • b • x
    rw [Algebra.smul_def, mul_smul]⟩
  let : IsScalarTower k E Y := ⟨fun a b x => by
    change algebraMap E L (a • b) • x = algebraMap k L a • algebraMap E L b • x
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]⟩
  refine ⟨equivTensor k E Y A ≪≫ₗ (equivTensor k L Y A).symm.restrictScalars E, fun x a => ?_⟩
  erw [LinearEquiv.trans_apply, equivTensor_tmul]
  rfl

variable (E) in
/-- Period tensors and coefficient restriction. -/
def restrict : PT k E (ResScalar E L X) A ≃ₗ[E] PT k L X A :=
  exists_res.choose

@[simp] theorem restrict_tmul (x : ResScalar E L X) (a : A) :
    restrict E (tmul k E x a) = tmul k L (ResScalar.addEquiv E L X x) a :=
  (exists_res (k := k)).choose_spec x a

theorem restrict_map_right {B : Type} [AddCommGroup B] [Module k B]
    (g : A →ₗ[k] B) (x : PT k E (ResScalar E L X) A) :
    restrict E (map LinearMap.id g x) = map LinearMap.id g (restrict E x) := by
  induction x using PT.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul _ _ => simp only [restrict_tmul, map_tmul, LinearMap.id_apply]

end PT

variable {G : Type} [Group G]

namespace FRep

section

variable [AddCommGroup A] [Module k A] (σ : Representation k G A)

variable (L) in
/-- Extension of coefficients for period tensors of a representation. -/
abbrev baseChangePT (X : FRep E G) :
    L ⊗[E] PT k E X A ≃ₗ[L] PT k L (X.baseChange L) A :=
  PT.baseChange L

variable (E) in
/-- Restriction of coefficients for period tensors of a representation. -/
abbrev restrictPT [FiniteDimensional E L] (X : FRep L G) :
    PT k E (X.restrictScalars E) A ≃ₗ[E] PT k L X A :=
  PT.restrict E (X := X)

theorem diag_baseChange (X : FRep E G) (g : G) (x : L ⊗[E] PT k E X A) :
    (X.baseChange L).diag σ g (X.baseChangePT L x) =
      X.baseChangePT L ((X.diag σ g).baseChange L x) :=
  PT.map_baseChange (X.ρ g) (σ g) x

theorem baseChange_mem_periods (X : FRep E G) (x : L ⊗[E] PT k E X A) :
    X.baseChangePT L x ∈ (X.baseChange L).periods σ ↔ x ∈ (X.periods σ).baseChange L := by
  simp only [mem_periods, diag_baseChange, EmbeddingLike.apply_eq_iff_eq, TensorBase.mem_baseChange]
  constructor
  · intro h D g
    rw [← TensorBase.coeff_naturality, h]
  · exact fun h g => TensorBase.coeff_ext fun D => by rw [TensorBase.coeff_naturality, h]

variable [FiniteDimensional E L] (X : FRep L G)

theorem restrict_diag (g : G) (x : PT k E (X.restrictScalars E) A) :
    X.restrictPT E ((X.restrictScalars E).diag σ g x) = X.diag σ g (X.restrictPT E x) := by
  induction x using PT.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ih ih' => simp only [map_add, ih, ih']
  | tmul _ _ => rw [diag_tmul, PT.restrict_tmul, PT.restrict_tmul, diag_tmul]; rfl

theorem restrict_mem_periods (x : PT k E (X.restrictScalars E) A) :
    X.restrictPT E x ∈ X.periods σ ↔ x ∈ (X.restrictScalars E).periods σ := by
  simp only [mem_periods, ← restrict_diag, EmbeddingLike.apply_eq_iff_eq]

end

section

variable [AddCommGroup A] [Module k A]

/-- Restrict `baseChangePT` to subspaces. -/
def baseChangePTSub (X : FRep E G) {P : Submodule E (PT k E X A)}
    {Q : Submodule L (PT k L (X.baseChange L) A)}
    (h : ∀ x, X.baseChangePT L x ∈ Q ↔ x ∈ P.baseChange L) :
    L ⊗[E] P ≃ₗ[L] Q :=
  let f := P.subtype.baseChange L
  have hi : Function.Injective f := by
    intro x y e
    apply TensorBase.coeff_ext
    intro D
    apply P.subtype_injective
    rw [← TensorBase.coeff_naturality, ← TensorBase.coeff_naturality, show f _ = _ from e]
  LinearEquiv.ofInjective f hi ≪≫ₗ
    (X.baseChangePT L).ofSubmodules (P.baseChange L) Q (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (h _).2 hx
      · obtain ⟨x, rfl⟩ := (X.baseChangePT L).surjective y
        exact fun hx => ⟨x, (h _).1 hx, rfl⟩)

/-- Restrict `restrictPT` to subspaces. -/
def restrictPTSub [FiniteDimensional E L] (X : FRep L G)
    {P : Submodule E (PT k E (X.restrictScalars E) A)} {Q : Submodule L (PT k L X A)}
    (h : ∀ x, X.restrictPT E x ∈ Q ↔ x ∈ P) :
    P ≃ₗ[E] Q :=
  (X.restrictPT E).ofSubmodules P (Q.restrictScalars E) (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (h _).2 hx
    · obtain ⟨x, rfl⟩ := (X.restrictPT E).surjective y
      exact fun hx => ⟨x, (h _).1 hx, rfl⟩)

variable (L) in
/-- Periods and coefficient extension. -/
def baseChangePeriods (X : FRep E G) (σ : Representation k G A) :
    L ⊗[E] X.periods σ ≃ₗ[L] (X.baseChange L).periods σ :=
  X.baseChangePTSub (X.baseChange_mem_periods σ)

variable (E) in
/-- Periods and coefficient restriction. -/
def restrictPeriods [FiniteDimensional E L] (X : FRep L G) (σ : Representation k G A) :
    (X.restrictScalars E).periods σ ≃ₗ[E] X.periods σ :=
  X.restrictPTSub (X.restrict_mem_periods σ)

end

variable [CommRing A] [Algebra k A] (σ : Representation k G A)

omit [Algebra E L] [IsScalarTower k E L] in
private theorem admiss_image {X : FRep E G} {Y : FRep L G}
    (h : X.Admissible σ)
    (f : PT k E X A →+ PT k L Y A)
    (hr : ∀ a x, f (PT.rmul k E _ a x) = PT.rmul k L _ a (f x))
    (hp : ∀ x ∈ X.periods σ, f x ∈ Y.periods σ)
    (x) : f x ∈ Y.periodSpan σ := by
  induction x using h.induction with
  | period a x hx =>
    rw [hr]
    exact periodSpan_rmul _ (mem_periodSpan (hp x hx))
  | add _ _ ih ih' =>
    rw [map_add]
    exact (Y.periodSpan σ).add_mem ih ih'

variable (E) in
theorem admissible_restrict_iff [FiniteDimensional E L] (X : FRep L G) :
    (X.restrictScalars E).Admissible σ ↔ X.Admissible σ := by
  let f := X.restrictPT (A := A) (k := k) E
  have hr (a : A) x : f (PT.rmul k E (X.restrictScalars E) a x) = PT.rmul k L X a (f x) :=
    PT.restrict_map_right _ _
  constructor
  · intro h
    refine admissible_iff.mpr fun x => ?_
    obtain ⟨y, rfl⟩ := f.surjective x
    exact admiss_image σ h f.toLinearMap.toAddMonoidHom hr
      (fun _ => (X.restrict_mem_periods σ _).mpr) _
  · intro h
    refine admissible_iff.mpr fun x => ?_
    obtain ⟨y, rfl⟩ := f.symm.surjective x
    refine admiss_image σ h f.symm.toLinearMap.toAddMonoidHom ?_ ?_ _
    · intro a y
      change f.symm _ = PT.rmul _ _ _ _ (f.symm y)
      apply f.injective
      rw [hr, f.apply_symm_apply, f.apply_symm_apply]
    · intro y hy
      apply (X.restrict_mem_periods σ _).mp
      change f (f.symm y) ∈ _
      rwa [f.apply_symm_apply]

variable (L) in
theorem admissible_baseChange_iff (X : FRep E G) :
    (X.baseChange L).Admissible σ ↔ X.Admissible σ := by
  let f := X.baseChangePT (k := k) (A := A) L
  have hr a y : PT.rmul k L (X.baseChange L) a (f y) =
      f ((PT.rmul k E X a).baseChange L y) :=
    PT.map_right_baseChange _ _
  constructor
  · intro h
    obtain ⟨D, hD⟩ := PeriodAux.exists_linear_one E L
    let g := (TensorBase.coeff D).toAddMonoidHom.comp f.symm.toLinearMap.toAddMonoidHom
    have hg y : g (f y) = TensorBase.coeff D y := by
      change TensorBase.coeff D (f.symm (f y)) = _
      rw [f.symm_apply_apply]
    refine admissible_iff.mpr fun x => ?_
    have he : g (f (1 ⊗ₜ[E] x)) = x := by rw [hg, TensorBase.coeff_tmul, hD, one_smul]
    rw [← he]
    refine admiss_image σ h g ?_ ?_ _
    · intro a y
      obtain ⟨z, rfl⟩ := f.surjective y
      rw [hr, hg, hg, TensorBase.coeff_naturality]
    · intro y hy
      obtain ⟨z, rfl⟩ := f.surjective y
      rw [hg]
      exact TensorBase.mem_baseChange.mp ((X.baseChange_mem_periods σ _).mp hy) D
  · intro h
    refine admissible_iff.mpr fun x => ?_
    obtain ⟨y, rfl⟩ := f.surjective x
    induction y using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [map_add]; exact Submodule.add_mem _ ih ih'
    | tmul c y =>
      refine admiss_image σ h (f.toLinearMap.toAddMonoidHom.comp
        (TensorProduct.mk E L _ c).toAddMonoidHom) ?_ ?_ y
      · intro a z
        change f _ = PT.rmul _ _ _ _ (f (c ⊗ₜ[E] z))
        rw [hr, LinearMap.baseChange_tmul]
        rfl
      · exact fun _ hz => (X.baseChange_mem_periods σ _).mpr
          (TensorBase.tmul_mem_baseChange _ hz)

end FRep
end OAI.NumberTheory.Langlands
