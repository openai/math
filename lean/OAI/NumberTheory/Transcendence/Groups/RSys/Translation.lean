module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Etale.Descent
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap

/-!
# Translation of periods

For a generic system:

* `palgEquiv`: evaluated period algebra = rational coordinates on the comparison torsor.
* `translate`: realizing a period f(P) as a regular function g ↦ f(Pg) on the group.
* `translateEquiv`: thus after complex base change the period algebra is isomorphic to
  the coordinate ring of the group.
* These descriptions are natural in systems: inclusion of periods along generation
  corresponds respectively to pullback by `projTorsor` and `proj`. In particular,
  the inclusion base changes to pullback along a surjection of linear algebraic
  groups. Hence it is smooth and faithfully flat.
* A period is in the smaller algebra iff `translate` is invariant under the kernel.
Performance note: when going between subalgebras A ≤ B of ℂ, prefer a
propositional equality like `Subalgebra.coe_inclusion` over relying
on defeq of values of subtype elements (kernel may spend too much time
trying to identify the types A and B first).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups


/-! ## Base change descent helpers -/

section

variable {k L A B A' B' : Type} [Field k] [Field L] [Algebra k L]
  [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra k A] [Algebra k B] [Algebra k A'] [Algebra k B']
  [Algebra L A'] [Algebra L B'] [IsScalarTower k L A'] [IsScalarTower k L B']
  {u : A →ₐ[k] A'} {v : B →ₐ[k] B'}
  {f : A →ₐ[k] B} {g : A' →ₐ[L] B'}
  {P : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop}

lemma codescends_of_baseChange
    (dp : RingHom.CodescendsAlong P RingHom.FaithfullyFlat)
    (hu : IsBaseChange L u.toLinearMap)
    (hp : P (algebraMap L A')) :
    P (algebraMap k A) := by
  let := u.toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq' u.comp_algebraMap.symm
  have : Algebra.IsPushout k A L A' := ((Algebra.isPushout_iff ..).mpr hu).symm
  exact dp (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) hp

lemma faithfullyFlat_of_baseChange (hu : IsBaseChange L u.toLinearMap) :
    u.toRingHom.FaithfullyFlat := by
  let := u.toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq' u.comp_algebraMap.symm
  have : Algebra.IsPushout k L A A' := (Algebra.isPushout_iff ..).mpr hu
  exact RingHom.FaithfullyFlat.isStableUnderBaseChange k L A A'
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

/-- Transfer a property descending along faithfully flat extensions through a
commutative square, given base change isomorphisms source and target. -/
lemma codescends_of_baseChange_square
    (dp : RingHom.CodescendsAlong P RingHom.FaithfullyFlat)
    (hu : IsBaseChange L u.toLinearMap)
    (hv : IsBaseChange L v.toLinearMap)
    (hs : ∀ x, v (f x) = g (u x))
    (hp : P g.toRingHom) : P f.toRingHom := by
  let := u.toAlgebra
  let := v.toAlgebra
  let := f.toAlgebra
  let := g.toAlgebra
  let := (v.comp f).toAlgebra
  have : IsScalarTower k A A' := .of_algebraMap_eq' u.comp_algebraMap.symm
  have : IsScalarTower k B B' := .of_algebraMap_eq' v.comp_algebraMap.symm
  have : IsScalarTower k A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower L A' B' := .of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsScalarTower k A' B' := .of_algebraMap_eq' (g.restrictScalars k).comp_algebraMap.symm

  have : IsScalarTower A B B' := .of_algebraMap_eq' rfl
  have : IsScalarTower A A' B' := .of_algebraMap_eq hs
  have : Algebra.IsPushout k A L A' := ((Algebra.isPushout_iff ..).mpr hu).symm
  have : Algebra.IsPushout k B L B' := ((Algebra.isPushout_iff ..).mpr hv).symm
  have := (Algebra.IsPushout.comp_iff k A L A').mp this
  exact dp (R := A) (S := B) (R' := A') (S' := B') (faithfullyFlat_of_baseChange hu) hp

lemma mem_range_of_baseChange_square
    (hu : IsBaseChange L u.toLinearMap)
    (hv : IsBaseChange L v.toLinearMap)
    (hs : ∀ x, v (f x) = g (u x))
    (z : B) : z ∈ Set.range f ↔ v z ∈ Set.range g := by
  have ub : IsBC (algebraMap k L) hu.isBC.linearMap := hu.isBC
  have vb : IsBC (algebraMap k L) hv.isBC.linearMap := hv.isBC
  change z ∈ LinearMap.range f.toLinearMap ↔ _ ∈ LinearMap.range g.toLinearMap
  rw [← vb.apply_mem_spanMap_iff, ub.spanMap_range (a := f.toLinearMap)
    (a' := g.toLinearMap) (g := hv.isBC.linearMap) (fun x => (hs x).symm)]
  rfl

end

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

section

variable (K : Type) [Field K] [Algebra K ℂ]

lemma matrixAlg_eq_adjoin_glEntries (p : GL n ℂ) :
    matrixAlg K p = Algebra.adjoin K (Set.range (glEntries p)) := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, Algebra.adjoin_le_iff, Set.range_subset_iff]
  refine ⟨fun ⟨h,g⟩ => ?_, fun h => ⟨fun i j => h (false,i,j), fun i j => h (true,i,j)⟩⟩
  rintro ⟨(_|_),i,j⟩
  · exact h i j
  · exact g i j

variable {K}

lemma DefinedOver.range_rpoint_GL {s : Set (GL n ℂ)} (hs : DefinedOver K s) (p : s) :
    (rpoint K p).range = matrixAlg K p.val :=
  ((zInducing_glEntries.restrict s).range_rpoint (equivariantOver_glEntries.restrict s)
    hs p).trans (matrixAlg_eq_adjoin_glEntries K p.val).symm

end

namespace RSys

open TensorProduct

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n)

abbrev palg : Subalgebra K ℂ := matrixAlg K X.P
abbrev pfld : IntermediateField K ℂ := matrixField K X.P

lemma palg_le_pfld : X.palg ≤ X.pfld.toSubalgebra :=
  matrixAlg_le_toSubalgebra.mpr le_rfl

/-- Algebra structure by inclusion; enable locally. -/
abbrev pfldAlgebra : Algebra X.palg X.pfld :=
  (Subalgebra.inclusion X.palg_le_pfld).toAlgebra

lemma mem_pfld_iff {z : ℂ} :
    z ∈ X.pfld ↔ ∃ a b : X.palg, (b : ℂ) ≠ 0 ∧ z = a.val / b.val := by
  constructor
  · intro h
    rw [pfld, ← adjoin_matrixAlg, IntermediateField.mem_adjoin_iff_div,
      Algebra.adjoin_eq] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    by_cases e : y = 0
    · exact ⟨0,1,one_ne_zero, by simp [e]⟩
    exact ⟨⟨x,hx⟩, ⟨y,hy⟩, e, rfl⟩
  · rintro ⟨a,b,-,rfl⟩
    exact X.pfld.div_mem (X.palg_le_pfld a.prop) (X.palg_le_pfld b.prop)

lemma isFractionRing : letI := X.pfldAlgebra; IsFractionRing X.palg X.pfld := by
  let := X.pfldAlgebra
  have : FaithfulSMul X.palg X.pfld := Subalgebra.inclusion.faithfulSMul X.palg_le_pfld
  apply IsFractionRing.of_field
  rintro ⟨z,hz⟩
  obtain ⟨a,b,-,e⟩ := X.mem_pfld_iff.mp hz
  exact ⟨a,b,Subtype.ext e⟩

lemma generic_iff_injective_rpoint :
    X.Generic ↔ Function.Injective (rpoint K X.PElt) :=
  (X.zClosed_torsor.injective_rpoint_iff X.definedOver_torsor (x := X.PElt)).symm

lemma range_rpoint_PElt : (rpoint K X.PElt).range = X.palg :=
  X.definedOver_torsor.range_rpoint_GL _

/-- Trivialization through a point of the torsor. -/
def torsorCoordsEquiv (p : X.torsor) :
    coords X.torsor ≃ₐ[ℂ] coords X.group :=
  AlgEquiv.ofAlgHom (X.regular_torsorEquiv p).pull (X.regular_torsorEquiv_symm p).pull
    (AlgHom.ext fun f => Subtype.ext (funext fun g =>
      congrArg f.val ((X.torsorEquiv p).symm_apply_apply g)))
    (AlgHom.ext fun f => Subtype.ext (funext fun q =>
      congrArg f.val ((X.torsorEquiv p).apply_symm_apply q)))

variable {X}

namespace Generic

variable (hx : X.Generic)
include hx

lemma exists_palgEquiv :
    ∃ e : X.palg ≃ₐ[K] rcoords K X.torsor, ∀ f, (e.symm f).val = f.val X.PElt :=
  ⟨(AlgEquiv.ofBijective ((rpoint K X.PElt).codRestrict X.palg fun f =>
    X.range_rpoint_PElt.le ⟨f,rfl⟩)
    ⟨fun _ _ e => X.generic_iff_injective_rpoint.mp hx (congrArg Subtype.val e), fun z =>
      let ⟨f,hf⟩ := X.range_rpoint_PElt.ge z.prop
      ⟨f,Subtype.ext hf⟩⟩).symm, fun _ => rfl⟩

/-- Periods as rational coordinates. -/
def palgEquiv : X.palg ≃ₐ[K] rcoords K X.torsor := hx.exists_palgEquiv.choose

@[simp]
lemma palgEquiv_symm_val (f : rcoords K X.torsor) :
    (hx.palgEquiv.symm f).val = f.val X.PElt := hx.exists_palgEquiv.choose_spec _

/-- Evaluate a period at another point of the torsor. -/
def eval (q : X.torsor) : X.palg →ₐ[K] ℂ :=
  (rpoint K q).comp hx.palgEquiv.toAlgHom

lemma eval_def (q : X.torsor) (z : X.palg) :
    hx.eval q z = (hx.palgEquiv z).val q := rfl

@[simp]
lemma eval_PElt (z : X.palg) : hx.eval X.PElt z = z.val := by
  rw [eval_def, ← hx.palgEquiv_symm_val, AlgEquiv.symm_apply_apply]

lemma eval_eq (q : X.torsor) (z : X.palg) {f : X.torsor → ℂ}
    (hf : Regular f) (hr : RationalOn K f) (e : z.val = f X.PElt) : hx.eval q z = f q := by
  have h : hx.palgEquiv z = hf.rcoord hr := hx.palgEquiv.symm.injective (by
    rw [AlgEquiv.symm_apply_apply]
    exact Subtype.ext (e.trans (hx.palgEquiv_symm_val (hf.rcoord hr)).symm))
  rw [eval_def, h]
  rfl

lemma regular_eval (z : X.palg) : Regular (fun q => hx.eval q z) :=
  regular_rcoord (hx.palgEquiv z)

lemma rationalOn_eval (z : X.palg) : RationalOn K (fun q => hx.eval q z) :=
  rationalOn_rcoord (hx.palgEquiv z)

lemma eval_glEntries (q : X.torsor) (i : Bool × n × n) (hz : glEntries X.P i ∈ X.palg) :
    hx.eval q ⟨_,hz⟩ = glEntries q.val i :=
  hx.eval_eq q _ ((regular_glEntries.restrict X.torsor).apply i)
    (rationalOn_pi_iff.mp (equivariantOver_glEntries.restrict X.torsor) i) rfl

@[simp]
lemma eval_P (q : X.torsor) (i j : n) :
    hx.eval q ⟨X.P i j, matrixAlg_mem K X.P i j⟩ = q.val i j :=
  hx.eval_glEntries q (false,i,j) _

@[simp]
lemma eval_P_inv (q : X.torsor) (i j : n) :
    hx.eval q ⟨(X.P⁻¹) i j, matrixAlg_inv_mem K X.P i j⟩ = (q.val⁻¹) i j :=
  hx.eval_glEntries q (true,i,j) _

/-- Algebra maps from the period algebra correspond to points of the torsor. -/
def evalEquiv : X.torsor ≃ (X.palg →ₐ[K] ℂ) :=
  (Equiv.ofBijective _ X.definedOver_torsor.bijective_rpoint).trans
    (hx.palgEquiv.symm.arrowCongr AlgEquiv.refl)

@[simp]
lemma evalEquiv_apply (q : X.torsor) : hx.evalEquiv q = hx.eval q := rfl

lemma bijective_eval : Function.Bijective hx.eval := hx.evalEquiv.bijective

lemma eval_twist {σ : GalC} (hσ : Fixes σ K) (q : X.torsor) (z : X.palg) :
    hx.eval ⟨twist σ q.val, X.definedOver_torsor σ hσ q.prop⟩ z = σ (hx.eval q z) :=
  (rationalOn_rcoord (hx.palgEquiv z) σ hσ _ q.prop _).symm

/-- Translation of a period, i.e. the regular function obtained by P ↦ Pg. -/
def translate : X.palg →ₐ[K] coords X.group :=
  ((X.torsorCoordsEquiv X.PElt).toAlgHom.restrictScalars K).comp
    ((rcoordsMap K X.torsor).comp hx.palgEquiv.toAlgHom)

lemma translate_val (z : X.palg) (g : X.group) :
    (hx.translate z).val g = hx.eval (X.torsorEquiv X.PElt g) z := rfl

@[simp]
lemma translate_one (z : X.palg) : (hx.translate z).val 1 = z.val := by
  simp [translate_val]

lemma injective_translate : Function.Injective hx.translate :=
  fun _ _ e => Subtype.ext (by rw [← hx.translate_one, ← hx.translate_one, e])

lemma translate_jump {σ : GalC} (hσ : Fixes σ K) (z : X.palg) :
    (hx.translate z).val ⟨X.jump σ, X.jump_mem_group hσ⟩ = σ z.val := by
  rw [translate_val, ← hx.eval_PElt z, ← hx.eval_twist hσ]
  apply congrArg (fun q => hx.eval q z)
  exact Subtype.ext (X.P_mul_jump σ)

@[simp]
lemma translate_P (g : X.group) (i j : n) :
    (hx.translate ⟨X.P i j, matrixAlg_mem K X.P i j⟩).val g = (X.P * g.val) i j :=
  hx.eval_P (X.torsorEquiv X.PElt g) i j

@[simp]
lemma translate_P_inv (g : X.group) (i j : n) :
    (hx.translate ⟨(X.P⁻¹) i j, matrixAlg_inv_mem K X.P i j⟩).val g =
      ((X.P * g.val)⁻¹) i j :=
  hx.eval_P_inv (X.torsorEquiv X.PElt g) i j

/-- Base change of the period algebra identifies it with the complex coordinate
ring. Here we use the form given by translation to the group. -/
def translateEquiv : ℂ ⊗[K] X.palg ≃ₐ[ℂ] coords X.group :=
  ((Algebra.TensorProduct.congr AlgEquiv.refl hx.palgEquiv).trans
    X.definedOver_torsor.baseChange).trans (X.torsorCoordsEquiv X.PElt)

@[simp]
lemma translateEquiv_tmul (a : ℂ) (z : X.palg) :
    hx.translateEquiv (a ⊗ₜ z) = a • hx.translate z := by
  simp [translateEquiv]
  rfl

lemma isBaseChange_translate : IsBaseChange ℂ hx.translate.toLinearMap :=
  IsBaseChange.of_equiv hx.translateEquiv.toLinearEquiv fun _ =>
    (hx.translateEquiv_tmul ..).trans (one_smul _ _)

lemma smooth : Algebra.Smooth K X.palg :=
  RingHom.smooth_algebraMap.mp <| codescends_of_baseChange
    RingHom.Smooth.codescendsAlong_faithfullyFlat hx.isBaseChange_translate
    (RingHom.smooth_algebraMap.mpr (smooth_group X.group))

lemma isIntegrallyClosed : IsIntegrallyClosed X.palg :=
  letI := hx.smooth
  Shared.isIntegrallyClosed_of_smooth K _

lemma faithfullyFlat_translate : hx.translate.toRingHom.FaithfullyFlat :=
  faithfullyFlat_of_baseChange hx.isBaseChange_translate

end Generic

/-! ### Naturality -/

namespace GeneratedBy

variable {Y : RSys K I m} (h : X.GeneratedBy Y)

/-- Structure map on evaluated periods. -/
abbrev palgHom : X.palg →ₐ[K] Y.palg :=
  Subalgebra.inclusion h.matrixAlg_le

abbrev pfldHom : X.pfld →ₐ[K] Y.pfld :=
  IntermediateField.inclusion h.matrixField_le

/-- Algebra structures by inclusion. Enable locally. -/
abbrev palgAlgebra : Algebra X.palg Y.palg := h.palgHom.toAlgebra
abbrev pfldAlgebra : Algebra X.pfld Y.pfld := h.pfldHom.toAlgebra

@[simp] lemma palgHom_val (z : X.palg) : (h.palgHom z).val = z.val :=
  Subalgebra.coe_inclusion h.matrixAlg_le z

@[simp] lemma pfldHom_val (z : X.pfld) : (h.pfldHom z).val = z.val :=
  IntermediateField.coe_inclusion h.matrixField_le z

variable (hy : Y.Generic)
include h hy

/-- Under `palgEquiv`, inclusion is pullback along `projTorsor`. -/
lemma eval_inclusion (z : X.palg) (q : Y.torsor) :
    hy.eval q (h.palgHom z) = (h.generic hy).eval (h.projTorsor q) z := by
  let f := fun q' => (h.generic hy).eval q' z
  refine (hy.eval_eq q (h.palgHom z) (f := f ∘ h.projTorsor)
    (((h.generic hy).regular_eval z).comp h.regular_projTorsor)
    (((h.generic hy).rationalOn_eval z).comp h.rationalOn_projTorsor)
    ?_).trans (Function.comp_apply ..)
  rw [palgHom_val]
  exact ((Function.comp_apply ..).trans ((congrArg f h.projTorsor_PElt).trans
    ((h.generic hy).eval_PElt z))).symm

lemma translate_inclusion_val (z : X.palg) (g : Y.group) :
    (hy.translate (h.palgHom z)).val g = ((h.generic hy).translate z).val (h.proj g) := by
  rw [Generic.translate_val, eval_inclusion, projTorsor_P_mul, Generic.translate_val]

lemma translate_inclusion (z : X.palg) :
    hy.translate (h.palgHom z) = h.regular_proj.pull ((h.generic hy).translate z) :=
  Subtype.ext (funext (h.translate_inclusion_val hy z))

lemma palg_codescends {P : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (dp : RingHom.CodescendsAlong P RingHom.FaithfullyFlat)
    (hp : P h.regular_proj.pull.toRingHom) :
    P h.palgHom.toRingHom :=
  codescends_of_baseChange_square dp (h.generic hy).isBaseChange_translate
    hy.isBaseChange_translate (h.translate_inclusion hy) hp

lemma smooth_palgHom : h.palgHom.toRingHom.Smooth :=
  h.palg_codescends hy RingHom.Smooth.codescendsAlong_faithfullyFlat
    (h.regular_proj.smooth_of_surjective h.surjective_proj)

lemma faithfullyFlat_palgHom : h.palgHom.toRingHom.FaithfullyFlat := by
  have hu := (h.generic hy).faithfullyFlat_translate
  have hg := h.regular_proj.faithfullyFlat_of_surjective h.surjective_proj
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective] at hu hg ⊢
  have hs : Function.Surjective (PrimeSpectrum.comap
      (hy.translate.toRingHom.comp h.palgHom.toRingHom)) := by
    rw [show hy.translate.toRingHom.comp h.palgHom.toRingHom =
        h.regular_proj.pull.toRingHom.comp (h.generic hy).translate.toRingHom from
      RingHom.ext (h.translate_inclusion hy), PrimeSpectrum.comap_comp]
    exact hu.2.comp hg.2
  rw [PrimeSpectrum.comap_comp] at hs
  exact ⟨(h.smooth_palgHom hy).flat, Function.Surjective.of_comp hs⟩

lemma smooth : letI := h.palgAlgebra; Algebra.Smooth X.palg Y.palg :=
  h.smooth_palgHom hy

lemma faithfullyFlat : letI := h.palgAlgebra; Module.FaithfullyFlat X.palg Y.palg :=
  h.faithfullyFlat_palgHom hy

lemma mem_palg_iff (z : Y.palg) :
    z.val ∈ X.palg ↔
      ∀ g k : Y.group, k ∈ h.proj.ker → (hy.translate z).val (g * k) = (hy.translate z).val g := by
  rw [← h.regular_proj.range_pull_iff, ← mem_range_of_baseChange_square
    (h.generic hy).isBaseChange_translate hy.isBaseChange_translate (h.translate_inclusion hy)]
  refine ⟨fun hz => ⟨⟨_,hz⟩,rfl⟩, ?_⟩
  rintro ⟨z,rfl⟩
  rw [palgHom_val]
  exact z.prop

lemma contract_palg : Y.palg ⊓ X.pfld.toSubalgebra = X.palg := by
  refine le_antisymm ?_ (le_inf h.matrixAlg_le X.palg_le_pfld)
  rintro z ⟨hz,hz'⟩
  obtain ⟨a,b,hb,e⟩ := X.mem_pfld_iff.mp hz'
  have e' : a.val = b.val * z := by rw [e, mul_comm, div_mul_cancel₀ _ hb]
  let := h.palgAlgebra
  have := h.faithfullyFlat hy
  have : b ∣ a := by
    apply Ideal.mem_span_singleton.mp
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := Y.palg) (Ideal.span {b}),
      Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton]
    exact ⟨⟨z,hz⟩,Subtype.ext (show (h.palgHom a).val = (h.palgHom b).val * z from by
      rw [palgHom_val, palgHom_val, e'])⟩
  obtain ⟨c,rfl⟩ := this
  rw [← (show c.val = z from mul_left_cancel₀ hb e')]
  exact c.prop

end GeneratedBy

end RSys
end OAI.NumberTheory.Transcendence.Groups
