module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.MumfordTate.G.Arithmetic
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
import OAI.NumberTheory.Transcendence.Groups.RSys.Generic
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.NumberTheory.Transcendence.Groups.MatrixFieldMore
import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# Component field

The kernel fixing components corresponds exactly to the algebraic part
of the period field. Also the remaining parts of `ComponentComparison`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n}

lemma Etale.exists_kernel [NumberField K] (h : X.Etale) (ℓ : Nat.Primes) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), K ≤ L ∧
      ∀ σ : GK K,
        X.rho ℓ σ ∈ zIdentityComponent X.group ↔ σ.val ∈ GK L := by
  let H := (zIdentityComponent X.group).comap (h.rhoHom ℓ)
  obtain ⟨s, hs, he⟩ :=
    zInducing_subtype_val.zOpen_iff.mp (zOpen_zIdentityComponent X.group)
  have e : X.rho ℓ ⁻¹' s = H := by
    ext σ
    exact Set.ext_iff.mp he ⟨_, X.rho_mem_group ℓ σ⟩
  have ho : IsOpen (H : Set (GK K)) := by
    let := zariski (GL n ℂ)
    exact e ▸ IsOpen.preimage (h.continuous_rho ℓ) hs
  obtain ⟨L, hL, hKL, eq⟩ := exists_GKrel_eq H ho
  exact ⟨L, hL, hKL, fun σ => Set.ext_iff.mp (congrArg SetLike.coe eq.symm) σ⟩

namespace Comparison

variable (h : X.Comparison)
include h

lemma jump_mem_mt_iff (ℓ) {σ : GalC} (hσ : Fixes σ K) :
    X.jump σ ∈ X.mt RI.hod ↔ X.rho ℓ hσ.resGK ∈ X.mt RI.hod := by
  rw [h.mt_eq, ← (zIdentityComponent _).mul_mem_cancel_right
    (h.jump_component ℓ hσ), mul_inv_cancel_left]

variable [NumberField K]

lemma exists_matches_period {σ : GalC} (hσ : Fixes σ K)
    (hj : X.jump σ ∈ X.mt RI.hod) :
    ∃ τ : GalC, Fixes τ qbar ∧ twist τ X.P = twist σ X.P := by
  have dim (q : GL n ℂ) : zdim (zClosureOver qbar {q}) = zdim (zClosureOver K {q}) := by
    apply Nat.cast_injective (R := Cardinal.{0})
    exact (trdeg_matrixField _ _).symm.trans
      ((trdeg_matrixField_qbar K q).symm.trans (trdeg_matrixField _ _))
  apply zClosureOver_singleton_eq_iff.mp
  refine (zClosureOver_singleton_eq_of_zdim_le ?_ ?_).symm
  · rw [h.generic_qbar]
    exact hj
  · rw [dim, dim, zClosureOver_singleton_eq_of_twist hσ]

lemma fixes_of_jump_mem {σ : GalC} (hσ : Fixes σ K)
    (hj : X.jump σ ∈ X.mt RI.hod) : Fixes σ X.componentField := by
  obtain ⟨τ, hτ, e⟩ := h.exists_matches_period hσ hj
  have hk : Fixes τ K := fun x => hτ ⟨_, nf_le_qbar K x.prop⟩
  have hm := (hσ.trans hk.symm).matrixField (p := X.P) (by rw [twist_trans, ← e, twist_symm_twist])
  rintro ⟨x, hx, hx'⟩
  exact (τ.symm_apply_eq.mp (hm ⟨x, hx⟩)).trans (hτ ⟨x, hx'⟩)

lemma kernel_field (ℓ) : NumberField X.componentField ∧
    ∀ σ : GK K, X.rho ℓ σ ∈ X.mt RI.hod ↔ σ.val ∈ GK X.componentField := by
  obtain ⟨L, hL, hKL, eq⟩ := h.etale.exists_kernel ℓ
  rw [← h.mt_eq] at eq
  have hf {σ : GalC} (hσ : Fixes σ K) :
      X.jump σ ∈ X.mt RI.hod ↔ Fixes σ L :=
    (h.jump_mem_mt_iff ℓ hσ).trans ((eq _).trans galCRes_mem_GK)
  suffices X.componentField = L by rwa [this, and_iff_right hL]
  apply le_antisymm
  · intro x hx
    refine isRationalPoint_iff_mem.mp ?_
    intro σ hσ
    have hk : Fixes σ K := fun x => hσ ⟨_, hKL x.prop⟩
    exact h.fixes_of_jump_mem hk ((hf hk).mpr hσ) ⟨x, hx⟩
  refine le_inf ?_ (nf_le_qbar L)
  intro x hx
  change x ∈ matrixField K X.P
  refine isRationalPoint_iff_mem.mp ?_
  intro σ hσ
  have hk : Fixes σ K := fun a => hσ ⟨_, (matrixField K X.P).algebraMap_mem a⟩
  exact (hf hk).mp (by
    rw [jump, isRationalPoint_matrixField K X.P σ hσ, inv_mul_cancel]; exact Subgroup.one_mem _)
      ⟨x, hx⟩

lemma numberField : NumberField X.componentField := (h.kernel_field ⟨2, Nat.prime_two⟩).1

lemma kernel (ℓ σ) : X.rho ℓ σ ∈ X.mt RI.hod ↔ σ.val ∈ GK X.componentField :=
  (h.kernel_field ℓ).2 σ

lemma fixed_field (ℓ) (x : qbar) :
    (x : ℂ) ∈ X.componentField ↔
      ∀ σ, X.rho ℓ σ ∈ X.mt RI.hod → σ.val x = x := by
  simp_rw [h.kernel, ← forall_GK_apply_eq_iff]
  exact ⟨fun e _ hm => e _ hm,
    fun e g hm => e ⟨g, GK_antitone X.le_componentField hm⟩ hm⟩

end Comparison

namespace Comparison

variable (h : X.Comparison)
include h

lemma component {g} (hg : g ∈ X.group) :
    X.componentOf g = {q | g⁻¹ * q ∈ X.mt RI.hod} := by
  rw [componentOf, ← smul_zIdentityComponent_eq hg, h.mt_eq]
  ext
  exact Set.mem_smul_set_iff_inv_smul_mem

lemma definedOver_component {g} (hg : g ∈ X.group) : DefinedOver ℚ (X.componentOf g) := by
  rw [h.component hg]
  intro σ hσ q hq
  have h1 := (X.definedOver_mt RI.hod) σ hσ hq
  rw [twist_mul, twist_inv] at h1
  have h2 := h.twists hg σ
  rw [← h.mt_eq] at h2
  have := (X.mt RI.hod).mul_mem h2 h1
  rwa [mul_assoc, mul_inv_cancel_left] at this

lemma zClosed_component {g} (hg : g ∈ X.group) : ZClosed (X.componentOf g) := by
  rw [h.component hg]
  exact (X.zClosed_mt RI.hod).preimage (regular_const.mul regular_id)

omit h in
lemma group_over (F : Type) [Field F] [Algebra F ℂ] :
    relationLocus F X.group = SetLike.coe X.group :=
  (relationLocus_eq ..).trans (X.zClosed_group.zClosureOver_eq (X.definedOver_group.of_rat F))

lemma monodromy_closure (ℓ) : zClosure (Set.range (X.rho ℓ)) = SetLike.coe X.group := by
  rw [← h.etale.coe_etGroup, h.etGroup_eq]

lemma monodromy_relationLocus (ℓ) (F : Type) [Field F] [Algebra F ℂ] :
    relationLocus F (Set.range (X.rho ℓ)) = SetLike.coe X.group := by
  rw [relationLocus_eq, ← zClosureOver_zClosure, h.monodromy_closure,
    ← relationLocus_eq, group_over]

lemma hits_component {g} (hg : g ∈ X.group) (ℓ) :
    ∃ σ, X.rho ℓ σ ∈ X.componentOf g := by
  let := zariski (GL n ℂ)
  obtain ⟨s, hs, he⟩ :=
    zInducing_subtype_val.zOpen_iff.mp (zOpen_zIdentityComponent X.group)
  have e (q) (hq : q ∈ X.group) : q ∈ s ↔ q ∈ zIdentityComponent X.group :=
    Set.ext_iff.mp he ⟨q, hq⟩
  have ho := hs.preimage ((regular_const (y := g⁻¹)).mul regular_id)
  obtain ⟨q, hq, σ, rfl⟩ := mem_closure_iff.mp ((h.monodromy_closure ℓ).ge hg) _ ho
    (by
      change g⁻¹ * g ∈ s
      rw [inv_mul_cancel]
      exact (e _ X.group.one_mem).mpr (Subgroup.one_mem _))
  rw [h.component hg, h.mt_eq]
  exact ⟨σ, (e _ (X.group.mul_mem (X.group.inv_mem hg) (X.rho_mem_group ℓ σ))).mp hq⟩

variable [NumberField K]

lemma same_component (ℓ ℓ' σ) : X.rho ℓ' σ ∈ X.componentOf (X.rho ℓ σ) := by
  rw [h.component (X.rho_mem_group ℓ σ), Set.mem_ofPred, h.mt_eq]
  obtain ⟨σ, hσ, rfl⟩ := exists_resGK σ
  have := (zIdentityComponent X.group).mul_mem
    ((zIdentityComponent X.group).inv_mem (h.jump_component ℓ hσ)) (h.jump_component ℓ' hσ)
  simpa [mul_assoc] using this

lemma componentComparison : X.ComponentComparison where
  component := h.component
  component_over_Q hg :=
    (relationLocus_eq ..).trans
      ((h.zClosed_component hg).zClosureOver_eq (h.definedOver_component hg))
  group_over_Q := group_over ℚ
  monodromy_closure := h.monodromy_closure
  monodromy_closure_adic ℓ := by
    let := (Arith.Local.stdEmb ℓ).toAlgebra
    exact h.monodromy_relationLocus ℓ _
  same_component := h.same_component
  hits_component hg := h.hits_component hg
  kernel := h.kernel
  numberField := h.numberField
  fixed_field := h.fixed_field

lemma base_componentField_group :
    (X.base X.le_componentField).group = X.mt RI.hod := by
  have := h.numberField
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  apply le_antisymm _ ((X.base X.le_componentField).mt_le_group RI.hod)
  rw [← (h.toArithmeticComparison.base _ h.mhs).etGroup_eq ℓ]
  exact (etGroup_le_iff (X.zClosed_mt _)).mpr (fun σ => (h.kernel ℓ _).mpr σ.prop)

end Comparison
end OAI.NumberTheory.Transcendence.Groups.RSys
