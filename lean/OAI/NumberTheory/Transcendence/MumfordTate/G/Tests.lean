module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.G.Component
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup
import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Algebraicity and Galois tests

Derivations of the Hodge tests given comparison and the interpretation
of Hodge notions via MT.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Comparison

open Matrix MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n} (h : X.Comparison)
include h

lemma mt_le_iff_index (ℓ : Nat.Primes) (H : Subgroup (GL n ℂ)) (hz : ZClosed (SetLike.coe H)) :
    X.mt RI.hod ≤ H ↔ (H.comap (h.etale.rhoHom ℓ)).index ≠ 0 := by
  have e : X.etGroup ℓ = zSubgroupClosure (h.etale.rhoHom ℓ).range := rfl
  rw [h.mt_eq, ← h.etGroup_eq ℓ, Subgroup.index_comap, hz.relIndex_ne_zero_iff,
    e, zIdentityComponent_zSubgroupClosure, zSubgroupClosure_le_iff hz]
  rfl

lemma mt_le_iff_open_subgroup (ℓ : Nat.Primes)
    (H : Subgroup (GL n ℂ)) (hz : ZClosed (SetLike.coe H)) :
    X.mt RI.hod ≤ H ↔ ∃ U : Subgroup (GK K), IsOpen (SetLike.coe U) ∧
      ∀ σ ∈ U, X.rho ℓ σ ∈ H := by
  rw [h.mt_le_iff_index ℓ H hz, ← Subgroup.finiteIndex_iff]
  constructor
  · intro hindex
    let := zariski (GL n ℂ)
    exact ⟨_, (H.comap (h.etale.rhoHom ℓ)).isOpen_of_isClosed_of_finiteIndex
      (IsClosed.preimage (h.etale.continuous_rho ℓ) hz), fun _ hσ => hσ⟩
  · rintro ⟨U, ho, hr⟩
    have := U.quotient_finite_of_isOpen ho
    have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.finiteIndex_of_le (H := U) hr

lemma mt_le_stabilizer_iff (ℓ : Nat.Primes)
    {S : Type*} [MulAction (GL n ℂ) S] (x : S)
    (hz : ZClosed (SetLike.coe (MulAction.stabilizer (GL n ℂ) x))) :
    X.mt RI.hod ≤ MulAction.stabilizer (GL n ℂ) x ↔
      (Set.range (fun σ => X.rho ℓ σ • x)).Finite := by
  rw [h.mt_le_iff_index ℓ _ hz]
  let := MulAction.compHom S (h.etale.rhoHom ℓ)
  change (MulAction.stabilizer (GK K) x).index ≠ 0 ↔ (MulAction.orbit (GK K) x).Finite
  rw [MulAction.index_stabilizer]
  exact ⟨Set.finite_of_ncard_ne_zero, fun hf => ((Set.ncard_pos hf).mpr (Set.range_nonempty _)).ne'⟩

variable [NumberField K] {M : MHS n}

lemma vectorTests (v : n → ℂ) (hm : M.IsHodge v ↔
    IsRationalPoint ℚ v ∧ ∀ g ∈ X.mt RI.hod, g.val *ᵥ v = v) :
    X.VectorTests M v where
  algebraic hv := by
    rw [hm, ← h.group_restrict_qbar, ← isInvariant_iff_group,
      h.generic_restrict_qbar.isInvariant_iff, and_iff_right hv, restrict_P]
  finite_orbit hv ℓ := by
    rw [hm, and_iff_right hv]
    exact h.mt_le_stabilizer_iff ℓ v (zClosed_stabilizer_vec v)
  fixed hv ℓ σ hs := (hm.mp hv).2 _ ((h.kernel ℓ σ).mpr hs)
  over hv := by
    have hi : (X.base X.le_componentField).IsInvariant v := by
      rwa [isInvariant_iff_group, h.base_componentField_group, ← hm]
    exact hi.rat_dR
  pp hv p ι := by
    rw [RSys.pp, Units.val_mul, ← mulVec_mulVec, (hm.mp hv).2 _
      (h.mt_eq.ge (h.pad_mem p ι))]

open scoped Pointwise in
lemma subspaceTests (U : Submodule ℂ (n → ℂ)) (hm : M.IsSub U ↔
    DefinedOver ℚ (SetLike.coe U) ∧ ∀ g ∈ X.mt RI.hod, MatStable g.val U) :
    X.SubspaceTests M U where
  stable hu ℓ hs := (h.toArithmeticComparison.isSub_iff_et ℓ).mpr ⟨hu, hs⟩
  algebraic hu := by
    rw [hm, ← h.group_restrict_qbar, ← isSub_iff_group,
      h.generic_restrict_qbar.isSub_iff, and_iff_right hu]
    rfl
  finite_orbit hu ℓ := by
    rw [hm, and_iff_right hu]
    simp_rw [← mem_glSubStabilizer]
    exact h.mt_le_stabilizer_iff ℓ U (zClosed_glSubStabilizer U)
  descends hu := by
    rwa [isSub_iff_group, h.base_componentField_group, ← hm]
  pp hu p ι := by
    have hi : (X.restrict qbar RI.hod).IsSub U := by
      rwa [isSub_iff_group, h.group_restrict_qbar, ← hm]
    exact hi.glSub_eq (h.generic_restrict_qbar.le (h.pp_mem p ι))

lemma endomorphismTests (f : Matrix n n ℂ) (hm : M.IsHom M f ↔
    IsRationalPoint ℚ f ∧ ∀ g ∈ X.mt RI.hod, f * g.val = g.val * f) :
    X.EndomorphismTests M f where
  algebraic hf := by
    rw [hm, ← h.group_restrict_qbar, ← isHom_self_iff_group,
      h.generic_restrict_qbar.isHom_self_iff, and_iff_right hf]
    rfl
  open_subgroup hf ℓ := by
    let adj : GL n ℂ →* GL (n × n) ℂ := glTens.comp (glDual.prod (MonoidHom.id _))
    let H := (MulAction.stabilizer _ f.vec).comap adj
    have e (g) : g ∈ H ↔ f * g.val = g.val * f := glTens_dual_vec_iff ..
    have hz : ZClosed (SetLike.coe H) := by
      have hr : Regular adj := regular_glTens.comp (regular_glDual.prodMk regular_id)
      exact (zClosed_stabilizer_vec f.vec).comap hr
    rw [hm, and_iff_right hf]
    simp_rw [← e]
    exact h.mt_le_iff_open_subgroup ℓ H hz

end OAI.NumberTheory.Transcendence.Groups.RSys.Comparison

/-! ## Also: semisimplicity -/

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

lemma ssRep_of_map {G k L : Type*} [Monoid G] [Field k] [Field L]
    (f : G →* GL n k) (e : k →+* L)
    (hs : (toRep ((GeneralLinearGroup.map e).comp f)).IsSemisimpleRepresentation) :
    (toRep f).IsSemisimpleRepresentation := by
  let := e.toAlgebra
  let i := Algebra.linearMap k L
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr e.injective)
  let ρ := toRep f
  let τ := toRep ((GeneralLinearGroup.map e).comp f)
  let j := i.compLeft n
  let t := r.compLeft n
  have hj (g v) : j (ρ g v) = τ g (j v) := funext (e.map_mulVec _ _)
  have ht (g v) : t (τ g v) = ρ g (t v) := by
    funext b
    change r (∑ c, (f g) b c • v c) = ∑ c, (f g) b c • r (v c)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun _ _ => map_smul r _ _)
  apply ssRep_iff_proj.mpr
  intro U hU
  let V : Submodule L (n → L) := {
    carrier := {v | ∀ a : L, t (a • v) ∈ U}
    zero_mem' := by simp
    add_mem' := fun hx hy a => by rw [smul_add, map_add]; exact U.add_mem (hx a) (hy a)
    smul_mem' := fun a _ hx b => by rw [smul_smul]; exact hx _
  }
  have hv {v} (h : v ∈ U) : j v ∈ V := by
    intro a
    have e : t (a • j v) = r a • v := by
      funext c
      change r (a * e (v c)) = r a * v c
      rw [mul_comm, mul_comm (r a)]
      exact map_smul r (v c) a
    rw [e]
    exact U.smul_mem _ h
  have hsV : RepStable τ V := by
    intro g v hv a
    rw [← map_smul, ht]
    exact hU g (hv a)
  obtain ⟨p, hp, hc⟩ := hsV.exists_proj hs
  refine ⟨t ∘ₗ p.restrictScalars k ∘ₗ j, ⟨fun v => ?_, fun v h => ?_⟩, fun g v => ?_⟩
  · change t (p (j v)) ∈ U
    simpa using hp.map_mem (j v) 1
  · change t (p (j v)) = v
    rw [hp.map_id _ (hv h)]
    exact funext fun c => DFunLike.congr_fun hr (v c)
  · change t (p (j (ρ g v))) = ρ g (t (p (j v)))
    rw [hj, hc, ht]

namespace RSys

open MumfordTate

variable {K : IntermediateField ℚ ℂ} {X : Sys K n}

lemma ArithmeticComparison.semisimple (h : X.ArithmeticComparison)
    (hr : Reductive X.group) (ℓ) :
    (toRep (h.etale.rhoAdicHom ℓ).toMonoidHom).IsSemisimpleRepresentation := by
  apply ssRep_of_map _ (Arith.Local.stdEmb ℓ)
  rw [show (GeneralLinearGroup.map _).comp _ = h.etale.rhoHom ℓ from
    MonoidHom.ext (h.etale.map_rhoAdic ℓ)]
  refine (ssRep_iff_of_repStable_iff (fun U => ?_)).mpr (hr.ssRep (coeffRegular_taut _))
  constructor
  · intro hu g
    exact matStable_etGroup hu ((h.etGroup_eq ℓ).ge g.prop)
  · intro hu σ
    exact hu ⟨_, X.rho_mem_group ℓ σ⟩

end RSys
end OAI.NumberTheory.Transcendence.Groups
