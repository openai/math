module

public import OAI.NumberTheory.Transcendence.Exponential.CharObstruction
public import OAI.NumberTheory.Transcendence.Groups.MatrixFieldMore
import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Basic consequences of character obstruction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Matrix Groups Arith IntermediateField

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (GL n ℂ)} {p : G}

namespace CharObstruction

variable (h : CharObstruction G p) (σ : Scale)

include h σ

/-- Genericity over the algebraic numbers, in the ordinary field. -/
theorem generic : zClosureOver qbar {p.val} = (G : Set (GL n ℂ)) := by
  simpa only [zClosureOver_bot, zClosureOver_map_gl] using (h σ ⊥ bot_le).generic

/-- The instance in the ordinary field, over the algebraic numbers. -/
theorem exact : CharObstructionAt G p (AlgHom.id qbar ℂ) ⊥ where
  generic := by simpa only [zClosureOver_bot, zClosureOver_map_gl] using (h.generic σ)
  obstruction β hβ := by
    obtain ⟨a, ha, χ, hc, hr, hz⟩ := (h σ ⊥ bot_le).obstruction β (by
      rw [bot_sup_eq, ← mem_acl, map_mem_acl, mem_acl]
      rwa [bot_sup_eq, IntermediateField.map_id, AlgHom.id_apply] at hβ)
    refine ⟨a, ha, χ, hc, hr, ?_⟩
    rw [← mem_acl, AlgHom.id_apply, ← map_mem_acl σ.ι, IntermediateField.map_bot, mem_acl]
    exact hz

/-- If an exponential is algebraic over the period field, some power is up to an
algebraic number a character value. -/
theorem obstruction_exact (β : qbar)
    (H : IsAlgebraic ↥(matrixField qbar p.val) (Complex.exp β)) :
    ∃ (a : ℕ), 0 < a ∧ ∃ (χ : G →* ℂˣ), Regular χ ∧ RationalOn qbar χ ∧
      (Complex.exp β)^a / (χ p : ℂ) ∈ qbar := by
  obtain ⟨a, ha, χ, hc, hr, hz⟩ := (h.exact σ).obstruction β (by
    rwa [bot_sup_eq, IntermediateField.map_id, AlgHom.id_apply])
  rw [AlgHom.id_apply, ← mem_acl, acl_bot, mem_algebraicClosure_iff,
    isAlgebraic_iff_mem] at hz
  exact ⟨a, ha, χ, hc, hr, hz⟩

theorem definedOver : DefinedOver qbar (G : Set (GL n ℂ)) := by
  rw [← h.generic σ]
  exact definedOver_zClosureOver

theorem zClosed : ZClosed (G : Set (GL n ℂ)) := by
  rw [← h.generic σ]
  exact zClosed_zClosureOver

end CharObstruction

variable {ι : ℂ →ₐ[qbar] ℂ} {K : IntermediateField qbar ℂ}

/-- The character obstruction is invariant under change of algebraic basepoint. -/
theorem CharObstructionAt.translate (h : CharObstructionAt G p ι K)
    (g : G) (hg : IsRationalPoint qbar g.val) :
    CharObstructionAt G (g * p) ι K where
  generic := by
    have hclosed : ZClosed (G : Set (GL n ℂ)) := h.generic ▸ zClosed_zClosureOver
    have hover : DefinedOver K (G : Set (GL n ℂ)) := h.generic ▸ definedOver_zClosureOver
    obtain ⟨τ, hτ, e⟩ := exists_twist_gl ι g.val
    rw [Subgroup.coe_mul, map_mul, ← e, hg τ hτ]
    let P := GeneralLinearGroup.map ι.toRingHom p.val
    apply Set.Subset.antisymm
    · refine zClosureOver_minimal (Set.singleton_subset_iff.mpr (G.mul_mem g.prop ?_))
        hclosed hover
      exact h.generic.le (subset_zClosureOver (Set.mem_singleton P))
    · intro x hx
      have hx' : g.val⁻¹ * x ∈ zClosureOver K {P} :=
        h.generic.symm ▸ G.mul_mem (G.inv_mem g.prop) hx
      rw [← mul_inv_cancel_left g.val x]
      exact (regular_const.mul regular_id).mapsTo_zClosureOver
        ((equivariantOver_const (hg.mono K)).mul equivariantOver_id)
        (Set.mapsTo_singleton.mpr (Set.mem_singleton _)) hx'
  obstruction β H := by
    rw [IsRationalPoint.matrixField_eq (q := p.val) (by simpa using hg)] at H
    obtain ⟨a, ha, χ, hc, hr, hz⟩ := h.obstruction β H
    refine ⟨a, ha, χ, hc, hr, ?_⟩
    rw [map_mul, Units.val_mul, mul_comm, ← div_div, map_div₀, ← mem_acl]
    refine K.acl.div_mem (mem_acl.mpr hz) ?_
    obtain ⟨c, he⟩ := isRationalPoint_iff.mp (isRationalPoint_units_iff.mp
      (hr.isRationalPoint hg))
    rw [← he, ι.commutes]
    exact K.acl.algebraMap_mem c

theorem CharObstruction.translate (h : CharObstruction G p) {p' : G}
    (hp' : IsRationalPoint qbar (p'.val * p.val⁻¹)) : CharObstruction G p' :=
  fun σ K hK => by simpa using (h σ K hK).translate (p' * p⁻¹) hp'

theorem CharObstruction.torsor (h : CharObstruction G p)
    {P : GL n ℂ} (hP : IsRationalPoint qbar (P * p.val⁻¹)) :
    TorsorCharObstruction G P := by
  intro p' hp'
  exact h.translate (by simpa [mul_assoc] using hp'.inv.mul hP)

end OAI.NumberTheory.Transcendence.Exponential
