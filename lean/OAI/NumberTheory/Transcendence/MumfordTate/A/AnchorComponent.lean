module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorSearch

/-! # Computing the component field -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep MumfordTate Groups
open scoped KZScope PeriodScope

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {n : Type} [DecidableEq n] [Fintype n]

variable {pp : PP} [Rich pp]

lemma component_le {X : Sys K n} (hX : Geometric pp K X) (kl : K ≤ L) :
    X.componentField ≤ L ↔ ∀ g ∈ (X.base kl).group, g ∈ X.mt RI.hod := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have c := (compared hX).components
  have := c.numberField
  rw [← GK_le_iff]
  constructor
  · intro h
    change SetLike.coe (X.base kl).group ⊆ SetLike.coe (X.mt RI.hod)
    rw [← (compared (Rich.closed.base hX kl)).components.monodromy_closure p]
    refine zClosure_minimal ?_ (X.zClosed_mt _)
    rintro _ ⟨σ,rfl⟩
    rw [RSys.base_rho]
    exact (c.kernel p _).mpr (h σ.property)
  · intro h σ hσ
    have hs := h _ ((X.base kl).rho_mem_group p ⟨σ,hσ⟩)
    rw [RSys.base_rho, c.kernel] at hs
    exact hs

variable (pp) [Toolkit]

lemma can_component_le : Can (EGEO pp K n X, ENF L, ALL _ : K ≤ L,
    getE (X.componentField ≤ L)) := by
  eff_intro' K n X hX L kl
  eff_have := can_esa_mt K n X (compared hX)
  · eff
  · eff
  · eff
  eff_have := can_esa_group L n _ (compared (Rich.closed.base hX kl))
  · eff
  · eff
  · eff_change getE X.P
    eff
  rw [component_le hX kl]
  eff_apply esa.decide
  esa_eff

lemma semi_mem_component : Can (ENF K, EIX n, ALL X : Sys K n,
    getE X.P ⟶ₑ INPUT x : qbar, semi ((x : ℂ) ∈ X.componentField)) := by
  eff_intro' K n X x
  eff_change semi ((x : ℂ) ∈ matrixField K X.P ∧ (x : ℂ) ∈ qbar)
  rw [and_iff_left x.property, matrixField, IntermediateField.mem_adjoin_range_iff]
  eff

theorem can_componentField : Can (EGEO pp K n X, nfData X.componentField) := by
  eff_intro' K n X hX
  eff_obtain l hl : FIND l, X.componentField = K ⊔ genField l
  · eff_search
    · have := (compared hX).components.numberField
      obtain ⟨l,e⟩ := exists_genField X.componentField
      exact ⟨l, by rw [← e, sup_eq_right.mpr X.le_componentField]⟩
    · eff
    eff_intro l
    rw [le_antisymm_iff, sup_le_iff, and_iff_right X.le_componentField, genField_le]
    eff_have := (can_component_le pp) K n X hX (K ⊔ genField l) le_sup_left
    · eff
    · eff
    · eff
    · eff
    eff [semi_mem_component]
  rw [hl]
  eff

end OAI.NumberTheory.Transcendence.Effective.Anchor
