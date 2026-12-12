module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorComponent
public import OAI.NumberTheory.Transcendence.MumfordTate.A.AnchorOrbit
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Components
public import OAI.NumberTheory.Transcendence.Torsion.Integralizable
public import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleTheorem
public import OAI.NumberTheory.Transcendence.Eff.GaloisTransversal

/-! # Adelic digits and coset representatives -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective.Anchor

open Deep MumfordTate Groups FiniteGal Arith.Local
open scoped KZScope PeriodScope

variable (pp : PP) [Rich pp] [Toolkit] [FiniteGamma] [Cell.EtActionFacts]

private theorem digits_forward : Can (
    EGEO pp K n X, ALL σ : GK K, getE (σ.val : qbar → qbar) ⟶ₑ
      INPUT i j, J.digits fun p => (X.rhoAdic p σ).val i j) := by
  eff_intro' K n X hX σ i j
  eff_obtain e he := (can_extractor pp) K n X hX
  · eff
  · eff
  · eff
  eff_obtain a ha := E.can_clears _ _ e.left
  · eff
  · eff
  · eff
  eff_obtain b hb := E.can_clears _ _ e.right
  · eff
  · eff
  · eff
  let z := a.2.map (Int.castRingHom ZHat) * (e.tensorRep K σ).val *
      b.2.map (Int.castRingHom ZHat)
  eff_use a.1 * b.1
  eff_use z i j
  eff_split
  · eff
  eff_split
  · eff_intro k _
    eff_have g := cylinder.eval (GK K) Subtype.val
      (fun σ => getE (GeneralLinearGroup.map (ZHat.mod k) (e.tensorRep K σ))) σ
    · eff_apply tensorGalData n K e k <;> eff
    · eff
    eff_have : getE ((e.tensorRep K σ).val.map (ZHat.mod k))
    · eff_apply g eff_fst eff_stop
    eff_change getE (z.map (ZHat.mod k) i j)
    unfold z
    rw [Matrix.map_mul, Matrix.map_mul, matrix_map_map_int, matrix_map_map_int]
    eff
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p => ?_⟩
  have hz : z.map (ZHat.std p) = (a.1 * b.1) • (X.rho p σ).val := by
    rw [he.rho]
    unfold z
    rw [Matrix.map_mul, Matrix.map_mul, matrix_map_map_int, matrix_map_map_int,
      ha.map_complex, hb.map_complex, realize_val, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, mul_smul]
  rw [← (compared hX).etale.map_rhoAdic] at hz
  apply (stdEmb p).injective
  rw [← nsmul_eq_mul, map_nsmul]
  exact congrArg (fun m => m i j) hz.symm

/-- Digits at a given Galois automorphism. -/
theorem can_digits : Can (
    EGEO pp K n X, ALL σ : GK K, getE (σ.val : qbar → qbar) ⟶ₑ
      INPUT i, J.digits fun p => glEntries (X.rhoAdic p σ) i) := by
  eff_intro' K n X hX σ i
  eff_cases h : i.1 = true
  · eff
  · have e (p) : glEntries (X.rhoAdic p σ) i = (X.rhoAdic p σ⁻¹).val i.2.1 i.2.2 := by
      rw [show X.rhoAdic p σ⁻¹ = _ from map_inv ((compared hX).etale.rhoAdicHom p) σ]
      rcases i with ⟨(_|_),_⟩
      · cases h
      · rfl
    simp only [e]
    eff_have : getE ((σ⁻¹).val : qbar → qbar)
    · eff_intro x
      eff_search_eq fun y => σ.val y = x
      · intro y
        exact σ.val.eq_symm_apply.symm
      · eff
      · eff
    eff_apply (digits_forward pp) K n X hX <;> eff
  · have e (p) : glEntries (X.rhoAdic p σ) i = (X.rhoAdic p σ).val i.2.1 i.2.2 := by
      rcases i with ⟨(_|_),_⟩
      · rfl
      · exact (h rfl).elim
    simp only [e]
    eff_apply (digits_forward pp) K n X hX <;> eff

theorem components : SysReduction (sysPeriodData (Geometric pp)) J.componentsData := by
  apply sysReduction
  eff_intro' K n X hX
  eff_have := (can_componentField pp) K n X hX
  · eff
  · eff
  · eff
  eff_split
  · eff
  eff_obtain d f hf := can_GK_representatives K X.componentField
  · eff
  · eff
  eff_use ⟨d,f⟩
  eff_split
  · eff_split
    · eff_change getE d
      eff
    eff_intro i
    eff_split
    · eff_change getE ((f i).val : qbar → qbar)
      eff
    eff_intro j
    eff_apply (can_digits pp) K n X hX (f i) j
    all_goals eff
  · exact hf

end OAI.NumberTheory.Transcendence.Effective.Anchor
