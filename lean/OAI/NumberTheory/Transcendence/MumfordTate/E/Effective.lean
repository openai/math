module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.EffectiveDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MomentTheorem
public import OAI.NumberTheory.Transcendence.Eff.Tactic
import OAI.NumberTheory.Transcendence.MumfordTate.E.OracleTheorem
import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
import OAI.NumberTheory.Transcendence.Eff.Nonuniform

/-!
# Algorithms from orbit guard data

Effective tensor upgrade of the moment argument. Final product:
`EffectiveOfData.assemblyStep`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence
open Effective Groups Matrix

namespace Groups.Moment

instance rep {n : Type} [DecidableEq n] [Fintype n] [ERep n] : ERep (Moment n) :=
  ⟨fun μ => getE μ.e ∧ₑ getE μ.p⟩

local macro "MOM " n:ident ", " b:term : term =>
  `(Can (ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n], $b))

@[effect] theorem can_e : MOM n, getE (@Moment.e n _ _) := by
  eff_intro' n (μ,h)
  eff_apply h eff_fst

@[effect] theorem can_p : MOM n, getE (@Moment.p n _ _) := by
  eff_intro' n (μ,h)
  eff_apply h eff_snd

@[effect] theorem can_mk : MOM n, getE (@Moment.mk n _ _) := by
  eff_intro' n e p
  eff_change getE e ∧ₑ getE p
  eff

@[effect] theorem can_one : MOM n, getE (@Moment.one n _ _) := by
  eff_expand one
  eff

@[effect] theorem can_plus : MOM n, getE (@Moment.plus n _ _) := by
  eff_expand plus
  eff

@[effect] theorem can_tens : MOM n, getE (@Moment.tens n _ _) := by
  eff_expand tens
  eff

@[effect] theorem can_col : MOM n, getE (@Moment.col n _ _) := by
  eff_expand col
  eff

@[effect] theorem can_dualCol : MOM n, getE (@Moment.dualCol n _ _) := by
  eff_expand dualCol
  eff

@[effect] theorem can_seed : MOM n, getE (@Moment.seed n _ _) := by
  eff_expand seed
  eff

@[effect] theorem can_full : MOM n, getE (@Moment.full n _ _) := by
  eff_intro' n t
  eff_apply can_nat_induction
  · rw [full]
    eff
  · eff_intro' d
    rw [full]
    eff

@[effect] theorem can_input : MOM n, finData n ⟶ₑ getE (@Moment.input n _ _) := by
  eff_intro' n μ
  have h : glEntries (1 : GL n ℤ) = fun i => (1 : Matrix n n ℤ) i.2.1 i.2.2 := by
    funext ⟨b, i, j⟩
    cases b <;> simp
  unfold input value
  rw [h]
  eff

@[effect] theorem can_expand_int : MOM n, finData n ⟶ₑ
    INPUT (μ : Moment n) (v : μ.idx → ℤ), getE (μ.expand v) := by
  eff_intro' n μ v
  rw [expand_apply, poly_int]
  eff

end Groups.Moment

namespace MumfordTate.E

@[effect] theorem can_equations :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ getE (@equations n _ _)) := by
  eff_expand equations
  eff

/-- Any realizable exact tensor oracle implies the qualitative hypothesis. -/
lemma tensorOrbit_of_exact {Γ n : Type} [Group Γ] [DecidableEq n] [Fintype n] [ERep n]
    (hn : Can (finData n)) {ρ : Γ →* GL n ZHat}
    (h : Can (TensorExact ρ)) : TensorOrbit ρ := by
  intro e v
  have he : Eff e := Can.of_enumerate (by eff) e
  have hv : Eff v := Can.of_enumerate (by eff) v
  obtain ⟨⟨W, d⟩, hc, _⟩ := can_eFind_iff.mp ((h.input he).input hv)
  exact ⟨W, d, hc⟩

/-- Compute equations and exceptions by the moment method. -/
theorem can_computeEquations :
    Can (ALL (Γ : Type) [Group Γ] (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (ρ : Γ →* GL n ZHat), finData n ⟶ₑ TensorExact ρ ⟶ₑ ComputeEquations ρ) := by
  eff_intro' Γ n ρ +_ +h b
  eff_obtain t ht : listAll n
  · eff
  let μ := Moment.full t b
  eff_obtain z hz := h μ.e μ.input
  · eff
  · eff
  eff_obtain l hl : listAll ↥z.1.dual.s
  · eff
  eff_use (z.2, equations μ z.1 l)
  · eff
  · exact MomentCert.equationsCert ⟨complete_full ht b, hz⟩ hl

theorem can_effectiveConclusion [OracleToolkit] [TensorToolkit] :
    Can (ALL (Γ : Type) [Group Γ] (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (ρ : Γ →* GL n ZHat), finData n ⟶ₑ InputData ρ ⟶ₑ EffectiveConclusion ρ) := by
  eff_intro' Γ n ρ +hn
  eff_have h := TensorToolkit.exactOf n Γ ρ
  · eff
  · eff
  · eff
  eff_split
  · eff_split
    · eff_change OrbitExact ((TensorExpr.x).eval.comp ρ)
      eff
    eff [OracleToolkit.congruences, can_computeEquations]
  · exact (tensorOrbit_of_exact hn.can h.can).conclusion

/-- From guard data also obtain guard data for extracted systems. -/
theorem can_inputData_extract [OracleToolkit] [TensorToolkit] :
    Can (ALL (Γ : Type) [Group Γ] (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (ρ : Γ →* GL n ZHat) (m : Type) [DecidableEq m] [Fintype m] [ERep m],
      finData n ⟶ₑ finData m ⟶ₑ InputData ρ ⟶ₑ
      INPUT (e : TensorExpr) (A : Matrix m (e.idx n) ℚ) (B : Matrix (e.idx n) m ℚ),
      ALL (τ : Γ →* GL m ZHat) (_ : Extract τ (e.eval.comp ρ) A B), InputData τ) := by
  eff_intro' Γ n ρ m e A B τ h
  eff_split
  · eff_apply OracleToolkit.extract m (e.idx n) Γ τ (e.eval.comp ρ) A B h <;>
      eff [TensorToolkit.rho]
  · eff_apply TensorToolkit.extract m n Γ τ ρ e A B h <;> eff

theorem EffectiveOfData.assemblyStep [OracleToolkit] [TensorToolkit] : EffectiveOfData := by
  refine ⟨can_effectiveConclusion, ?_⟩
  eff_intro' Γ n ρ m e A B τ h
  eff_apply can_effectiveConclusion
  · eff
  eff_apply can_inputData_extract Γ n ρ m e A B τ h <;> eff

end MumfordTate.E
end OAI.NumberTheory.Transcendence
