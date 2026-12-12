module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoTensor
public import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundAlgorithm
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConclusionDefs

/-! # Computing groups and torsors via KZ fractions -/

public section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate

namespace PeriodScope

/-- Universal effective binder: any finite basis index type. -/
scoped macro "EIX " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n], finData $n ⟶ₑ $t)

/-- Universal effective binder: any number field. -/
scoped macro "ENF " K:ident ", " t:term : term =>
  `(ALL ($K:ident : IntermediateField ℚ ℂ) [NumberField $K], nfData $K ⟶ₑ $t)

end PeriodScope

open scoped KZScope PeriodScope

@[effect]
lemma glEntries_eff : Can (
    EIX n,
    ALL (R : Type) [CommRing R] [ERep R], INPUT g : GL n R,
      getE (glEntries g)) := by
  eff_intro' n R g i
  eff_cases h : i.1 = true
  · eff
  · have : glEntries g i = g.inv i.2.1 i.2.2 := by
      rcases i with ⟨(_ | _),j,k⟩
      · cases h
      · rfl
    rw [this]; eff
  · have : glEntries g i = g.val i.2.1 i.2.2 := by
      rcases i with ⟨(_ | _),j,k⟩
      · rfl
      · exact (h rfl).elim
    rw [this]; eff

theorem can_glEquations_of_gens : Can (
    EIX n, ALL (R : Type) [Field R] [Algebra R ℂ] [ERep R]
      (s : Set (GL n ℂ)) (_ : zClosureOver R s = s),
      glGens R s ⟶ₑ glEquations R s) := by
  eff_intro' n R s h +g
  eff_obtain ps hp := g
  eff_use ps
  · eff
  exact ⟨hp, fun x => by rw [← glGens_cut_iff hp, h]⟩

theorem can_esa_of_glEquations [ESABase] : Can (
    EIX n, ALL (K : IntermediateField ℚ ℂ) (s : Set (GL n ℂ)),
      glEquations K s ⟶ₑ esa (· ∈ s)) := by
  eff_intro' n K s +d
  eff_obtain ps hp := d
  simp only [hp.2]
  esa_eff

theorem can_equations_period [KZPI] [PIAPI] : Can (
    EIX n, ALL K, coeffData K ⟶ₑ INPUT P : GL n ℂ,
      glEquations K (zClosureOver K {P})) := by
  eff_intro' n K P
  eff_apply can_glEquations_of_gens n K _ zClosureOver_zClosureOver
  · eff
  rw [← Round.oracleK_glEntries]
  eff_apply PIAPI.oracle _ (glEntries P)
  · eff
  · eff_apply KZPI.oracle
    · eff
    · eff_change getE (glEntries P)
      eff
  · eff
  · eff_apply PIAPI.coord; eff
  · eff

theorem can_esa_period [ESABase] [KZPI] [PIAPI] : Can (
    EIX n, ALL K, coeffData K ⟶ₑ INPUT P : GL n ℂ,
      esa (· ∈ zClosureOver K {P})) := by
  eff_intro' n K P
  eff_apply can_esa_of_glEquations n K
  · eff
  eff_apply can_equations_period <;> eff

theorem can_esa_group_period [ESATheory] [KZPI] [PIAPI] : Can (
    EIX n, ALL K, coeffData K ⟶ₑ INPUT P : GL n ℂ,
      ALL (G : Subgroup (GL n ℂ))
        (_ : zClosureOver K {P} = {p | P⁻¹ * p ∈ G}),
        esa (· ∈ G)) := by
  eff_intro' n K P G h
  eff_have := can_esa_period n K P
  · eff
  · eff
  · eff
  have iff (g : GL n ℂ) :
      g ∈ G ↔ ∀ p ∈ zClosureOver K {P}, p * g ∈ zClosureOver K {P} := by
    rw [h]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hg p hp
      rw [← mul_assoc]
      exact G.mul_mem hp hg
    · intro hg
      simpa using hg P (by simp)
  simp only [iff]
  esa_eff

namespace PeriodScope

/-- Effective binder: a system satisfying comparison conclusions,
with period matrix represented by KZ fractions. -/
scoped macro "EPER " K:ident ppSpace n:ident ppSpace X:ident ", " t:term : term =>
  `(ENF $K, EIX $n, ALL ($X:ident : Sys $K $n) (_ : ($X).ComparisonResults),
      getE ($X).P ⟶ₑ $t)

end PeriodScope

variable [KZPI] [PIAPI] [ESATheory]

theorem can_esa_group : Can (EPER K n X, esa (· ∈ X.group)) := by
  eff_intro' K n X h
  eff_apply can_esa_group_period n K X.P _ h.period.generic <;> eff

theorem can_esa_mt : Can (EPER K n X, esa (· ∈ X.mt RI.hod)) := by
  eff_intro' K n X h
  eff_apply can_esa_group_period n qbar X.P _ h.period.generic_qbar <;> eff

theorem can_torsorAnswers [Eliminate] : Can (EPER K n X, torsorAnswers X) := by
  eff_intro' K n X h
  eff_split
  · eff_apply can_glEquations_of_gens n ℚ _
      (X.zClosed_group.zClosureOver_eq X.definedOver_group)
    · eff
    eff_apply can_glGens_rat_of_esa n _ X.zClosed_group
      (X.definedOver_group.of_rat _)
    · eff
    eff_apply can_esa_group K n X h <;> eff
  eff_split
  · eff_apply can_glEquations_of_gens n ℚ _
      ((X.zClosed_mt _).zClosureOver_eq (X.definedOver_mt _))
    · eff
    eff_apply can_glGens_rat_of_esa n _ (X.zClosed_mt _)
      ((X.definedOver_mt _).of_rat _)
    · eff
    eff_apply can_esa_mt K n X h <;> eff
  have : X.torsor = zClosureOver K {X.P} := h.period.generic.symm
  rw [this, ← h.period.generic_qbar]
  eff_split <;> eff_apply can_equations_period <;> eff

end OAI.NumberTheory.Transcendence.Effective
