module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.GeoRun
public import OAI.NumberTheory.Transcendence.MumfordTate.A.KZScope
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# KZ period data for realization systems
-/

@[expose] public noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.Effective

open Groups MumfordTate
open scoped KZScope

lemma geo_of_sysPeriodData {geo : GeoPred}
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] [ERep n] {X : Sys K n}
    (h : Can (sysPeriodData geo K X)) : geo K X :=
  (can_ensureE_iff.mp h).1

lemma build_sysPeriodData : Can (
    ALL (geo : GeoPred) (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n)
      (_ : geo K X), getE X.P.val ⟶ₑ sysPeriodData geo K X) := by
  eff_intro _ _ _ _ _ _ _ X h _
  eff_split
  · eff_change getE X.P.val
    eff
  · exact h

variable [KZPI]

lemma sysPeriod_P : Can (
    ALL (geo : GeoPred) (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n),
      finData n ⟶ₑ sysPeriodData geo K X ⟶ₑ getE X.P) := by
  eff_intro _ _ _ _ _ _ _ _ _ h
  eff_apply can_GL_of_val
  · eff
  · eff_apply h eff_body eff_stop

lemma sysPeriod_tensor [KZAPI] (geo : GeoPred)
    (hg : ∀ (K : IntermediateField ℚ ℂ) [NumberField K], (geo K).TensorClosed) :
    SysTensorEff (sysPeriodData geo) where
  unit := by
    eff_intro K _ _
    eff_apply build_sysPeriodData
    · exact (hg _).unit
    · eff_change getE (1 : Matrix Unit Unit ℂ)
      eff
  sum := by
    eff_intro K _ i j X Y _ _ _ a b
    eff_apply build_sysPeriodData
    · exact (hg _).sum (geo_of_sysPeriodData a.can) (geo_of_sysPeriodData b.can)
    eff_have : getE X.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_have : getE Y.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_change getE (fromBlocks X.P.val 0 0 Y.P.val)
    eff
  tens := by
    eff_intro K _ i j X Y _ _ _ a b
    eff_apply build_sysPeriodData
    · exact (hg _).tens (geo_of_sysPeriodData a.can) (geo_of_sysPeriodData b.can)
    eff_have : getE X.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_have : getE Y.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_change getE (kronecker X.P.val Y.P.val)
    eff
  dual := by
    eff_intro K _ i X _ _ a
    eff_apply build_sysPeriodData
    · exact (hg _).dual (geo_of_sysPeriodData a.can)
    eff_have : getE X.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_change getE ((X.P⁻¹).valᵀ)
    eff
  sub := by
    eff_intro K _ i j X Y b h _ _ _ a _ fr
    eff_obtain d hd := fr
    eff_apply build_sysPeriodData
    · exact (hg _).mono (geo_of_sysPeriodData a.can) h.1 h.2
    eff_have : getE X.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_obtain e he : FIND e : Matrix j i ℚ,
        e.map (algebraMap ℚ ℂ) * b.map (algebraMap ℚ ℂ) = 1
    · eff_search
      · obtain ⟨e, hr, he⟩ := h.1.rat.exists_leftInverse h.2
        obtain ⟨e, rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
        exact ⟨e,he⟩
      · eff
      · eff
    rw [← inv_inv Y.P, GeneralLinearGroup.coe_inv]
    have heq : e.map (algebraMap ℚ ℂ) * ((X.P⁻¹).val * d.map (algebraMap K ℂ)) =
        (Y.P⁻¹).val := by
      rw [hd, ← RSys.dR_comm_inv, ← Matrix.mul_assoc, he, Matrix.one_mul]
    rw [← heq]
    eff
  quot := by
    eff_intro K _ i j X Y b h _ _ _ a _ fr
    eff_obtain d hd := fr
    eff_apply build_sysPeriodData
    · exact (hg _).epi (geo_of_sysPeriodData a.can) h.1 h.2
    eff_have : getE X.P
    · eff_apply sysPeriod_P geo <;> eff
    eff_obtain e he : FIND e : Matrix i j ℚ,
        b.map (algebraMap ℚ ℂ) * e.map (algebraMap ℚ ℂ) = 1
    · eff_search
      · obtain ⟨e, hr, he⟩ := h.1.rat.exists_rightInverse h.2
        obtain ⟨e, rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
        exact ⟨e,he⟩
      · eff
      · eff
    have heq : d.map (algebraMap K ℂ) * X.P.val * e.map (algebraMap ℚ ℂ) =
        Y.P.val := by
      rw [hd, RSys.dR_comm, Matrix.mul_assoc, he, Matrix.mul_one]
    rw [← heq]
    eff

end OAI.NumberTheory.Transcendence.Effective
