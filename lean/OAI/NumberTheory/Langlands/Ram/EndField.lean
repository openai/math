module

public import OAI.NumberTheory.Langlands.Ram.High
public import OAI.NumberTheory.Langlands.AbsGal.Abs
public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Galois.Basic
import OAI.NumberTheory.Langlands.UnramPart
import OAI.NumberTheory.Langlands.Ram.GaloisSize
import OAI.NumberTheory.Langlands.Ram.ExtensionSize
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Last upper break for finite extensions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

open IntermediateField

section

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]
  [IsGalois K L]

lemma upper_eq_bot (r : ℝ) : upper K L r = ⊥ ↔ upperSize K L r = 1 := by
  rw [← card_upper, Subgroup.card_eq_one]

theorem upperPlus_eq_bot (r : ℝ) : upperPlus K L r = ⊥ ↔ Ended K L r := by
  simp only [Ended, ← upper_eq_bot]
  constructor
  · intro h s hs
    exact le_bot_iff.mp ((upper_le_upperPlus _ _ hs).trans h.le)
  · intro h
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    obtain ⟨s,hs,hσ⟩ := (mem_upperPlus ..).mp hσ
    rwa [h s hs] at hσ

theorem wild_eq_bot : wild K L = ⊥ ↔ ¬ (resChar K).val ∣ ramIndex K L := by
  rw [wild, upperPlus_eq_bot, ended_zero_iff, traceLoss_eq_zero]

end

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Maximal extension with last upper break ≤ r. -/
@[expose] def endField (r : ℝ) : IntermediateField K (AlgClosure K) :=
  fixedField (AbsGal.upperPlus K r)

lemma fixingSubgroup_endField (r : ℝ) :
    (endField K r).fixingSubgroup = AbsGal.upperPlus K r :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨_,AbsGal.upperPlus_isClosed K r⟩

instance (r : ℝ) : IsGalois K (endField K r) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixingSubgroup_endField]
  infer_instance

variable {K} (L M : IntermediateField K (AlgClosure K))
  [FiniteDimensional K L] [FiniteDimensional K M]

theorem relIndex_fixing_upper (r : ℝ) :
    L.fixingSubgroup.relIndex (AbsGal.upper K r) = upperSize K L r :=
  relIndex_upper_aux L.val L.fixingSubgroup (fun σ ↦ by
    rw [L.mem_fixingSubgroup_iff]
    exact ⟨fun h x ↦ h x x.prop, fun h x hx ↦ h ⟨x,hx⟩⟩) r

theorem le_endField (r : ℝ) : L ≤ endField K r ↔ Ended K L r :=
  (le_iff_le ..).trans (ended_aux L _ L.fixingSubgroup_isClosed (relIndex_fixing_upper L) r)

lemma ended_sup (r : ℝ) :
    Ended K ↥(L ⊔ M) r ↔ Ended K L r ∧ Ended K M r := by
  rw [← le_endField, sup_le_iff, le_endField, le_endField]

lemma ended_normalClosure (r : ℝ) :
    Ended K (normalClosure K L (AlgClosure K)) r ↔ Ended K L r := by
  rw [← le_endField, normalClosure_le_iff_of_normal, le_endField]

end OAI.NumberTheory.Langlands.Ram
