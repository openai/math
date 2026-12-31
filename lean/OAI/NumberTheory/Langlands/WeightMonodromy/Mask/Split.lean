module

public import OAI.NumberTheory.Langlands.FrobAPI
public import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FRep.Regular

/-!
# Completely split places

Dictionary for Z:mask, via regular character.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mask

open Langlands

open Filter Langlands.FRep

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

public theorem completelySplit (f : ClosureHom F K) (hg : f.base.IsGalois) :
    f.range.Normal ∧
    ∀ᶠ v : FinPlace F in cofinite, v.UnramOf f.base ∧
      (v.aFrob ∈ f.range ↔
        ∀ w : FinPlace K, w.restrict f.base = v → w.inertiaDegOf f.base = 1) := by
  have hn := (f.normal_range_iff f.finite).mpr hg
  refine ⟨hn, ?_⟩
  let := FRep.indFrobAPI
  classical
  filter_upwards [FinPlace.almost_every_unram f.base] with v hv
  refine ⟨hv, ?_⟩
  let X : FRep ℚ (AbsGal K) := 1
  have hu : (X.galInd f).UnramifiedAt v := X.unramifiedAt_galInd hv
    (fun _ _ => unramifiedAt_one)
  have χ (g : AbsGal F) : (X.galInd f).char g =
      if g ∈ f.range then (f.range.index : ℚ) else 0 := by
    simpa only [char_one, Pi.one_apply, mul_one] using!
      (1 : FRep ℚ (AbsGal F)).char_comp_ind _ (f.injective_galMap f.finite) g
  have hpos : (f.range.index : ℚ) ≠ 0 := by
    exact_mod_cast Subgroup.FiniteIndex.index_ne_zero (H := f.range)
  calc v.aFrob ∈ f.range ↔ (X.galInd f).char (v.aFrob ^ (1 : ℕ)) =
        (X.galInd f).char (v.aFrob ^ (0 : ℕ)) := by
          rw [χ, χ, pow_one, pow_zero, ite_eq_left (one_mem _)]
          split
          · exact iff_of_true (by assumption) rfl
          · exact iff_of_false (by assumption) hpos.symm
       _ ↔ _ := ?_
  rw [X.char_galInd_aFrob_pow hu, X.char_galInd_aFrob_pow hu]
  simp only [X, char_one, Pi.one_apply, mul_one, Nat.dvd_one, dvd_zero, ite_true]
  rw [Finset.sum_eq_sum_iff_of_le]
  · apply forall_congr'
    intro w
    have h : (w.inertiaDegOf f.base : ℚ) ≠ 0 := by
      exact_mod_cast (w.inertiaDegOf_pos f.base).ne'
    rw [FinPlace.mem_over]
    exact imp_congr_right fun _ => by
      split
      · exact iff_of_true rfl (by assumption)
      · exact iff_of_false h.symm (by assumption)
  · intro w _
    split
    · exact le_rfl
    · positivity

public theorem completelySplit_algebraMap [Algebra F K] [IsGalois F K] :
    ∃ f : ClosureHom F K, f.base = algebraMap F K ∧ f.range.Normal ∧
      ∀ᶠ v : FinPlace F in cofinite, v.UnramOf (algebraMap F K) ∧
        (v.aFrob ∈ f.range ↔
          ∀ w : FinPlace K, w.restrict (algebraMap F K) = v →
            w.inertiaDegOf (algebraMap F K) = 1) := by
  exact ⟨ClosureHom.of (algebraMap F K), rfl,
    completelySplit _ ((RingHom.isGalois_algebraMap ..).mpr inferInstance)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Mask
