module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.Standard
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.LocalChar.Finite

/-!
# Phase on unramified characters

For loc:epind. Use conductor identity to control unramified twists,
including extension from unitary to arbitrary characters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec

open Langlands

open Langlands.BZ Langlands.FiniteRS

variable {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

def weight (P : WDParam K) : ℝ :=
  Real.log (resCard K) * (P.artin + (stdCharacter K).conductor * (P.dim : ℝ))

class Balanced : Prop where
  one {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (f : ClosureHom K L) (hf : Continuous f.base) :
    weight ((Param.ind 1 (LocalWeil.map f hf)).sp 0) = weight (1 : WDParam L)

def Conducts (r : ScRec K) : Prop :=
  ∀ σ, ((r.equiv σ).toParam.sp 0).artin =
    (pairConductor σ.toIrr (.ofChar 1) : ℝ)

variable [PairTheory]

private lemma tate_one :
    ((1 : LocalChar K).epsilon (stdCharacter K)).HasExponent (weight (1 : WDParam K)) := by
  have h := stdCharacter_ne_one K
  have d := @PairFactors.degree K _ inferInstance inferInstance _ _ h (.ofChar 1) (.ofChar 1)
  rw [PairFactors.ofChar h,PairFactors.conductor_ofChar] at d
  simpa [weight,MerUnits.HasDegree] using d

variable [Formal K] [Classification K] [LocalReciprocity] {r : ScRec K}

lemma Conducts.hasExponent (hc : r.Conducts) (P : Param (LocalWeil K)) :
    (r.std (P.sp 0)).HasExponent (weight (P.sp 0)) := by
  have h := stdCharacter_ne_one K
  induction P using Param.simple_induction with
  | zero => simpa [std_zero,weight] using MerUnits.hasExponent_one
  | simple P hp =>
    obtain ⟨Q,x,hq,hu,rfl⟩ := hp.exists_unitary
    obtain ⟨σ,hσ⟩ := r.equiv.surjective (Q.irrep hu hq)
    have e : Q = (r.equiv σ).toParam := by rw [hσ,Param.toParam_irrep]
    have d : ((r.equiv σ).toParam.sp 0).dim = σ.rank := by
      rw [← Formal.usc,(Formal.isRec r).dim]
    rw [e, ← Param.twist_sp, std, pre_twist _ h,
      weight,Param.artin_twist,Param.dim_twist,d,hc σ,← Formal.usc,pre_extend]
    apply MerUnits.HasExponent.translate
    simpa [MerUnits.HasDegree] using
      (@PairFactors.degree K _ inferInstance inferInstance _ _ h σ.toIrr (.ofChar 1))
  | add P Q hp hq =>
    rw [Param.add_sp,std_add]
    convert hp.mul hq using 1
    simp only [weight,Param.artin_add,Param.dim_add,Nat.cast_add]
    ring

variable [Balanced] (hc : r.Conducts) {f : ClosureHom K L} (hf : Continuous f.base)
include hc

lemma Conducts.translate_phase_one (s : ℂ) :
    (r.phase f hf 1).translate s = r.phase f hf 1 := by
  have a := hc.hasExponent (Param.ind 1 (LocalWeil.map f hf))
  rw [Balanced.one] at a
  have g : (r.phase f hf 1).HasExponent 0 := by
    simpa only [sub_self,phase,LocalChar.toParam_one] using a.div (tate_one (K := L))
  obtain ⟨c,e⟩ := g
  simp [e]

variable [LocalTate]

lemma Conducts.phase_unram {χ : LocalChar L} (hχ : χ.Unramified) :
    r.phase f hf χ = r.phase f hf 1 := by
  obtain ⟨s,rfl⟩ : ∃ s, χ = 1 * LocalChar.normPow L s :=
    ⟨_,hχ.eq_unram.trans (one_mul _).symm⟩
  rw [phase_norm,hc.translate_phase_one]

lemma Conducts.phase_all
    (h : ∀ χ : LocalChar L, χ.IsUnitary → r.phase f hf χ = r.phase f hf 1)
    (χ : LocalChar L) : r.phase f hf χ = r.phase f hf 1 := by
  have a := r.phase_norm f hf χ.unitaryPart χ.exponent
  rw [h _ χ.unitaryPart_isUnitary,hc.translate_phase_one,LocalChar.unitaryPart,
    div_mul_cancel] at a
  exact a

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
