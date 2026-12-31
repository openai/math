module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pre
public import OAI.NumberTheory.Langlands.FiniteRS.API
import OAI.NumberTheory.Langlands.Param.Correction
import OAI.NumberTheory.Langlands.Param.Parts

/-! Compatibility on USC implies full pair compatibility. Monodromy correction
absorbs the L-ratio adjustment. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec

open BZ FiniteRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {ψ : AddCharacter K}

/-- Weil γ-factor. -/
private def gamma (ψ : AddCharacter K) (P : Param (LocalWeil K)) :=
  weilEpsilon ψ P * ((P.dual.sp 0).L.reflect 1 / (P.sp 0).L)

private lemma gamma_add (he : IsWeilEpsilon ψ (weilEpsilon ψ)) (P Q : Param (LocalWeil K)) :
    gamma ψ (P+Q) = gamma ψ P * gamma ψ Q := by
  simp [gamma,he.add,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

variable [Formal K] (r : ScRec K)

private lemma cmp_iff (π τ : Irr K) :
    parameterEpsilon ψ (r.extend π * r.extend τ) = pairEpsilon ψ π τ ↔
    gamma ψ ((r.extend π).weilPart * (r.extend τ).weilPart) = pairGamma ψ π τ := by
  have R := Formal.isRec r
  rw [parameterEpsilon,gamma,pairGamma_eq,← Param.weilPart_mul,
    ← Param.monodromyCorrection_mul,← R.L,← R.L,R.dual,R.dual,Param.dual_mul,
    ← mul_assoc,mul_div_assoc (pairEpsilon ..)]
  exact (mul_left_inj _).symm

variable [LocalReciprocity]

private lemma letter (l : Letter K) :
    (r.extend l.toIrr).weilPart = (r.equiv l.base).toParam.twist l.exp := by
  rw [Letter.toIrr,(Formal.isRec r).nu,Formal.usc,Param.weilPart_twist,Param.weilPart_sp_zero]

variable [PairFactors K] [Factors K]

public theorem epsilon (hr : r.Good) (hψ : ψ ≠ 1)
    (he : IsWeilEpsilon ψ (weilEpsilon ψ))
    (twist : ∀ P z, weilEpsilon ψ (P.twist z) = (weilEpsilon ψ P).translate z)
    (π τ : Irr K) :
    parameterEpsilon ψ (r.extend π * r.extend τ) = pairEpsilon ψ π τ := by
  let C (π τ : Irr K) := parameterEpsilon ψ (r.extend π * r.extend τ) = pairEpsilon ψ π τ
  have sym (π τ) (h : C π τ) : C τ π := by
    unfold C
    rw [mul_comm,PairFactors.symm hψ]
    exact h
  have nu (π τ) (h : C π τ) (z) : C (π.nu z) τ := by
    unfold C at *
    rw [(Formal.isRec r).nu,Param.twist_mul,PairFactors.nu hψ,← h]
    simp [parameterEpsilon,twist]
  have split (π τ) (h : ∀ σ : UPCusp K, C σ.toIrr τ) : C π τ := by
    have g (l : Letter K) := (cmp_iff r l.toIrr τ).mp (nu _ _ (h _) l.exp)
    simp_rw [letter] at g
    apply (cmp_iff ..).mpr
    rw [Factors.support hψ,Formal.weilPart]
    have gz : gamma ψ 0 = 1 := by simpa using gamma_add he 0 0
    induction π.support using Multiset.induction_on with
    | empty => simp [gz]
    | cons _ _ ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,
        add_mul,gamma_add he,ih,g]
  refine split _ _ fun σ => sym _ _ (split _ _ fun σ' => ?_)
  unfold C
  rw [Formal.usc, Formal.usc,Param.sp_zero_mul_sp,parameterEpsilon,Param.weilPart_sp_zero,
    Param.monodromyCorrection_sp_zero,mul_one]
  exact hr _ hψ _ _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
